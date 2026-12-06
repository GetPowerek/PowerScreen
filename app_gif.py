import json
import io
import os
import re
import sys
import ctypes
import queue
import threading
import struct
import time
from bisect import bisect_right
from collections import OrderedDict
from itertools import islice
from functools import lru_cache
import tkinter as tk
import tkinter.font as tkfont
from tkinter import filedialog, messagebox, ttk, colorchooser
from pathlib import Path
from PIL import Image, ImageTk, ImageDraw, ImageFont, ImageFilter, ImageEnhance, ImageOps, ImageChops, ImageStat, ImageColor
try:
    from tkinterdnd2 import DND_FILES, TkinterDnD
except ImportError:
    DND_FILES=None; TkinterDnD=None

APP_NAME = "PowerScreen"
DEFAULT_ELEMENT_COLOR = "#FF2D2D"
BASE = Path(__file__).resolve().parent
APPDATA_DIR = Path(os.environ.get("APPDATA", str(Path.home() / "AppData" / "Roaming")))
USER_CONFIG_DIR = APPDATA_DIR / "PowerScreen"
CONFIG = USER_CONFIG_DIR / "settings.json"
PREVIOUS_USER_CONFIG = APPDATA_DIR / "LSRP Screenshot Studio" / "settings.json"
LEGACY_CONFIG = BASE / "settings.json"
DEFAULTS = {
    "width": 0, "height": 0,
    "input_dir": str(Path.home() / "Desktop"),
    "output_dir": str(Path.home() / "Desktop"),
    "chat_font": "Arial", "chat_size": 11, "chat_line_spacing": 0, "chat_stroke": True,
    "chat_background_enabled": False, "chat_background_color": "#000000",
    "elements_over_chat": False,
    "custom_filter_presets": [],
    "colors": {"me": "#C2A2DA", "do": "#9295E5", "phone": "#FBBF24", "normal": "#F6F3F6"},
}
FILTER_PRESETS={
    "Oryginalny":{"grayscale":False,"brightness":1.0,"contrast":1.0,"saturation":1.0,"sharpness":1.0,"tint":None,"tint_strength":0.0},
    "Czarno-biały":{"grayscale":True,"brightness":1.03,"contrast":1.12,"saturation":0.0,"sharpness":1.0,"tint":None,"tint_strength":0.0},
    "Clarendon":{"grayscale":False,"brightness":1.04,"contrast":1.22,"saturation":1.24,"sharpness":1.05,"tint":"#31558A","tint_strength":0.06},
    "Gingham":{"grayscale":False,"brightness":1.08,"contrast":0.86,"saturation":0.74,"sharpness":0.92,"tint":"#E8D5CA","tint_strength":0.10},
    "Juno":{"grayscale":False,"brightness":1.03,"contrast":1.12,"saturation":1.30,"sharpness":1.04,"tint":"#D99A4A","tint_strength":0.05},
    "Lark":{"grayscale":False,"brightness":1.09,"contrast":0.94,"saturation":0.76,"sharpness":0.98,"tint":"#D7E4DB","tint_strength":0.06},
    "Reyes":{"grayscale":False,"brightness":1.12,"contrast":0.88,"saturation":0.72,"sharpness":0.92,"tint":"#D7BFA5","tint_strength":0.12},
    "Ludwig":{"grayscale":False,"brightness":1.03,"contrast":1.08,"saturation":0.91,"sharpness":1.0,"tint":"#D9A96E","tint_strength":0.035},
}
DEFAULT_FILTER_SETTINGS={"preset":"Oryginalny",**FILTER_PRESETS["Oryginalny"],"noise":0,"temperature":0}
_POLISH_DICTIONARY = None
_POLISH_DICTIONARY_LOCK = threading.Lock()

def load_settings():
    try:
        if not CONFIG.exists():
            source = PREVIOUS_USER_CONFIG if PREVIOUS_USER_CONFIG.exists() else LEGACY_CONFIG
            if source.exists():
                USER_CONFIG_DIR.mkdir(parents=True, exist_ok=True)
                CONFIG.write_text(source.read_text(encoding="utf-8"), encoding="utf-8")
        data = json.loads(CONFIG.read_text(encoding="utf-8"))
        data.pop("image_filters",None)
        base = DEFAULTS.copy(); base["colors"] = DEFAULTS["colors"].copy(); base["custom_filter_presets"]=[]
        base.update(data); base["colors"].update(data.get("colors", {}))
        if not isinstance(base.get("custom_filter_presets"),list): base["custom_filter_presets"]=[]
        return base
    except Exception: return json.loads(json.dumps(DEFAULTS))

def save_settings(data):
    USER_CONFIG_DIR.mkdir(parents=True, exist_ok=True)
    CONFIG.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")

def is_ooc_line(line):
    """Return whether a line is an obvious OOC, technical or system entry."""
    system_prefixes=(
        "wsiadł do pojazdu model:", "wysiadł z pojazdu", "zatankowano",
        "zatankowałeś", "zatankowałaś", "otrzymałeś", "otrzymałaś",
        "otrzymano", "zakupiłeś", "zakupiłaś", "sprzedano",
    )
    money_line=re.compile(r"^\s*-\s*\$\s*[\d.,]+(?:\s|$)", re.IGNORECASE)
    command_line=re.compile(r"^\s*/([^\s]+)", re.IGNORECASE)
    ooc_line=re.compile(r"\(\(.*?\)\)")

    stripped=line.strip()
    folded=stripped.casefold()
    command=command_line.match(line)
    # Narrative /do entries may end with the speaker in double parentheses,
    # e.g. "* Cały czas wystawia lapę ... (( Shkëlqim Muzaka ))".
    # Only standalone OOC lines (or OOC text that is not an action line) are
    # candidates for removal.
    is_ooc=(not stripped or (bool(ooc_line.search(line)) and not stripped.startswith("*")))
    is_technical_command=bool(command)
    is_money=bool(money_line.match(line))
    is_positive_money=bool(re.match(r"^\s*\+\s*\$\s*\d",line))
    is_advertisement="(reklama)" in folded
    is_system=any(folded.startswith(prefix) for prefix in system_prefixes)
    is_group_purchase=bool(re.match(r"^\s*-\s*\$\s*[\d.,]+\s+w\s+sklepie\s+grupy\s*:", line, re.IGNORECASE))
    is_food_notification=folded in {"jedzenie"}
    return is_ooc or is_technical_command or is_money or is_positive_money or is_advertisement or is_system or is_group_purchase or is_food_notification

def remove_ooc_lines(lines, selected_indexes=None):
    """Remove selected obvious OOC, technical-command and system lines."""
    selected_indexes=None if selected_indexes is None else set(selected_indexes)
    kept=[]; removed=0
    for index,raw_line in enumerate(lines):
        line=raw_line.rstrip("\r\n")
        if is_ooc_line(line) and (selected_indexes is None or index in selected_indexes):
            removed+=1
        else:
            kept.append(line)
    return kept, removed

def font(size, bold=True, family="Arial"):
    files={"Arial":("arialbd.ttf","arial.ttf"),"Calibri":("calibrib.ttf","calibri.ttf"),"Tahoma":("tahomabd.ttf","tahoma.ttf"),"Verdana":("verdanab.ttf","verdana.ttf")}
    candidates=[str(Path(r"C:\Windows\Fonts") / name) for name in files.get(family, files["Arial"])]
    for p in candidates:
        if os.path.exists(p): return ImageFont.truetype(p, size)
    return ImageFont.load_default()

@lru_cache(maxsize=256)
def system_font_path(family):
    font_dirs=[Path(os.environ.get("WINDIR",r"C:\Windows"))/"Fonts"]
    local_fonts=Path(os.environ.get("LOCALAPPDATA",str(Path.home()/"AppData"/"Local")))/"Microsoft"/"Windows"/"Fonts"
    font_dirs.append(local_fonts)
    if sys.platform == "win32":
        try:
            import winreg
            keys=(r"SOFTWARE\Microsoft\Windows NT\CurrentVersion\Fonts",r"SOFTWARE\Microsoft\Windows\CurrentVersion\Fonts")
            candidates=[]
            for root in (winreg.HKEY_LOCAL_MACHINE,winreg.HKEY_CURRENT_USER):
                for key_path in keys:
                    try: key=winreg.OpenKey(root,key_path)
                    except OSError: continue
                    with key:
                        for index in range(winreg.QueryInfoKey(key)[1]):
                            try: label,value,_=winreg.EnumValue(key,index)
                            except OSError: continue
                            label=re.sub(r"\s*\([^)]*\)\s*$","",label).strip()
                            style_tokens={"regular","bold","italic","oblique","light","medium","semibold","demibold","black"}
                            parts=label.split()
                            while parts and parts[-1].casefold() in style_tokens: parts.pop()
                            if " ".join(parts).casefold()!=family.casefold() or not isinstance(value,str): continue
                            is_bold=any(token in label.casefold().split() for token in ("bold","semibold","demibold","black"))
                            is_italic=any(token in label.casefold().split() for token in ("italic","oblique"))
                            paths=[value] if os.path.isabs(value) else [str(directory/value) for directory in font_dirs]
                            for path in paths:
                                if os.path.isfile(path):
                                    candidates.append((is_bold,is_italic,path)); break
            if candidates:
                return min(candidates,key=lambda item:(item[0],item[1]))[2]
        except Exception:
            pass
    safe=re.sub(r"[^A-Za-z0-9]","",family)
    for fonts_dir in font_dirs:
        for suffix in (".ttf",".ttc",".otf"):
            candidate=fonts_dir/f"{safe}{suffix}"
            if candidate.is_file(): return str(candidate)
    return None

def _font_names_from_sfnt(data,base_offset=0):
    try:
        if data[base_offset:base_offset+4]==b"ttcf":
            count=struct.unpack_from(">I",data,base_offset+8)[0]
            faces=[struct.unpack_from(">I",data,base_offset+12+4*i)[0] for i in range(count)]
        else: faces=[base_offset]
        found=[]
        for face_index,face in enumerate(faces):
            num_tables=struct.unpack_from(">H",data,face+4)[0]
            name_table=None
            for table_index in range(num_tables):
                record=face+12+16*table_index
                tag=data[record:record+4]
                if tag==b"name":
                    table_offset,table_length=struct.unpack_from(">II",data,record+8)
                    name_table=(table_offset,table_length); break
            if not name_table: continue
            table_offset,table_length=name_table
            fmt,count,string_offset=struct.unpack_from(">HHH",data,table_offset)
            preferred=[]
            for record_index in range(count):
                record=table_offset+6+12*record_index
                platform,encoding,language,name_id,length,string_pos=struct.unpack_from(">HHHHHH",data,record)
                if name_id not in (1,16) or string_offset+string_pos+length>table_length: continue
                raw=data[table_offset+string_offset+string_pos:table_offset+string_offset+string_pos+length]
                try:
                    value=raw.decode("utf-16-be" if platform in (0,3) else "mac_roman" if platform==1 else "latin-1").strip().replace("\x00","")
                except (UnicodeDecodeError,LookupError): continue
                if value: preferred.append((0 if name_id==16 else 1,value))
            if preferred:
                preferred.sort(key=lambda item:item[0])
                found.append((preferred[0][1],face_index))
        return found
    except (IndexError,struct.error,ValueError):
        return []

@lru_cache(maxsize=1)
def installed_font_catalog():
    roots=[Path(os.environ.get("WINDIR",r"C:\Windows"))/"Fonts"]
    for variable in ("LOCALAPPDATA","APPDATA"):
        fallback=Path.home()/"AppData"/("Local" if variable=="LOCALAPPDATA" else "Roaming")
        base=Path(os.environ.get(variable,str(fallback)))
        roots.append(base/"Microsoft"/"Windows"/"Fonts")
    catalog={}
    for root in roots:
        if not root.is_dir(): continue
        for pattern in ("*.ttf","*.ttc","*.otf"):
            for path in root.glob(pattern):
                try:
                    data=path.read_bytes()
                    for family,index in _font_names_from_sfnt(data):
                        catalog.setdefault(family.casefold(),(family,str(path),index))
                except (OSError,MemoryError):
                    continue
    return catalog

def system_font_info(family):
    record=installed_font_catalog().get(str(family).casefold())
    if record: return record[1],record[2]
    return system_font_path(str(family)),0

@lru_cache(maxsize=256)
def load_system_font(family,size):
    path,index=system_font_info(str(family))
    if path:
        try: return ImageFont.truetype(path,max(1,int(size)),index=index)
        except (OSError,ValueError): pass
    return font(max(1,int(size)),family="Arial")

def load_element_font(element,size):
    path=element.get("font_file")
    if path:
        try: return ImageFont.truetype(path,max(1,int(size)),index=int(element.get("font_index",0)))
        except (OSError,ValueError): pass
    return load_system_font(element.get("font_family","Arial"),size)

def wrap_pil_text(draw,text,font_obj,max_width):
    max_width=max(1,float(max_width)); output=[]
    paragraphs=str(text).split("\n") or [""]
    for paragraph in paragraphs:
        words=paragraph.split()
        if not words:
            output.append(""); continue
        line=""
        for word in words:
            candidate=f"{line} {word}" if line else word
            if line and draw.textlength(candidate,font=font_obj)<=max_width:
                line=candidate; continue
            if line: output.append(line); line=""
            if draw.textlength(word,font=font_obj)<=max_width:
                line=word; continue
            piece=""
            for char in word:
                if piece and draw.textlength(piece+char,font=font_obj)>max_width:
                    output.append(piece); piece=""
                piece+=char
            line=piece
        output.append(line)
    return "\n".join(output)

def render_text_overlay(element,width,height,scale=1.0):
    layer=Image.new("RGBA",(max(1,int(width)),max(1,int(height))),(0,0,0,0))
    draw=ImageDraw.Draw(layer)
    font_size=max(1,round(float(element.get("font_size",32))*scale))
    text_font=load_element_font(element,font_size)
    stroke=max(0,round(2*scale)) if element.get("outline",False) else 0
    margin=max(1,round(2*scale))
    wrapped=wrap_pil_text(draw,element.get("text",""),text_font,max(1,layer.width-margin*2-stroke*2))
    opacity=max(0,min(100,int(element.get("opacity",100))))
    outline_rgb=ImageColor.getrgb(element.get("outline_color","#000000"))
    stroke_fill=(*outline_rgb,round(255*opacity/100))
    draw.multiline_text((margin,margin),wrapped,font=text_font,fill=element.get("color","#FFFFFF"),spacing=max(0,round(2*scale)),stroke_width=stroke,stroke_fill=stroke_fill)
    return layer

def render_brush_overlay(element,width,height,scale=1.0):
    """Render freehand brush strokes as a transparent RGBA layer."""
    layer=Image.new("RGBA",(max(1,int(width)),max(1,int(height))),(0,0,0,0))
    draw=ImageDraw.Draw(layer)
    color=element.get("color",DEFAULT_ELEMENT_COLOR)
    thickness=max(1,int(round(float(element.get("thickness",12))*scale)))
    radius=max(0.0,(100.0-float(element.get("hardness",80)))/100.0*thickness*0.45)
    for stroke in element.get("strokes",[]):
        points=[(round(float(x)*scale),round(float(y)*scale)) for x,y in stroke]
        if not points: continue
        if len(points)==1:
            x,y=points[0]; half=thickness/2
            draw.ellipse((round(x-half),round(y-half),round(x+half),round(y+half)),fill=color)
        else:
            draw.line(points,fill=color,width=thickness,joint="curve")
            half=thickness/2
            for x,y in (points[0],points[-1]):
                draw.ellipse((round(x-half),round(y-half),round(x+half),round(y+half)),fill=color)
    if radius>0: layer=layer.filter(ImageFilter.GaussianBlur(radius=radius))
    return layer

class Studio((TkinterDnD.Tk if TkinterDnD is not None else tk.Tk)):
    def __init__(self):
        super().__init__(); self.title(APP_NAME); self.geometry("1180x760"); self.minsize(560, 400)
        self.configure(bg="#10131b"); self.settings = load_settings(); self.original = None
        self.elements_over_chat=tk.BooleanVar(value=bool(self.settings.get("elements_over_chat",False)))
        self.element_below_chat_var=tk.BooleanVar(value=False)
        try:
            app_icon=Path(getattr(sys,"_MEIPASS",BASE)) / "assets" / "PowerScreen.ico"
            if app_icon.exists(): self.iconbitmap(default=str(app_icon))
        except tk.TclError:
            pass
        self.preview = None; self.preview_tk = None; self.image_path = None
        self.crop = [0, 0, 0, 0]; self.chat_lines = []; self.chat_pos = [9, 9]; self.drag = None
        self.image_filters=DEFAULT_FILTER_SETTINGS.copy()
        self.canvas_zoom=1.0; self._noise_cache={}; self._render_layer_cache=OrderedDict(); self._blur_base_cache_key=None; self._blur_base_cache=None
        self._image_layer_results=queue.Queue(); self._image_layer_worker_running=False; self._pending_image_layer=None; self._image_layer_poll_job=None
        self._active_image_layer_key=None; self._last_rendered_pil_layer=None; self._last_rendered_layer_key=None; self._last_layer_request_key=None; self._render_after_drag=False
        self._blur_patch_cache=OrderedDict(); self._blur_photo_cache=OrderedDict()
        self._text_canvas_items={}; self._text_photo_refs={}; self.brush_active_index=None; self.brush_stroke=None
        self.elements=[]; self.added_element_history=[]; self.selected_element=None; self.element_preview_photos=[]; self.element_clipboard=None; self.element_clipboard_paste_count=0; self.blur_strength=5; self.blur_strength_var=tk.IntVar(value=5); self._zoom_render_job=None; self._zoom_final_job=None; self._live_render_job=None
        self._filter_render_job=None
        self.chat_font_size = int(self.settings.get("chat_size", 11))
        self.chat_line_spacing=max(0,min(8,int(self.settings.get("chat_line_spacing",0))))
        self.chat_font_family = self.settings.get("chat_font", "Arial")
        self.chat_stroke = bool(self.settings.get("chat_stroke", True))
        self.chat_background_enabled=bool(self.settings.get("chat_background_enabled",False))
        self.chat_background_color=self.settings.get("chat_background_color","#000000")
        self._chat_layout_cache=OrderedDict(); self._text_measure_draw=ImageDraw.Draw(Image.new("RGB",(1,1)))
        self.style = ttk.Style(self); self.style.theme_use("clam")
        self.style.configure("TButton", font=("Segoe UI", 10), padding=10)
        self.style.configure("Dark.Vertical.TScrollbar", troughcolor="#10131b", background="#30394a", darkcolor="#30394a", lightcolor="#30394a", bordercolor="#171c27", arrowcolor="#aab1c4", width=8, relief="flat")
        self.style.configure("Dark.Horizontal.TScrollbar", troughcolor="#10131b", background="#30394a", darkcolor="#30394a", lightcolor="#30394a", bordercolor="#171c27", arrowcolor="#aab1c4", height=8, relief="flat")
        self.style.configure("Dark.TCombobox", fieldbackground="#202b3d", background="#202b3d", foreground="#f5f6fb", arrowcolor="#d8ceff", bordercolor="#36465f", lightcolor="#36465f", darkcolor="#101621", insertcolor="#ffffff", selectbackground="#7659d6", selectforeground="#ffffff", padding=4, font=("Segoe UI",9))
        self.style.map("Dark.TCombobox", fieldbackground=[("readonly","#202b3d"),("focus","#263750")], background=[("readonly","#303d52"),("active","#7659d6")], foreground=[("readonly","#f5f6fb"),("disabled","#69778e")], selectbackground=[("focus","#7659d6")], selectforeground=[("focus","#ffffff")])
        self.option_add("*TCombobox*Listbox.background", "#202b3d"); self.option_add("*TCombobox*Listbox.foreground", "#f5f6fb"); self.option_add("*TCombobox*Listbox.selectBackground", "#7659d6"); self.option_add("*TCombobox*Listbox.selectForeground", "#ffffff")
        self.show_home()
        self.after(100,self.center_startup_window)
        self.after(200,self.disable_maximize_button)

    def center_startup_window(self):
        """Center the visible startup window on the primary monitor."""
        if not self.winfo_viewable():
            self.after(100,self.center_startup_window)
            return
        self.update_idletasks()
        width=self.winfo_width(); height=self.winfo_height()
        x=max(0,(self.winfo_screenwidth()-width)//2)
        y=max(0,(self.winfo_screenheight()-height)//2)
        self.geometry(f"+{x}+{y}")

    def disable_maximize_button(self):
        if sys.platform != "win32": return
        try:
            user32=ctypes.WinDLL("user32",use_last_error=True)
            get_long=user32.GetWindowLongPtrW
            get_long.argtypes=(ctypes.c_void_p,ctypes.c_int); get_long.restype=ctypes.c_ssize_t
            set_long=user32.SetWindowLongPtrW
            set_long.argtypes=(ctypes.c_void_p,ctypes.c_int,ctypes.c_ssize_t); set_long.restype=ctypes.c_ssize_t
            get_parent=user32.GetParent; get_parent.argtypes=(ctypes.c_void_p,); get_parent.restype=ctypes.c_void_p
            set_pos=user32.SetWindowPos
            set_pos.argtypes=(ctypes.c_void_p,ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_uint)
            set_pos.restype=ctypes.c_int
            hwnd=get_parent(self.winfo_id()) or self.winfo_id()
            style=get_long(hwnd,-16)  # GWL_STYLE
            set_long(hwnd,-16,style & ~0x00010000)  # Remove WS_MAXIMIZEBOX only.
            set_pos(hwnd,None,0,0,0,0,0x0027)
        except Exception:
            pass

    def clear(self):
        self.unbind_all("<MouseWheel>")
        self.unbind_all("<Control-c>"); self.unbind_all("<Control-C>")
        self.unbind_all("<Control-v>"); self.unbind_all("<Control-V>")
        self.unbind_all("<Control-z>"); self.unbind_all("<Control-Z>")
        self.unbind_all("<Delete>")
        self._last_layer_request_key=None
        for job_name in ("_resize_frame_job", "_resize_final_job", "_editor_render_job", "_editor_render_final_job", "_filter_render_job", "_zoom_render_job", "_zoom_final_job", "_live_render_job", "_gif_preview_job", "_gif_playhead_job", "_gif_live_refresh_job", "_gif_estimate_job", "_gif_timeline_redraw_job", "_gif_frame_duration_job"):
            job=getattr(self,job_name,None)
            if job:
                try: self.after_cancel(job)
                except tk.TclError: pass
                setattr(self,job_name,None)
        for w in self.winfo_children(): w.destroy()

    def action_button(self,parent,text,command,primary=False):
        base="#7659d6" if primary else "#202938"
        hover="#8a6bec" if primary else "#2d394c"
        edge="#927bed" if primary else "#303b4d"
        btn=tk.Button(parent,text=text,command=command,bg=base,fg="#f6f3fb",activebackground=hover,activeforeground="#ffffff",relief="flat",bd=0,highlightthickness=1,highlightbackground=edge,font=("Segoe UI",9,"bold"),cursor="hand2",pady=11)
        btn.pack(fill="x",pady=5)
        btn.bind("<Enter>",lambda _e:btn.configure(bg=hover))
        btn.bind("<Leave>",lambda _e:btn.configure(bg=base))
        return btn

    def confirm_leave_editor(self):
        dialog = tk.Toplevel(self)
        dialog.title("Wyjście do menu")
        dialog.geometry("430x190")
        dialog.resizable(False, False)
        dialog.configure(bg="#171c27")
        dialog.transient(self)
        dialog.grab_set()
        tk.Label(dialog, text="Opuścić edytor?", bg="#171c27", fg="#f6f3f6", font=("Segoe UI", 15, "bold")).pack(anchor="w", padx=22, pady=(22, 8))
        tk.Label(dialog, text="Niezapisany postęp zostanie utracony.", bg="#171c27", fg="#aab1c4", font=("Segoe UI", 10)).pack(anchor="w", padx=22)
        buttons = tk.Frame(dialog, bg="#171c27")
        buttons.pack(side="bottom", fill="x", padx=18, pady=18)
        tk.Button(buttons, text="Zostań", command=dialog.destroy, bg="#252d3d", fg="#f6f3f6", activebackground="#303b50", activeforeground="#ffffff", relief="flat", font=("Segoe UI", 10, "bold"), cursor="hand2", padx=18, pady=9).pack(side="right", padx=(8, 0))
        tk.Button(buttons, text="Wyjdź", command=lambda: (dialog.destroy(), self.show_home()), bg="#7659d6", fg="#ffffff", activebackground="#8a6bec", activeforeground="#ffffff", relief="flat", font=("Segoe UI", 10, "bold"), cursor="hand2", padx=18, pady=9).pack(side="right")
        dialog.bind("<Escape>", lambda _event: dialog.destroy())
        dialog.protocol("WM_DELETE_WINDOW", dialog.destroy)

    def show_home(self):
        self.clear()
        self.minsize(760,540)
        bg="#0d1119"; panel_bg="#151b27"; muted="#929db2"; white="#f5f6fb"; purple="#7659d6"
        root=tk.Frame(self,bg=bg); root.pack(fill="both",expand=True)

        header=tk.Frame(root,bg=bg); header.pack(fill="x",padx=42,pady=(27,20))
        brand=tk.Frame(header,bg=bg); brand.pack(side="left")
        mark=tk.Frame(brand,bg=bg,width=56,height=56); mark.pack(side="left"); mark.pack_propagate(False)
        logo_path=Path(getattr(sys,"_MEIPASS",BASE)) / "assets" / "PowerScreen.png"
        if logo_path.exists():
            logo=Image.open(logo_path).convert("RGBA"); logo.thumbnail((56,56),Image.Resampling.LANCZOS)
            self.home_logo_photo=ImageTk.PhotoImage(logo)
            tk.Label(mark,image=self.home_logo_photo,bg=bg,bd=0).pack(expand=True)
        else:
            tk.Label(mark,text="P",bg=purple,fg="white",font=("Segoe UI",22,"bold")).pack(expand=True)
        namebox=tk.Frame(brand,bg=bg); namebox.pack(side="left",padx=(12,0))
        tk.Label(namebox,text="PowerScreen",bg=bg,fg=white,font=("Segoe UI",16,"bold")).pack(anchor="w")
        tk.Label(namebox,text="SCREENSHOT STUDIO",bg=bg,fg=muted,font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(1,0))
        badge=tk.Frame(header,bg="#171f2d",highlightthickness=1,highlightbackground="#263044",padx=13,pady=8); badge.pack(side="right",pady=3)
        tk.Label(badge,text="GTA V   ·   ROLEPLAY",bg="#171f2d",fg="#b7c0d1",font=("Segoe UI",8,"bold")).pack()
        tk.Frame(root,bg="#202736",height=1).pack(fill="x",padx=42)

        content=tk.Frame(root,bg=bg); content.pack(fill="both",expand=True,padx=48,pady=(22,18))
        intro=tk.Frame(content,bg=bg); intro.pack(side="left",fill="both",expand=True,padx=(0,34))
        eyebrow=tk.Frame(intro,bg=bg); eyebrow.pack(anchor="w",pady=(15,17))
        tk.Frame(eyebrow,bg="#8b72ed",width=7,height=7).pack(side="left",padx=(0,9),pady=2)
        tk.Label(eyebrow,text="Twórz screenshoty jak profesjonalista",bg=bg,fg="#b4a5ff",font=("Segoe UI",9,"bold")).pack(side="left")
        tk.Label(intro,text="Dopracuj każdy\nscreen.",bg=bg,fg=white,font=("Segoe UI",32,"bold"),justify="left",anchor="w").pack(anchor="w")
        tk.Label(intro,text="Dodaj chatlog, ustaw kadr i wyeksportuj gotowy obraz.",bg=bg,fg=muted,font=("Segoe UI",11),wraplength=470,justify="left").pack(anchor="w",pady=(13,26))

        right_column=tk.Frame(content,bg=bg,width=362); right_column.pack(side="right",fill="y",pady=(9,0)); right_column.pack_propagate(False)
        card_shell=tk.Frame(right_column,bg="#242d3c",padx=1,pady=1); card_shell.place(relx=0.5,rely=0.5,anchor="center")
        actions=tk.Frame(card_shell,bg=panel_bg,width=360,height=480,padx=23,pady=23); actions.pack(); actions.pack_propagate(False)
        tk.Label(actions,text="Zacznij tutaj",bg=panel_bg,fg=white,font=("Segoe UI",16,"bold")).pack(anchor="w")
        tk.Label(actions,text="Wybierz, co chcesz zrobić",bg=panel_bg,fg=muted,font=("Segoe UI",9)).pack(anchor="w",pady=(4,18))

        def action_card(title,description,icon,command,primary=False):
            normal=purple if primary else "#1b2331"
            hover="#876bea" if primary else "#252f40"
            frame=tk.Frame(actions,bg=normal,highlightthickness=1,highlightbackground=("#9079ed" if primary else "#303a4b"),padx=14,pady=13,cursor="hand2")
            frame.pack(fill="x",pady=(0,11))
            icon_bg="#917cf0" if primary else "#252f41"
            icon_label=tk.Label(frame,text=icon,bg=icon_bg,fg="white",font=("Segoe UI",16,"bold"),width=3,height=2)
            icon_label.pack(side="left",padx=(0,13))
            copy=tk.Frame(frame,bg=normal); copy.pack(side="left",fill="both",expand=True)
            title_label=tk.Label(copy,text=title,bg=normal,fg="white",font=("Segoe UI",11,"bold"),anchor="w")
            title_label.pack(anchor="w")
            desc_label=tk.Label(copy,text=description,bg=normal,fg="#d3d2e2" if primary else muted,font=("Segoe UI",8),anchor="w",justify="left",wraplength=210)
            desc_label.pack(anchor="w",pady=(4,0))
            widgets=(frame,icon_label,copy,title_label,desc_label)
            def enter(_event=None):
                frame.configure(bg=hover)
                copy.configure(bg=hover); title_label.configure(bg=hover); desc_label.configure(bg=hover)
                if not primary: icon_label.configure(bg="#34415a")
            def leave(_event=None):
                frame.configure(bg=normal)
                copy.configure(bg=normal); title_label.configure(bg=normal); desc_label.configure(bg=normal)
                if not primary: icon_label.configure(bg=icon_bg)
            for widget in widgets:
                widget.bind("<Enter>",enter)
                widget.bind("<Leave>",leave)
                widget.bind("<Button-1>",lambda _event,fn=command:fn())
            return frame

        action_card("Nowy screenshot","Wczytaj obraz i rozpocznij edycję kadru.","＋",self.new_screenshot,True)
        action_card("Nowy GIF","Połącz kilka screenshotów w animację.","▶",self.new_gif)
        action_card("Ustawienia","Ogólne ustawienia programu","⚙",self.open_settings)
        footer=tk.Frame(root,bg=bg); footer.pack(fill="x",padx=42,pady=(0,17))
        tk.Frame(footer,bg="#202736",height=1).pack(fill="x",pady=(0,11))
        tk.Label(footer,text="CREATED BY GetPower",bg=bg,fg="#657086",font=("Segoe UI",8,"bold")).pack(side="left")
        tk.Label(footer,text="WERSJA 1.0",bg=bg,fg="#657086",font=("Segoe UI",8,"bold")).pack(side="right")

    def new_gif(self):
        self.clear()
        self.gif_frames=[]; self._gif_preview_job=None; self._gif_playhead_job=None; self._gif_live_refresh_job=None; self._gif_frame_duration_job=None; self._gif_frame_duration_sync=False; self._gif_default_duration_ms=500; self.gif_frame_duration_var=tk.StringVar(value="0.500"); self.gif_preview_index=0; self.gif_preview_photo=None; self.gif_drag_index=None; self.gif_selected_frame_index=0; self.gif_workspace_drag=None; self.gif_preview_playing=False; self.gif_playback_started_at=0.0; self.gif_playback_total_ms=0; self.gif_timeline_zoom=0.24
        self.gif_output_width=int(self.settings.get("width",0) or 1280); self.gif_output_height=int(self.settings.get("height",0) or 720)
        self.gif_transition_var=tk.StringVar(value="Brak"); self.gif_transition_ms_var=tk.IntVar(value=250); self.gif_fps_var=tk.IntVar(value=12); self.gif_pingpong_var=tk.BooleanVar(value=False); self.gif_quality_var=tk.StringVar(value="Wysoka — 256 kolorów")
        self.gif_compression_var=tk.StringVar(value="Bez kompresji"); self._gif_estimate_job=None; self.gif_preview_animation=[]; self.gif_preview_durations=[]; self._gif_scrub_frame=-1
        self.show_gif_editor()

    def show_gif_editor(self):
        bg="#0d1119"; panel="#151b27"; field="#101621"; white="#f5f6fb"; muted="#929db2"; purple="#7659d6"
        self.configure(bg=bg); self.minsize(980,760); self.geometry("1180x900")
        top=tk.Frame(self,bg="#111722",height=78); top.pack(fill="x"); top.pack_propagate(False)
        tk.Button(top,text="←  MENU",command=self.show_home,bg="#111722",fg="#aab4c7",activebackground="#202938",activeforeground="#ffffff",relief="flat",font=("Segoe UI",9,"bold"),cursor="hand2",padx=14,pady=10).pack(side="left",padx=(18,12),pady=14)
        tk.Frame(top,bg="#2a3343",width=1,height=34).pack(side="left",padx=(0,16))
        title=tk.Frame(top,bg="#111722"); title.pack(side="left",pady=13)
        tk.Label(title,text="NOWY GIF",bg="#111722",fg=white,font=("Segoe UI",14,"bold")).pack(anchor="w")
        tk.Label(title,text="Połącz screenshoty w animację",bg="#111722",fg=muted,font=("Segoe UI",8)).pack(anchor="w")
        tk.Button(top,text="EKSPORTUJ GIF",command=self.export_gif,bg=purple,fg="white",activebackground="#8a6bec",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=18,pady=10).pack(side="right",padx=18,pady=14)

        body=tk.Frame(self,bg=bg); body.pack(fill="both",expand=True,padx=22,pady=18)
        left=tk.Frame(body,bg=bg); left.pack(side="left",fill="both",expand=True,padx=(0,16))
        preview_card=tk.Frame(left,bg=panel,highlightthickness=1,highlightbackground="#2a3445",padx=12,pady=12); preview_card.pack(fill="both",expand=True)
        tk.Label(preview_card,text="STÓŁ ROBOCZY",bg=panel,fg=white,font=("Segoe UI",11,"bold")).pack(anchor="w")
        tk.Label(preview_card,text="To, co znajduje się w obszarze roboczym, zostanie zapisane w końcowym GIF-ie.",bg=panel,fg=muted,font=("Segoe UI",8)).pack(anchor="w",pady=(3,9))
        stage=tk.Frame(preview_card,bg="#111722"); stage.pack(fill="both",expand=True)
        self.gif_preview_canvas=tk.Canvas(stage,bg="#111722",highlightthickness=0)
        self.gif_preview_canvas.pack(fill="both",expand=True)
        self.gif_preview_canvas.bind("<Configure>",lambda _event:self.render_gif_preview_frame())
        self.gif_preview_canvas.bind("<ButtonPress-1>",self.gif_workspace_press)
        self.gif_preview_canvas.bind("<B1-Motion>",self.gif_workspace_motion)
        self.gif_preview_canvas.bind("<ButtonRelease-1>",self.gif_workspace_release)
        self.gif_preview_image=None
        self.gif_preview_canvas.create_text(320,220,text="Dodaj screenshoty, aby rozpocząć.",fill="#77849a",font=("Segoe UI",11),tags="placeholder")
        workspace_controls=tk.Frame(preview_card,bg=panel); workspace_controls.pack(fill="x",pady=(8,0))
        tk.Label(workspace_controls,text="STÓŁ ROBOCZY",bg=panel,fg=muted,font=("Segoe UI",8,"bold")).pack(side="left")
        self.gif_workspace_size_label=tk.Label(workspace_controls,text=f"{self.gif_output_width} × {self.gif_output_height} px",bg=panel,fg="#d8ceff",font=("Segoe UI",8,"bold")); self.gif_workspace_size_label.pack(side="left",padx=(10,0))
        tk.Label(workspace_controls,text="ZOOM",bg=panel,fg=muted,font=("Segoe UI",8,"bold")).pack(side="right",padx=(10,0))
        self.gif_zoom_var=tk.IntVar(value=100)
        tk.Scale(workspace_controls,from_=50,to=200,orient="horizontal",showvalue=False,resolution=5,variable=self.gif_zoom_var,bg=panel,fg=white,troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=16,width=10,length=120,command=lambda _value:self.render_gif_preview_frame()).pack(side="right")
        controls=tk.Frame(preview_card,bg=panel); controls.pack(fill="x",pady=(12,0))
        self.gif_play_button=tk.Button(controls,text="▶  ODTWÓRZ",command=self.toggle_gif_preview,bg="#168553",fg="white",activebackground="#1da365",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=12,pady=7); self.gif_play_button.pack(side="left")
        self.gif_current_time_label=tk.Label(controls,text="00:00.00 / 00:00.00",bg=panel,fg="#d8ceff",font=("Consolas",9,"bold")); self.gif_current_time_label.pack(side="left",padx=(16,0))
        self.gif_size_label=tk.Label(controls,text="Brak klatek",bg=panel,fg=muted,font=("Segoe UI",8)); self.gif_size_label.pack(side="right")
        self.gif_estimate_label=tk.Label(preview_card,text="Szacowany rozmiar: —",bg=panel,fg="#bcb0ed",font=("Segoe UI",8,"bold"),anchor="e"); self.gif_estimate_label.pack(fill="x",pady=(7,0))

        timeline_card=tk.Frame(self,bg=panel,highlightthickness=1,highlightbackground="#2a3445",padx=14,pady=11); timeline_card.pack(fill="x",padx=22,pady=(0,18))
        timeline_head=tk.Frame(timeline_card,bg=panel); timeline_head.pack(fill="x")
        tk.Label(timeline_head,text="TIMELINE",bg=panel,fg=white,font=("Segoe UI",10,"bold")).pack(side="left")
        tk.Label(timeline_head,text="V1  •  KLATKI WIDEO",bg="#202b3d",fg="#bcb0ed",font=("Segoe UI",7,"bold"),padx=8,pady=3).pack(side="left",padx=(12,0))
        tk.Label(timeline_head,text="Przeciągnij klip, aby zmienić kolejność  •  krawędzie zmieniają czas  •  kółko myszy: zoom",bg=panel,fg=muted,font=("Segoe UI",7)).pack(side="left",padx=(12,0))
        self.gif_timeline_canvas=tk.Canvas(timeline_card,bg="#0b111b",height=142,highlightthickness=0)
        self.gif_timeline_canvas.pack(fill="x",pady=(8,0))
        self.gif_timeline_scroll=ttk.Scrollbar(timeline_card,orient="horizontal",command=self.gif_timeline_canvas.xview,style="Dark.Horizontal.TScrollbar")
        self.gif_timeline_scroll.pack(fill="x",pady=(3,0))
        self.gif_timeline_canvas.configure(xscrollcommand=self.gif_timeline_scroll.set)
        self.gif_timeline_items=[]; self.gif_timeline_photos=[]; self.gif_timeline_mode=None
        self.gif_timeline_canvas.bind("<ButtonPress-1>",self.timeline_press)
        self.gif_timeline_canvas.bind("<B1-Motion>",self.timeline_motion)
        self.gif_timeline_canvas.bind("<ButtonRelease-1>",self.timeline_release)
        self.gif_timeline_canvas.bind("<MouseWheel>",self.timeline_zoom)
        self.gif_timeline_canvas.bind("<Configure>",lambda _event:self.refresh_gif_timeline())

        right_shell=tk.Frame(body,bg=bg,width=406); right_shell.pack(side="right",fill="y"); right_shell.pack_propagate(False)
        right_canvas=tk.Canvas(right_shell,bg=bg,highlightthickness=0,width=390)
        right_scroll=ttk.Scrollbar(right_shell,orient="vertical",command=right_canvas.yview,style="Dark.Vertical.TScrollbar")
        right_canvas.configure(yscrollcommand=right_scroll.set); right_canvas.pack(side="left",fill="both",expand=True); right_scroll.pack(side="right",fill="y")
        right=tk.Frame(right_canvas,bg=bg,width=390,padx=4)
        right_window=right_canvas.create_window((0,0),window=right,anchor="nw")
        right.bind("<Configure>",lambda _e:right_canvas.configure(scrollregion=right_canvas.bbox("all")))
        right_canvas.bind("<Configure>",lambda e:right_canvas.itemconfigure(right_window,width=e.width))
        def wheel_gif_options(event):
            top=self.winfo_pointery(); left_edge=right_shell.winfo_rootx(); top_edge=right_shell.winfo_rooty()
            if left_edge<=self.winfo_pointerx()<=left_edge+right_shell.winfo_width() and top_edge<=top<=top_edge+right_shell.winfo_height():
                right_canvas.yview_scroll(int(-event.delta/120),"units"); return "break"
        right_canvas.bind_all("<MouseWheel>",wheel_gif_options)
        add_card=tk.Frame(right,bg=panel,highlightthickness=1,highlightbackground="#2a3445",padx=14,pady=14); add_card.pack(fill="x",pady=(0,12))
        tk.Label(add_card,text="DODAJ KLATKI",bg=panel,fg=white,font=("Segoe UI",10,"bold")).pack(anchor="w")
        tk.Label(add_card,text="Przeciągnij pliki tutaj albo wybierz je z dysku.",bg=panel,fg=muted,font=("Segoe UI",8)).pack(anchor="w",pady=(3,10))
        drop=tk.Label(add_card,text="＋\nPRZECIĄGNIJ SCREENSHOTY",bg="#101621",fg="#bcb0ed",font=("Segoe UI",9,"bold"),height=4,relief="flat",bd=0)
        drop.pack(fill="x",pady=(0,8))
        tk.Button(add_card,text="Wybierz pliki z dysku",command=self.choose_gif_files,bg=purple,fg="white",activebackground="#8a6bec",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",pady=8).pack(fill="x")
        if DND_FILES is not None:
            try:
                drop.drop_target_register(DND_FILES); drop.dnd_bind("<<Drop>>",lambda event:self.add_gif_files(self.tk.splitlist(event.data)))
            except tk.TclError: pass

        settings=tk.Frame(right,bg=panel,highlightthickness=1,highlightbackground="#2a3445",padx=14,pady=14); settings.pack(fill="x",pady=(0,12))
        tk.Label(settings,text="ODTWARZANIE",bg=panel,fg=white,font=("Segoe UI",10,"bold")).pack(anchor="w")
        self.gif_loop_var=tk.BooleanVar(value=True); self.gif_repeat_var=tk.IntVar(value=1)
        tk.Checkbutton(settings,text="Zapętlenie bez końca",variable=self.gif_loop_var,bg=panel,fg="#d7dbea",selectcolor="#252e3d",activebackground=panel,activeforeground="white",font=("Segoe UI",9),command=self.update_gif_repeat_state).pack(anchor="w",pady=(8,4))
        repeat_row=tk.Frame(settings,bg=panel); repeat_row.pack(fill="x")
        tk.Label(repeat_row,text="Liczba powtórzeń",bg=panel,fg=muted,font=("Segoe UI",8)).pack(side="left")
        self.gif_repeat_spin=tk.Spinbox(repeat_row,from_=1,to=999,textvariable=self.gif_repeat_var,width=7,bg=field,fg=white,insertbackground="white",buttonbackground="#252e3d",relief="flat",highlightthickness=1,highlightbackground="#30394b",font=("Segoe UI",9,"bold"))
        self.gif_repeat_spin.pack(side="right",ipady=5); self.update_gif_repeat_state()

        size_card=tk.Frame(right,bg=panel,highlightthickness=1,highlightbackground="#2a3445",padx=14,pady=12); size_card.pack(fill="x",pady=(0,12))
        tk.Label(size_card,text="ROZMIAR I JAKOŚĆ",bg=panel,fg=white,font=("Segoe UI",10,"bold")).pack(anchor="w")
        size_row=tk.Frame(size_card,bg=panel); size_row.pack(fill="x",pady=(8,5))
        self.gif_width_var=tk.StringVar(value=str(self.gif_output_width)); self.gif_height_var=tk.StringVar(value=str(self.gif_output_height))
        tk.Entry(size_row,textvariable=self.gif_width_var,width=7,bg="#101621",fg=white,insertbackground="white",relief="flat",font=("Segoe UI",9,"bold"),justify="center").pack(side="left",ipady=5)
        tk.Label(size_row,text="×",bg=panel,fg="#77849a").pack(side="left",padx=5)
        tk.Entry(size_row,textvariable=self.gif_height_var,width=7,bg="#101621",fg=white,insertbackground="white",relief="flat",font=("Segoe UI",9,"bold"),justify="center").pack(side="left",ipady=5)
        tk.Button(size_row,text="Zastosuj",command=self.apply_gif_size,bg="#202938",fg="#d9deea",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=9,pady=6).pack(side="right")
        tk.Label(size_card,text="Preset kolorów",bg=panel,fg=muted,font=("Segoe UI",7,"bold")).pack(anchor="w",pady=(3,0))
        self.gif_quality_combo=ttk.Combobox(size_card,textvariable=self.gif_quality_var,values=("Wysoka — 256 kolorów","Standard — 128 kolorów","Lekka — 64 kolory","Czarno-biały — 2 kolory"),state="readonly",style="Dark.TCombobox")
        self.gif_quality_combo.pack(fill="x",pady=(4,0))
        tk.Label(size_card,text="Kompresja pliku",bg=panel,fg=muted,font=("Segoe UI",7,"bold")).pack(anchor="w",pady=(5,0))
        self.gif_compression_combo=ttk.Combobox(size_card,textvariable=self.gif_compression_var,values=("Bez kompresji","Standard","Maksymalna"),state="readonly",style="Dark.TCombobox")
        self.gif_compression_combo.pack(fill="x",pady=(5,0))
        self.gif_quality_combo.bind("<<ComboboxSelected>>",lambda _e:self.schedule_gif_refresh())
        self.gif_compression_combo.bind("<<ComboboxSelected>>",lambda _e:self.schedule_gif_refresh())

        effects=tk.Frame(right,bg=panel,highlightthickness=1,highlightbackground="#2a3445",padx=14,pady=12); effects.pack(fill="x",pady=(0,12))
        tk.Label(effects,text="EFEKTY I TEMPO",bg=panel,fg=white,font=("Segoe UI",10,"bold")).pack(anchor="w")
        effect_row=tk.Frame(effects,bg=panel); effect_row.pack(fill="x",pady=(8,5))
        tk.Label(effect_row,text="Przejście",bg=panel,fg=muted,font=("Segoe UI",8)).pack(side="left")
        transition_combo=ttk.Combobox(effect_row,textvariable=self.gif_transition_var,values=("Brak","Przenikanie","Przesunięcie","Przesunięcie pionowe","Zoom","Ściemnienie","Rozmycie","Błysk","Zasłona w lewo","Zasłona w prawo"),state="readonly",width=20,style="Dark.TCombobox"); transition_combo.pack(side="right")
        transition_combo.bind("<<ComboboxSelected>>",lambda _e:self.schedule_gif_refresh())
        transition_row=tk.Frame(effects,bg=panel); transition_row.pack(fill="x",pady=2)
        tk.Label(transition_row,text="Czas przejścia",bg=panel,fg=muted,font=("Segoe UI",8)).pack(side="left")
        tk.Spinbox(transition_row,from_=50,to=5000,increment=50,textvariable=self.gif_transition_ms_var,width=7,bg="#101621",fg=white,insertbackground="white",buttonbackground="#252e3d",relief="flat",font=("Segoe UI",8,"bold")).pack(side="right",ipady=3)
        duration_row=tk.Frame(effects,bg=panel); duration_row.pack(fill="x",pady=2)
        tk.Label(duration_row,text="Długość każdej klatki",bg=panel,fg=muted,font=("Segoe UI",8)).pack(side="left")
        duration_controls=tk.Frame(duration_row,bg=panel); duration_controls.pack(side="right")
        tk.Spinbox(duration_controls,from_=0.01,to=60.0,increment=0.01,format="%.3f",textvariable=self.gif_frame_duration_var,width=7,bg="#101621",fg=white,insertbackground="white",buttonbackground="#252e3d",relief="flat",font=("Segoe UI",8,"bold")).pack(side="left",ipady=3)
        tk.Label(duration_controls,text="s",bg=panel,fg=muted,font=("Segoe UI",8)).pack(side="left",padx=(4,0))
        self.gif_frame_duration_var.trace_add("write",lambda *_args:self.schedule_gif_frame_duration_apply())
        fps_row=tk.Frame(effects,bg=panel); fps_row.pack(fill="x",pady=2)
        tk.Label(fps_row,text="FPS przejścia",bg=panel,fg=muted,font=("Segoe UI",8)).pack(side="left")
        fps_controls=tk.Frame(fps_row,bg=panel); fps_controls.pack(side="right")
        tk.Spinbox(fps_controls,from_=1,to=60,textvariable=self.gif_fps_var,width=5,bg="#101621",fg=white,insertbackground="white",buttonbackground="#252e3d",relief="flat",font=("Segoe UI",8,"bold")).pack(side="left",ipady=3)
        tk.Button(fps_controls,text="Ustaw FPS",command=self.apply_gif_fps,bg="#202938",fg="#d9deea",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",7,"bold"),cursor="hand2",padx=6,pady=4).pack(side="left",padx=(5,0))
        frames_card=tk.Frame(right,bg=panel,highlightthickness=1,highlightbackground="#2a3445",padx=10,pady=10)
        frames_head=tk.Frame(frames_card,bg=panel); frames_head.pack(fill="x")
        tk.Label(frames_head,text="KLATKI",bg=panel,fg=white,font=("Segoe UI",10,"bold")).pack(side="left")
        tk.Label(frames_head,text="przeciągnij ≡, aby zmienić kolejność",bg=panel,fg=muted,font=("Segoe UI",7)).pack(side="left",padx=(10,0))
        self.gif_count_label=tk.Label(frames_head,text="0",bg="#252e3d",fg="#d8ceff",font=("Segoe UI",8,"bold"),padx=8,pady=2); self.gif_count_label.pack(side="right")
        shell=tk.Frame(frames_card,bg="#0f131c"); shell.pack(fill="both",expand=True,pady=(8,0))
        canvas=tk.Canvas(shell,bg="#0f131c",highlightthickness=0); scroll=ttk.Scrollbar(shell,orient="vertical",command=canvas.yview,style="Dark.Vertical.TScrollbar"); canvas.configure(yscrollcommand=scroll.set)
        canvas.pack(side="left",fill="both",expand=True); scroll.pack(side="right",fill="y")
        self.gif_rows_frame=tk.Frame(canvas,bg="#0f131c"); rows_window=canvas.create_window((0,0),window=self.gif_rows_frame,anchor="nw")
        self.gif_rows_frame.bind("<Configure>",lambda _e:canvas.configure(scrollregion=canvas.bbox("all"))); canvas.bind("<Configure>",lambda e:canvas.itemconfigure(rows_window,width=e.width))
        for variable in (self.gif_transition_ms_var,self.gif_fps_var,self.gif_loop_var,self.gif_repeat_var):
            variable.trace_add("write",lambda *_args:self.schedule_gif_refresh())
        self.refresh_gif_rows()

    def refresh_gif_timeline(self):
        canvas=getattr(self,"gif_timeline_canvas",None)
        if canvas is None or not canvas.winfo_exists(): return
        canvas.delete("all"); self.gif_timeline_items=[]; self.gif_timeline_photos=[]; self.gif_timeline_playhead_line=None; self.gif_timeline_playhead_arrow=None
        if not self.gif_frames:
            canvas.create_text(12,55,text="Dodaj klatki, aby rozpocząć montaż animacji.",anchor="w",fill="#66748b",font=("Segoe UI",9),tags="empty")
            canvas.configure(scrollregion=(0,0,max(canvas.winfo_width(),400),142)); return
        track_left=96; scale=float(getattr(self,"gif_timeline_zoom",0.24)); x=track_left; clip_y=36; clip_h=76
        self.gif_timeline_px_per_ms=scale
        transition_ms=max(0,int(self.gif_transition_ms_var.get())) if self.gif_transition_var.get()!="Brak" else 0
        canvas.create_rectangle(0,0,track_left-8,142,fill="#121b29",outline="")
        canvas.create_line(track_left-8,0,track_left-8,142,fill="#33445d")
        canvas.create_text(18,56,text="V1",anchor="w",fill="#d8ceff",font=("Segoe UI",10,"bold"))
        canvas.create_text(18,76,text="WIDEO",anchor="w",fill="#718097",font=("Segoe UI",7,"bold"))
        canvas.create_line(track_left,24,track_left,118,fill="#38465c")
        for index,frame in enumerate(self.gif_frames):
            duration=max(10,int(frame["duration"]))
            width=max(3,round(duration*scale))
            right=x+width
            canvas.create_rectangle(x,clip_y,right,clip_y+clip_h,fill="#1c2738",outline="#4b5f7e",width=1,tags=("clip",f"clip_{index}"))
            canvas.create_rectangle(x,clip_y,right,clip_y+4,fill="#7659d6",outline="",tags=("clip",f"clip_{index}"))
            if width>=42:
                thumb=frame["image"].copy(); thumb.thumbnail((max(12,width-12),46),Image.Resampling.LANCZOS)
                photo=ImageTk.PhotoImage(thumb); self.gif_timeline_photos.append(photo)
                canvas.create_image(x+6,clip_y+12,image=photo,anchor="nw",tags=("clip",f"clip_{index}"))
                canvas.create_text(x+6,clip_y+66,text=f"{index+1:02d}",anchor="w",fill="#d8ceff",font=("Segoe UI",8,"bold"),tags=("clip",f"clip_{index}"))
                canvas.create_text(right-6,clip_y+66,text=f"{duration/1000:.2f}s",anchor="e",fill="#9eabc0",font=("Segoe UI",7),tags=("clip",f"clip_{index}"))
            handle_w=max(1,min(4,width//3))
            canvas.create_rectangle(x,clip_y+8,x+handle_w,clip_y+clip_h-8,fill="#a88dff",outline="",tags=("handle",f"clip_{index}"))
            canvas.create_rectangle(right-handle_w,clip_y+8,right,clip_y+clip_h-8,fill="#a88dff",outline="",tags=("handle",f"clip_{index}"))
            self.gif_timeline_items.append((x,right,index)); x=right
            has_outgoing_transition=bool(transition_ms and (index<len(self.gif_frames)-1 or (self.gif_loop_var.get() and len(self.gif_frames)>1)))
            if has_outgoing_transition:
                transition_width=max(3,transition_ms*scale)
                canvas.create_rectangle(x,clip_y+12,x+transition_width,clip_y+clip_h-8,fill="#302744",outline="#7659d6",dash=(3,2),tags=("transition",))
                canvas.create_text(x+transition_width/2,clip_y+28,text=f"FX  {transition_ms/1000:.2f} s",fill="#d8ceff",font=("Segoe UI",7,"bold"),tags=("transition",))
                x+=transition_width
        transition_count=max(0,len(self.gif_frames)-1)+(1 if transition_ms and self.gif_loop_var.get() and len(self.gif_frames)>1 else 0)
        content_right=max(x,track_left); total_ms=max(1,sum(max(10,int(frame["duration"])) for frame in self.gif_frames)+transition_ms*transition_count)
        self.gif_timeline_content_left=track_left; self.gif_timeline_content_right=content_right; self.gif_timeline_total_ms=total_ms
        if not getattr(self,"gif_preview_playing",False):
            self.gif_playback_total_ms=total_ms
            self.gif_playback_elapsed_ms=min(int(getattr(self,"gif_playback_elapsed_ms",0)),total_ms-1)
        canvas.create_line(track_left,118,max(x,canvas.winfo_width()),118,fill="#28364a")
        for tick in range(0,total_ms+1,1000):
            tick_x=track_left+tick*scale
            canvas.create_line(tick_x,16,tick_x,25,fill="#73829a")
            canvas.create_text(tick_x+3,7,text=f"{tick/1000:.0f}s",anchor="nw",fill="#718097",font=("Segoe UI",7))
        canvas.configure(scrollregion=(0,0,max(x+12,canvas.winfo_width()),142))
        self.update_gif_playhead()

    def timeline_zoom(self,event):
        """Zoom the timeline around the mouse pointer using the wheel."""
        canvas=getattr(self,"gif_timeline_canvas",None)
        if canvas is None or not canvas.winfo_exists() or not self.gif_frames: return "break"
        old_scale=float(getattr(self,"gif_timeline_zoom",0.24))
        pointer_x=canvas.canvasx(event.x)
        anchor_ms=max(0.0,(pointer_x-getattr(self,"gif_timeline_content_left",96))/max(0.001,old_scale))
        factor=1.2 if event.delta>0 else (1/1.2 if event.delta<0 else 1.0)
        new_scale=max(0.08,min(5.0,old_scale*factor))
        if abs(new_scale-old_scale)<0.0001: return "break"
        self.gif_timeline_zoom=new_scale
        self.refresh_gif_timeline()
        target_x=self.gif_timeline_content_left+anchor_ms*new_scale
        region_width=max(canvas.winfo_width(),self.gif_timeline_content_right+12)
        canvas.xview_moveto(max(0.0,min(1.0,(target_x-event.x)/region_width)))
        return "break"

    @staticmethod
    def format_timecode(milliseconds):
        milliseconds=max(0,int(milliseconds)); seconds=milliseconds//1000; minutes=seconds//60
        return f"{minutes:02d}:{seconds%60:02d}.{(milliseconds%1000)//10:02d}"

    def update_gif_playhead(self):
        canvas=getattr(self,"gif_timeline_canvas",None)
        if canvas is None or not canvas.winfo_exists(): return
        total=max(1,int(getattr(self,"gif_playback_total_ms",0) or getattr(self,"gif_timeline_total_ms",1)))
        if getattr(self,"gif_playback_started_at",0):
            elapsed=int((time.monotonic()-self.gif_playback_started_at)*1000)%total
        else: elapsed=int(getattr(self,"gif_playback_elapsed_ms",0))
        left=getattr(self,"gif_timeline_content_left",96); right=getattr(self,"gif_timeline_content_right",left)
        x=left+elapsed*getattr(self,"gif_timeline_px_per_ms",0.24)
        self.gif_timeline_playhead_x=x
        line=getattr(self,"gif_timeline_playhead_line",None); arrow=getattr(self,"gif_timeline_playhead_arrow",None)
        valid_line=line is not None and bool(canvas.find_withtag(line)); valid_arrow=arrow is not None and bool(canvas.find_withtag(arrow))
        if not valid_line: self.gif_timeline_playhead_line=canvas.create_line(x,16,x,119,fill="#ff5c70",width=2,tags="playhead")
        else: canvas.coords(line,x,16,x,119)
        if not valid_arrow: self.gif_timeline_playhead_arrow=canvas.create_polygon(x-5,16,x+5,16,x,25,fill="#ff5c70",outline="",tags="playhead")
        else: canvas.coords(arrow,x-5,16,x+5,16,x,25)
        label=getattr(self,"gif_current_time_label",None)
        if label is not None: label.config(text=f"{self.format_timecode(elapsed)} / {self.format_timecode(total)}")

    def animate_gif_playhead(self):
        if getattr(self,"_gif_preview_job",None) is None: return
        self.update_gif_playhead()
        self._gif_playhead_job=self.after(16,self.animate_gif_playhead)

    def timeline_press(self,event):
        canvas=self.gif_timeline_canvas; x=canvas.canvasx(event.x); self.gif_timeline_drag_start=x; self.gif_timeline_drag_started=False; self.gif_timeline_drag_target=None; self.gif_timeline_drag_index=None
        playhead_x=getattr(self,"gif_timeline_playhead_x",None)
        if getattr(self,"gif_timeline_content_left",0)<=x<=getattr(self,"gif_timeline_content_right",0) and (event.y<=29 or (playhead_x is not None and abs(x-playhead_x)<=9)):
            if self.gif_preview_playing: self.stop_gif_preview()
            self.gif_timeline_mode="seek"; canvas.configure(cursor="sb_h_double_arrow"); self.seek_gif_timeline(x); return
        for left,right,index in self.gif_timeline_items:
            if left<=x<=right:
                self.gif_selected_frame_index=index
                if getattr(self,"_gif_preview_job",None) is None:
                    self.gif_preview_image=self.composite_gif_frame(self.gif_frames[index]); self.render_gif_preview_frame()
                self.gif_timeline_drag_index=index; self.gif_timeline_start_duration=self.gif_frames[index]["duration"]
                self.gif_timeline_drag_offset=x-(left+right)/2
                edge_width=max(3,min(8,(right-left)/4))
                if x-left<=edge_width: self.gif_timeline_mode="resize_left"
                elif right-x<=edge_width: self.gif_timeline_mode="resize_right"
                else: self.gif_timeline_mode="reorder"
                canvas.configure(cursor="sb_h_double_arrow" if self.gif_timeline_mode.startswith("resize") else "hand2")
                return

    def timeline_motion(self,event):
        index=getattr(self,"gif_timeline_drag_index",None); mode=getattr(self,"gif_timeline_mode",None)
        x=self.gif_timeline_canvas.canvasx(event.x)
        if mode=="seek": self.seek_gif_timeline(x,render=False); return
        if index is None: return
        if mode in ("resize_left","resize_right"):
            delta=round((x-self.gif_timeline_drag_start)/self.gif_timeline_px_per_ms/10)*10
            duration=self.gif_timeline_start_duration-delta if mode=="resize_left" else self.gif_timeline_start_duration+delta
            self.gif_frames[index]["duration"]=max(10,min(60000,duration)); self.schedule_timeline_redraw(); return
        if mode!="reorder": return
        if not self.gif_timeline_drag_started and abs(x-self.gif_timeline_drag_start)<6: return
        if not self.gif_timeline_drag_started:
            self.gif_timeline_drag_started=True
            left,right,_=self.gif_timeline_items[index]
            self.gif_timeline_canvas.itemconfigure(f"clip_{index}",state="hidden")
            self.gif_timeline_drag_ghost=self.gif_timeline_canvas.create_rectangle(left,36,right,112,fill="#293752",outline="#b59cff",width=2,dash=(5,3),tags="ghost_rect")
            ghost_thumb=self.gif_frames[index]["image"].copy(); ghost_thumb.thumbnail((max(55,round((right-left)-18)),46),Image.Resampling.LANCZOS)
            ghost_thumb=Image.blend(ghost_thumb,Image.new("RGB",ghost_thumb.size,"#293752"),0.45)
            self.gif_timeline_drag_photo=ImageTk.PhotoImage(ghost_thumb)
            self.gif_timeline_canvas.create_image(left+8,48,image=self.gif_timeline_drag_photo,anchor="nw",tags="ghost_image")
            self.gif_timeline_canvas.create_text((left+right)/2,75,text="PRZENOSZENIE",fill="#d8ceff",font=("Segoe UI",8,"bold"),tags="ghost_text")
        centers=[(left+right)/2 for left,right,item_index in self.gif_timeline_items if item_index!=index]
        slot=sum(1 for center in centers if x>center)
        self.gif_timeline_drag_target=slot
        ghost_x=x-self.gif_timeline_drag_offset
        original_left,original_right,_=self.gif_timeline_items[index]; ghost_width=original_right-original_left
        self.gif_timeline_canvas.coords("ghost_rect",ghost_x,36,ghost_x+ghost_width,112)
        self.gif_timeline_canvas.coords("ghost_image",ghost_x+8,48)
        self.gif_timeline_canvas.coords("ghost_text",ghost_x+ghost_width/2,75)
        self.gif_timeline_canvas.delete("insert_marker")
        visible=[item for item in self.gif_timeline_items if item[2]!=index]
        marker_x=visible[slot][0]-4 if slot<len(visible) else (visible[-1][1]+4 if visible else 12)
        self.gif_timeline_canvas.create_line(marker_x,27,marker_x,120,fill="#d8ceff",width=3,tags="insert_marker")

    def timeline_release(self,event):
        index=getattr(self,"gif_timeline_drag_index",None); mode=getattr(self,"gif_timeline_mode",None)
        started=getattr(self,"gif_timeline_drag_started",False); target=getattr(self,"gif_timeline_drag_target",None)
        self.gif_timeline_drag_index=None; self.gif_timeline_mode=None; self.gif_timeline_drag_started=False; self.gif_timeline_drag_target=None; self.gif_timeline_canvas.configure(cursor="")
        if mode=="seek":
            self.seek_gif_timeline(self.gif_timeline_canvas.canvasx(event.x),render=True); return
        if index is None: return
        self.gif_timeline_canvas.delete("ghost_rect","ghost_image","ghost_text","insert_marker")
        if mode=="reorder" and started and target is not None:
            frame=self.gif_frames.pop(index); new_index=max(0,min(len(self.gif_frames),target)); self.gif_frames.insert(new_index,frame); self.gif_selected_frame_index=new_index
            self.refresh_gif_rows(); self.schedule_gif_refresh()
        elif mode=="reorder" and started:
            self.refresh_gif_timeline(); self.schedule_gif_refresh()
        else:
            self.schedule_gif_refresh()

    def seek_gif_timeline(self,x,render=True):
        left=getattr(self,"gif_timeline_content_left",96); right=getattr(self,"gif_timeline_content_right",left); span=max(1,right-left)
        ratio=max(0.0,min(1.0,(x-left)/span))
        animation=getattr(self,"gif_preview_animation",[]); durations=getattr(self,"gif_preview_durations",[])
        if not animation:
            animation,durations=self.build_gif_animation(preview=True)
            if not animation: return
            self.gif_preview_animation=animation; self.gif_preview_durations=durations
        total=max(1,sum(durations)); self.gif_playback_total_ms=total
        target=min(total-1,round(total*ratio)); elapsed=0; frame_index=0
        for frame_index,duration in enumerate(durations):
            if elapsed+duration>target: break
            elapsed+=duration
        self.gif_playback_total_ms=total; self.gif_playback_elapsed_ms=target
        if getattr(self,"_gif_preview_job",None) is not None: self.gif_playback_started_at=time.monotonic()-target/1000
        self.update_gif_playhead()
        self.gif_preview_index=(frame_index+1)%len(animation)
        if render or frame_index!=getattr(self,"_gif_scrub_frame",-1):
            self._gif_scrub_frame=frame_index
            self.gif_preview_image=animation[frame_index].copy(); self.render_gif_preview_frame()

    def schedule_timeline_redraw(self):
        job=getattr(self,"_gif_timeline_redraw_job",None)
        if job:
            try: self.after_cancel(job)
            except tk.TclError: pass
        self._gif_timeline_redraw_job=self.after(16,self._run_timeline_redraw)

    def _run_timeline_redraw(self):
        self._gif_timeline_redraw_job=None
        if getattr(self,"gif_timeline_mode",None) not in ("resize_left","resize_right"): return
        self.refresh_gif_timeline()

    def schedule_gif_refresh(self):
        """Debounced live update for the preview and size estimate."""
        if not hasattr(self,"gif_preview_canvas"): return
        self.gif_preview_animation=[]; self.gif_preview_durations=[]; self._gif_scrub_frame=-1
        job=getattr(self,"_gif_live_refresh_job",None)
        if job:
            try: self.after_cancel(job)
            except tk.TclError: pass
        self._gif_live_refresh_job=self.after(180,self.refresh_gif_preview)

    def refresh_gif_preview(self):
        self._gif_live_refresh_job=None
        self.refresh_gif_timeline()
        if self.gif_frames and self.gif_preview_playing:
            self.play_gif_preview()
        elif self.gif_frames:
            index=max(0,min(len(self.gif_frames)-1,int(getattr(self,"gif_selected_frame_index",0)))); self.gif_preview_image=self.composite_gif_frame(self.gif_frames[index]); self.render_gif_preview_frame()
        self.schedule_gif_estimate()

    def update_gif_repeat_state(self):
        if hasattr(self,"gif_repeat_spin"):
            self.gif_repeat_spin.config(state="disabled" if self.gif_loop_var.get() else "normal")

    def choose_gif_files(self):
        paths=filedialog.askopenfilenames(initialdir=self.settings.get("input_dir",str(Path.home()/"Desktop")),filetypes=[("Obrazy","*.png *.jpg *.jpeg *.webp *.bmp"),("Wszystkie pliki","*.*")])
        if paths: self.add_gif_files(paths)

    def add_gif_files(self,paths):
        duration=self.current_gif_frame_duration_ms()
        allowed={".png",".jpg",".jpeg",".webp",".bmp"}
        for path in paths:
            path=str(path)
            if Path(path).suffix.casefold() not in allowed: continue
            try:
                with Image.open(path) as source: image=source.convert("RGB")
            except Exception: continue
            self.gif_frames.append({"path":path,"image":image,"duration":duration,"rect":self.initial_gif_rect(image)})
            self.settings["input_dir"]=str(Path(path).parent)
        save_settings(self.settings); self.refresh_gif_rows(); self.schedule_gif_refresh()

    def refresh_gif_rows(self):
        if not hasattr(self,"gif_rows_frame"): return
        for child in self.gif_rows_frame.winfo_children(): child.destroy()
        for index,frame in enumerate(self.gif_frames):
            row=tk.Frame(self.gif_rows_frame,bg="#171f2c",highlightthickness=1,highlightbackground="#283347",padx=7,pady=6); row.pack(fill="x",pady=3)
            drag_handle=tk.Label(row,text="≡",bg="#171f2c",fg="#8f9ab0",font=("Segoe UI",14,"bold"),cursor="hand2"); drag_handle.pack(side="left",padx=(0,5))
            drag_handle.bind("<Button-1>",lambda event,i=index:self.start_gif_drag(event,i)); drag_handle.bind("<ButtonRelease-1>",self.finish_gif_drag)
            thumb=frame["image"].copy(); thumb.thumbnail((58,42),Image.Resampling.LANCZOS); photo=ImageTk.PhotoImage(thumb); row._photo=photo
            tk.Label(row,image=photo,bg="#171f2c",width=58,height=42).pack(side="left")
            info=tk.Frame(row,bg="#171f2c"); info.pack(side="left",fill="x",expand=True,padx=(8,5))
            tk.Label(info,text=f"{index+1}.  {Path(frame['path']).name}",bg="#171f2c",fg="#f5f6fb",font=("Segoe UI",8,"bold"),anchor="w").pack(fill="x")
            tk.Label(info,text=f"{frame['image'].width} × {frame['image'].height} px",bg="#171f2c",fg="#77849a",font=("Segoe UI",7),anchor="w").pack(fill="x",pady=(3,0))
            duration=tk.IntVar(value=frame["duration"]); frame["duration_var"]=duration
            duration.trace_add("write",lambda *_args,f=frame,v=duration:self.set_gif_duration(f,v))
            duration_box=tk.Spinbox(row,from_=10,to=60000,increment=10,textvariable=duration,width=7,bg="#101621",fg="#f5f6fb",insertbackground="white",buttonbackground="#252e3d",relief="flat",highlightthickness=1,highlightbackground="#30394b",font=("Segoe UI",8,"bold"))
            duration_box.pack(side="right",ipady=4); tk.Label(row,text="ms",bg="#171f2c",fg="#929db2",font=("Segoe UI",7)).pack(side="right",padx=(3,5))
            buttons=tk.Frame(row,bg="#171f2c"); buttons.pack(side="right",padx=(4,4))
            tk.Button(buttons,text="↑",command=lambda i=index:self.move_gif_frame(i,-1),bg="#202938",fg="#d9deea",relief="flat",bd=0,width=2).pack(side="left")
            tk.Button(buttons,text="↓",command=lambda i=index:self.move_gif_frame(i,1),bg="#202938",fg="#d9deea",relief="flat",bd=0,width=2).pack(side="left",padx=(3,0))
            tk.Button(buttons,text="×",command=lambda i=index:self.remove_gif_frame(i),bg="#202938",fg="#ffb4c0",relief="flat",bd=0,width=2).pack(side="left",padx=(3,0))
        if hasattr(self,"gif_count_label"): self.gif_count_label.config(text=str(len(self.gif_frames)))
        if hasattr(self,"gif_size_label"):
            self.gif_size_label.config(text=(f"{len(self.gif_frames)} klatek" if self.gif_frames else "Brak klatek"))
        self.refresh_gif_timeline()
        self.schedule_gif_estimate()

    def start_gif_drag(self,event,index):
        self.gif_drag_index=index; self.gif_drag_y=event.y_root

    def finish_gif_drag(self,event):
        index=getattr(self,"gif_drag_index",None); self.gif_drag_index=None
        if index is None or not (0<=index<len(self.gif_frames)): return
        centers=[]
        for row in self.gif_rows_frame.winfo_children(): centers.append(row.winfo_rooty()+row.winfo_height()/2)
        if not centers: return
        target=min(range(len(centers)),key=lambda i:abs(centers[i]-event.y_root))
        if target!=index:
            frame=self.gif_frames.pop(index); self.gif_frames.insert(target,frame); self.refresh_gif_rows(); self.schedule_gif_refresh()

    def set_gif_duration(self,frame,variable):
        try: frame["duration"]=max(10,min(60000,int(variable.get())))
        except (ValueError,tk.TclError): pass
        self.schedule_gif_refresh()

    def compression_settings(self):
        quality=self.gif_quality_var.get()
        quality_colors=2 if quality.startswith("Czarno-biały") else 256 if quality.startswith("Wysoka") else 128 if quality.startswith("Standard") else 64
        mode=self.gif_compression_var.get()
        if mode=="Bez kompresji": return quality_colors,False
        if mode=="Maksymalna": return min(quality_colors,64),True
        return min(quality_colors,128),True

    def quantize_gif_image(self,image,colors=None):
        colors=colors or self.compression_settings()[0]
        if self.gif_quality_var.get().startswith("Czarno-biały"):
            monochrome=Image.eval(image.convert("L"),lambda pixel:255 if pixel>=128 else 0)
            return monochrome.convert("P",palette=Image.Palette.ADAPTIVE,colors=2)
        return image.quantize(colors=colors,method=Image.Quantize.MEDIANCUT).convert("P")

    def schedule_gif_estimate(self):
        if not hasattr(self,"gif_estimate_label"): return
        if self._gif_estimate_job:
            try: self.after_cancel(self._gif_estimate_job)
            except tk.TclError: pass
        self._gif_estimate_job=self.after(250,self.update_gif_estimate)

    def update_gif_estimate(self):
        self._gif_estimate_job=None
        if not self.gif_frames:
            self.gif_estimate_label.config(text="Szacowany rozmiar: —"); return
        try:
            images,durations=self.build_gif_animation(preview=True); colors,optimize=self.compression_settings(); paletted=[self.quantize_gif_image(image,colors) for image in images]; buffer=io.BytesIO(); paletted[0].save(buffer,format="GIF",save_all=True,append_images=paletted[1:],duration=durations,loop=0 if self.gif_loop_var.get() else max(1,int(self.gif_repeat_var.get())),disposal=2,optimize=optimize); size=buffer.tell()
            self.gif_estimate_label.config(text=f"Szacunkowo: {self.format_file_size(size)}  •  paleta {colors} kolorów")
        except Exception: self.gif_estimate_label.config(text="Szacowany rozmiar: niedostępny")

    @staticmethod
    def format_file_size(size):
        if size<1024: return f"{size} B"
        if size<1024*1024: return f"{size/1024:.1f} KB"
        return f"{size/(1024*1024):.2f} MB"

    def apply_gif_size(self):
        try:
            width=int(self.gif_width_var.get()); height=int(self.gif_height_var.get())
            if not (100<=width<=10000 and 100<=height<=10000): raise ValueError
        except (ValueError,tk.TclError):
            messagebox.showerror("Nieprawidłowy rozmiar","Wpisz szerokość i wysokość od 100 do 10000 px.",parent=self); return
        # The output canvas may change size, but existing image layers keep
        # their exact pixel positions and dimensions. Resizing the workspace
        # must never scale or stretch the user's placed screenshots.
        self.gif_output_width=width; self.gif_output_height=height; self.settings.update(width=width,height=height); save_settings(self.settings)
        if hasattr(self,"gif_workspace_size_label"): self.gif_workspace_size_label.config(text=f"{width} × {height} px")
        self.schedule_gif_refresh()

    def apply_gif_fps(self):
        try: fps=max(1,min(60,int(self.gif_fps_var.get())))
        except (ValueError,tk.TclError): fps=12
        duration=max(10,round(1000/fps))
        for frame in self.gif_frames: frame["duration"]=duration
        self._gif_default_duration_ms=duration
        self._gif_frame_duration_sync=True
        self.gif_frame_duration_var.set(f"{duration/1000:.3f}")
        self._gif_frame_duration_sync=False
        self.refresh_gif_rows(); self.schedule_gif_refresh()

    def current_gif_frame_duration_ms(self):
        try:
            seconds=float(self.gif_frame_duration_var.get().strip().replace(",","."))
            if not 0.01<=seconds<=60: raise ValueError
            return max(10,min(60000,round(seconds*1000)))
        except (ValueError,tk.TclError,AttributeError):
            return int(getattr(self,"_gif_default_duration_ms",500))

    def schedule_gif_frame_duration_apply(self):
        if getattr(self,"_gif_frame_duration_sync",False): return
        try:
            seconds=float(self.gif_frame_duration_var.get().strip().replace(",","."))
            if not 0.01<=seconds<=60: return
            duration=max(10,min(60000,round(seconds*1000)))
        except (ValueError,tk.TclError,AttributeError):
            return
        job=getattr(self,"_gif_frame_duration_job",None)
        if job:
            try: self.after_cancel(job)
            except tk.TclError: pass
        self._gif_frame_duration_job=self.after(250,lambda:self.apply_gif_frame_duration_to_all(duration))

    def apply_gif_frame_duration_to_all(self,duration):
        self._gif_frame_duration_job=None
        self._gif_default_duration_ms=duration
        for frame in self.gif_frames: frame["duration"]=duration
        if self.gif_frames:
            self.refresh_gif_rows(); self.schedule_gif_refresh()

    def move_gif_frame(self,index,direction):
        target=index+direction
        if not (0<=index<len(self.gif_frames) and 0<=target<len(self.gif_frames)): return
        self.gif_frames[index],self.gif_frames[target]=self.gif_frames[target],self.gif_frames[index]; self.refresh_gif_rows(); self.schedule_gif_refresh()

    def remove_gif_frame(self,index):
        if 0<=index<len(self.gif_frames): self.gif_frames.pop(index); self.refresh_gif_rows(); self.schedule_gif_refresh()

    def initial_gif_rect(self,image):
        width=int(getattr(self,"gif_output_width",1280)); height=int(getattr(self,"gif_output_height",720))
        # Fit the complete image inside the output canvas, preserving aspect
        # ratio. Exact-size screenshots therefore land edge-to-edge, while
        # larger or differently shaped images remain within the workspace.
        fit=min(width/max(1,image.width),height/max(1,image.height))
        image_width=max(1,round(image.width*fit)); image_height=max(1,round(image.height*fit))
        return [(width-image_width)//2,(height-image_height)//2,image_width,image_height]

    def ensure_gif_frame_rect(self,frame):
        rect=frame.get("rect")
        if not isinstance(rect,(list,tuple)) or len(rect)!=4:
            frame["rect"]=self.initial_gif_rect(frame["image"])
        return frame["rect"]

    def composite_gif_frame(self,frame):
        width=int(getattr(self,"gif_output_width",1280)); height=int(getattr(self,"gif_output_height",720)); output=Image.new("RGB",(width,height),"#05070b")
        x,y,w,h=(int(round(value)) for value in self.ensure_gif_frame_rect(frame)); w=max(1,w); h=max(1,h)
        layer=frame["image"].resize((w,h),Image.Resampling.LANCZOS)
        left=max(0,x); top=max(0,y); right=min(width,x+w); bottom=min(height,y+h)
        if right>left and bottom>top:
            output.paste(layer.crop((left-x,top-y,right-x,bottom-y)),(left,top))
        return output

    def normalized_gif_images(self):
        if not self.gif_frames: return []
        return [self.composite_gif_frame(frame) for frame in self.gif_frames]

    def gif_transition_frame(self,first,second,progress,kind):
        if kind=="Przenikanie": return Image.blend(first,second,max(0.0,min(1.0,progress)))
        if kind=="Przesunięcie":
            width,height=first.size; offset=round(width*progress); canvas=Image.new("RGB",(width,height)); canvas.paste(first,(-offset,0)); canvas.paste(second,(width-offset,0)); return canvas
        if kind=="Zoom":
            width,height=first.size; scale=1.0+0.18*progress; enlarged=second.resize((round(width*scale),round(height*scale)),Image.Resampling.BICUBIC); left=(enlarged.width-width)//2; top=(enlarged.height-height)//2; zoomed=enlarged.crop((left,top,left+width,top+height)); return Image.blend(first,zoomed,progress)
        if kind=="Przesunięcie pionowe":
            width,height=first.size; offset=round(height*progress); canvas=Image.new("RGB",(width,height)); canvas.paste(first,(0,-offset)); canvas.paste(second,(0,height-offset)); return canvas
        if kind=="Ściemnienie":
            black=Image.new("RGB",first.size,"black"); phase=max(0.0,min(1.0,progress))*2
            return Image.blend(first,black,phase) if phase<=1 else Image.blend(black,second,phase-1)
        if kind=="Rozmycie":
            amount=max(0.0,min(1.0,progress)); return Image.blend(first.filter(ImageFilter.GaussianBlur(2+8*amount)),second,amount)
        if kind=="Błysk":
            amount=max(0.0,1.0-abs(2*progress-1.0)*2); base=Image.blend(first,second,max(0.0,min(1.0,progress))); return Image.blend(base,Image.new("RGB",first.size,"white"),amount*.75)
        if kind in ("Zasłona w lewo","Zasłona w prawo"):
            width,height=first.size; reveal=round(width*progress); result=first.copy()
            if kind=="Zasłona w lewo": result.paste(second.crop((width-reveal,0,width,height)),(width-reveal,0))
            else: result.paste(second.crop((0,0,reveal,height)),(0,0))
            return result
        return first.copy()

    def build_gif_animation(self,preview=False):
        images=self.normalized_gif_images()
        if not images: return [],[]
        base_frames=list(zip(images,[max(10,int(frame["duration"])) for frame in self.gif_frames]))
        kind=self.gif_transition_var.get(); transition_ms=max(0,int(self.gif_transition_ms_var.get())); fps=max(1,int(self.gif_fps_var.get())); transition_count=max(1,round(transition_ms/(1000/fps))) if transition_ms and kind!="Brak" else 0
        transition_units=max(transition_count,round(transition_ms/10)) if transition_count else 0
        transition_base,transition_remainder=divmod(transition_units,transition_count) if transition_count else (0,0)
        output=[]; durations=[]
        for index,(image,duration) in enumerate(base_frames):
            output.append(image); durations.append(duration)
            if transition_count and (index<len(base_frames)-1 or (self.gif_loop_var.get() and len(base_frames)>1)):
                next_image=base_frames[(index+1)%len(base_frames)][0]
                for step in range(1,transition_count+1):
                    output.append(self.gif_transition_frame(image,next_image,step/transition_count,kind)); durations.append((transition_base+(1 if step<=transition_remainder else 0))*10)
        # GIF delays are stored in 10 ms units. Distribute rounding error
        # across frames so rates such as 40 FPS average correctly (20/30 ms).
        encoded_durations=[]; elapsed_exact=0; elapsed_encoded=0
        for duration in durations:
            elapsed_exact+=max(10,int(duration))
            target_encoded=max(elapsed_encoded+10,round(elapsed_exact/10)*10)
            encoded_durations.append(target_encoded-elapsed_encoded)
            elapsed_encoded=target_encoded
        return output,encoded_durations

    def play_gif_preview(self):
        self.stop_gif_preview()
        if not self.gif_frames: return
        animation,durations=self.build_gif_animation()
        if not animation: return
        self.gif_preview_animation=animation; self.gif_preview_durations=durations
        self.gif_preview_playing=True
        self.update_gif_play_button()
        self.gif_playback_total_ms=max(1,sum(durations)); self.gif_playback_started_at=time.monotonic(); self.gif_playback_elapsed_ms=0
        starts=[]; elapsed=0
        for duration in durations:
            starts.append(elapsed); elapsed+=duration
        self.gif_preview_frame_starts=starts; self.gif_preview_index=-1
        def show_next():
            if not animation or not self.winfo_exists(): return
            elapsed_ms=max(0,int((time.monotonic()-self.gif_playback_started_at)*1000))
            position=elapsed_ms%self.gif_playback_total_ms
            frame_index=max(0,bisect_right(starts,position)-1)
            if frame_index!=self.gif_preview_index:
                self.gif_preview_index=frame_index
                self.gif_preview_image=animation[frame_index].copy()
                self.render_gif_preview_frame()
            self.gif_playback_elapsed_ms=position; self.update_gif_playhead()
            next_boundary=starts[frame_index]+durations[frame_index]
            elapsed_after_render=max(0.0,(time.monotonic()-self.gif_playback_started_at)*1000)
            cycle_offset=int(elapsed_after_render//self.gif_playback_total_ms)*self.gif_playback_total_ms
            next_deadline=cycle_offset+next_boundary
            remaining=max(1,int(next_deadline-elapsed_after_render))
            # Keep timing tied to the monotonic clock; render cost must not
            # accumulate as extra delay on every frame.
            self._gif_preview_job=self.after(max(1,int(remaining)),show_next)
            if self._gif_playhead_job is None: self._gif_playhead_job=self.after(40,self.animate_gif_playhead)
        show_next()

    def render_gif_preview_frame(self):
        canvas=getattr(self,"gif_preview_canvas",None)
        image=getattr(self,"gif_preview_image",None)
        if canvas is None or not canvas.winfo_exists(): return
        canvas.delete("frame", "placeholder", "gif-workspace-controls", "gif-workspace-outline")
        if image is None:
            canvas.create_text(max(1,canvas.winfo_width()/2),max(1,canvas.winfo_height()/2),text="Dodaj screenshoty, aby rozpocząć.",fill="#77849a",font=("Segoe UI",11),tags="placeholder")
            return
        # The canvas is only the viewer surround. The image itself is always
        # rendered from the exact output dimensions used during export.
        workspace_width=int(getattr(self,"gif_output_width",image.width)); workspace_height=int(getattr(self,"gif_output_height",image.height))
        width=max(1,canvas.winfo_width()-8); height=max(1,canvas.winfo_height()-8)
        scale=min(width/workspace_width,height/workspace_height)*max(50,int(self.gif_zoom_var.get()))/100
        size=(max(1,round(image.width*scale)),max(1,round(image.height*scale)))
        display=image.resize(size,Image.Resampling.LANCZOS) if size != image.size else image
        colors,_optimize=self.compression_settings()
        display=self.quantize_gif_image(display,colors).convert("RGB")
        self.gif_preview_photo=ImageTk.PhotoImage(display)
        cx=canvas.winfo_width()/2; cy=canvas.winfo_height()/2
        canvas.create_image(cx,cy,image=self.gif_preview_photo,tags="frame")
        self.gif_workspace_view_origin=(cx-workspace_width*scale/2,cy-workspace_height*scale/2); self.gif_workspace_view_scale=scale
        # The white boundary belongs to the editor preview only; it marks the
        # output canvas at all times without becoming part of exported frames.
        left,top=self.gif_workspace_view_origin
        right=left+workspace_width*scale; bottom=top+workspace_height*scale
        canvas.create_rectangle(left,top,right,bottom,outline="#ffffff",width=2,tags="gif-workspace-outline")
        if not getattr(self,"gif_playback_started_at",0) and self.gif_frames and 0<=self.gif_selected_frame_index<len(self.gif_frames):
            x,y,w,h=self.ensure_gif_frame_rect(self.gif_frames[self.gif_selected_frame_index]); ox,oy=self.gif_workspace_view_origin
            left=ox+x*scale; top=oy+y*scale; right=left+w*scale; bottom=top+h*scale
            canvas.create_rectangle(left,top,right,bottom,outline="#b59cff",dash=(5,3),width=1,tags="gif-workspace-controls")
            # Keep resize handles inside the workspace boundary. Handles
            # centered directly on the edge used to protrude beyond it and
            # made correctly sized images look oversized.
            inset=min(4.0,max(0.0,(right-left)/4),(bottom-top)/4)
            for handle_x,handle_y in ((left+inset,top+inset),(right-inset,top+inset),(left+inset,bottom-inset),(right-inset,bottom-inset)):
                canvas.create_rectangle(handle_x-4,handle_y-4,handle_x+4,handle_y+4,fill="#b59cff",outline="#111722",width=1,tags="gif-workspace-controls")

    def gif_workspace_press(self,event):
        if not self.gif_frames or not hasattr(self,"gif_workspace_view_origin"): return
        if getattr(self,"_gif_preview_job",None) is not None: self.stop_gif_preview()
        index=max(0,min(len(self.gif_frames)-1,int(getattr(self,"gif_selected_frame_index",0)))); self.gif_selected_frame_index=index
        frame=self.gif_frames[index]; x,y,w,h=self.ensure_gif_frame_rect(frame); ox,oy=self.gif_workspace_view_origin; scale=max(0.01,self.gif_workspace_view_scale); px=(event.x-ox)/scale; py=(event.y-oy)/scale
        edge=12/scale; near_l=abs(px-x)<=edge; near_r=abs(px-(x+w))<=edge; near_t=abs(py-y)<=edge; near_b=abs(py-(y+h))<=edge
        if x-edge<=px<=x+w+edge and y-edge<=py<=y+h+edge:
            mode="resize" if near_l or near_r or near_t or near_b else "move"
            self.gif_workspace_drag=(mode,index,px-x,py-y,near_l,near_r,near_t,near_b,(x,y,w,h)); self.gif_preview_canvas.configure(cursor="sizing" if mode=="resize" else "fleur"); return

    def gif_workspace_motion(self,event):
        drag=getattr(self,"gif_workspace_drag",None)
        if not drag: return
        mode,index,dx,dy,nl,nr,nt,nb,start=drag; ox,oy=self.gif_workspace_view_origin; scale=max(0.01,self.gif_workspace_view_scale); px=(event.x-ox)/scale; py=(event.y-oy)/scale; frame=self.gif_frames[index]; workspace_width=self.gif_output_width; workspace_height=self.gif_output_height
        x,y,w,h=start
        if mode=="move":
            x=max(0,min(workspace_width-w,px-dx)); y=max(0,min(workspace_height-h,py-dy))
        else:
            if nl:
                x=max(0,min(px,start[0]+start[2]-40)); w=start[0]+start[2]-x
            if nr: w=max(40,min(workspace_width-start[0],px-start[0]))
            if nt:
                y=max(0,min(py,start[1]+start[3]-40)); h=start[1]+start[3]-y
            if nb: h=max(40,min(workspace_height-start[1],py-start[1]))
        frame["rect"]=[x,y,max(40,w),max(40,h)]; self.gif_preview_image=self.composite_gif_frame(frame); self.render_gif_preview_frame(); self.schedule_gif_estimate()

    def gif_workspace_release(self,event):
        if getattr(self,"gif_workspace_drag",None):
            self.gif_workspace_drag=None; self.gif_preview_canvas.configure(cursor=""); self.schedule_gif_estimate()

    def stop_gif_preview(self):
        self.gif_preview_playing=False
        self.update_gif_play_button()
        job=getattr(self,"_gif_preview_job",None)
        if job:
            try: self.after_cancel(job)
            except tk.TclError: pass
            self._gif_preview_job=None
        playhead_job=getattr(self,"_gif_playhead_job",None)
        if playhead_job:
            try: self.after_cancel(playhead_job)
            except tk.TclError: pass
            self._gif_playhead_job=None
        self.gif_playback_started_at=0.0
        if hasattr(self,"gif_timeline_canvas"): self.update_gif_playhead()
        if hasattr(self,"gif_preview_image") and self.gif_preview_image is not None:
            self.render_gif_preview_frame()

    def toggle_gif_preview(self):
        if self.gif_preview_playing: self.stop_gif_preview()
        else: self.play_gif_preview()

    def update_gif_play_button(self):
        button=getattr(self,"gif_play_button",None)
        if button is None: return
        if self.gif_preview_playing:
            button.config(text="■  ZATRZYMAJ",bg="#bd3848",activebackground="#d14959")
        else:
            button.config(text="▶  ODTWÓRZ",bg="#168553",activebackground="#1da365")

    def export_gif(self):
        if not self.gif_frames:
            messagebox.showinfo("Eksport GIF","Dodaj przynajmniej jedną klatkę.",parent=self); return
        path=filedialog.asksaveasfilename(initialdir=self.settings.get("output_dir",str(Path.home()/"Desktop")),defaultextension=".gif",filetypes=[("GIF","*.gif")],initialfile="animacja.gif")
        if not path: return
        try:
            images,durations=self.build_gif_animation(); colors,optimize=self.compression_settings()
            paletted=[self.quantize_gif_image(image,colors) for image in images]; loop=0 if self.gif_loop_var.get() else max(1,int(self.gif_repeat_var.get()))
            paletted[0].save(path,save_all=True,append_images=paletted[1:],duration=durations,loop=loop,disposal=2,optimize=optimize)
            self.settings["output_dir"]=str(Path(path).parent); save_settings(self.settings)
            messagebox.showinfo("Eksport GIF","GIF został zapisany.",parent=self)
        except Exception as error:
            messagebox.showerror("Eksport GIF",str(error),parent=self)

    def save_gif_project(self):
        if not self.gif_frames:
            messagebox.showinfo("Zapis projektu","Dodaj klatki przed zapisaniem projektu.",parent=self); return
        path=filedialog.asksaveasfilename(defaultextension=".psgif",filetypes=[("Projekt GIF","*.psgif")],initialfile="projekt.gif.psgif")
        if not path: return
        data={"frames":[{"path":frame["path"],"duration":frame["duration"],"rect":list(self.ensure_gif_frame_rect(frame))} for frame in self.gif_frames],"width":self.gif_output_width,"height":self.gif_output_height,"transition":self.gif_transition_var.get(),"transition_ms":int(self.gif_transition_ms_var.get()),"fps":int(self.gif_fps_var.get()),"quality":self.gif_quality_var.get(),"compression":self.gif_compression_var.get(),"loop":bool(self.gif_loop_var.get()),"repeats":int(self.gif_repeat_var.get())}
        try: Path(path).write_text(json.dumps(data,ensure_ascii=False,indent=2),encoding="utf-8"); messagebox.showinfo("Zapis projektu","Projekt został zapisany.",parent=self)
        except Exception as error: messagebox.showerror("Zapis projektu",str(error),parent=self)

    def load_gif_project(self):
        path=filedialog.askopenfilename(filetypes=[("Projekt GIF","*.psgif"),("Wszystkie pliki","*.*")])
        if not path: return
        try: data=json.loads(Path(path).read_text(encoding="utf-8")); loaded=[]
        except Exception as error: messagebox.showerror("Wczytywanie projektu",str(error),parent=self); return
        for item in data.get("frames",[]):
            try:
                with Image.open(item["path"]) as source: image=source.convert("RGB")
                rect=item.get("rect"); loaded.append({"path":item["path"],"image":image,"duration":max(10,int(item.get("duration",500))),"rect":list(rect) if isinstance(rect,(list,tuple)) and len(rect)==4 else None})
            except Exception: continue
        self.gif_frames=loaded; self.gif_output_width=int(data.get("width",self.gif_output_width)); self.gif_output_height=int(data.get("height",self.gif_output_height));
        if self.gif_frames:
            self._gif_default_duration_ms=int(self.gif_frames[0]["duration"])
            self._gif_frame_duration_sync=True
            self.gif_frame_duration_var.set(f"{self._gif_default_duration_ms/1000:.3f}")
            self._gif_frame_duration_sync=False
        for frame in self.gif_frames:
            if frame.get("rect") is None: frame["rect"]=self.initial_gif_rect(frame["image"])
        self.gif_width_var.set(str(self.gif_output_width)); self.gif_height_var.set(str(self.gif_output_height));
        if hasattr(self,"gif_workspace_size_label"): self.gif_workspace_size_label.config(text=f"{self.gif_output_width} × {self.gif_output_height} px")
        self.gif_transition_var.set(data.get("transition","Brak")); self.gif_transition_ms_var.set(int(data.get("transition_ms",250))); self.gif_fps_var.set(int(data.get("fps",12))); self.gif_pingpong_var.set(False); self.gif_quality_var.set(data.get("quality","Wysoka — 256 kolorów")); self.gif_compression_var.set(data.get("compression","Standard")); self.gif_loop_var.set(bool(data.get("loop",True))); self.gif_repeat_var.set(int(data.get("repeats",1))); self.update_gif_repeat_state(); self.refresh_gif_rows(); self.schedule_gif_refresh()

    def new_screenshot(self):
        if not self.settings.get("width") or not self.settings.get("height"):
            self.open_settings(first=True); return
        p = filedialog.askopenfilename(initialdir=self.settings["input_dir"], filetypes=[("Obrazy", "*.png *.jpg *.jpeg *.webp"), ("Wszystkie pliki", "*.*")])
        if not p: return
        try:
            self.original = Image.open(p).convert("RGB")
            self.canvas_zoom=1.0; self._noise_cache={}; self._render_layer_cache.clear(); self._blur_base_cache_key=None; self._blur_base_cache=None; self._chat_layout_cache.clear(); self._last_rendered_pil_layer=None; self._last_rendered_layer_key=None
            self.elements=[]; self.added_element_history=[]; self.selected_element=None
            self.image_path = p
            self.chat_lines = []
            # With the 2 px text stroke, a 9 px origin leaves visible glyphs
            # about 7 px from the workspace's top and left borders.
            self.chat_pos = [9, 9]
            self.settings["input_dir"] = str(Path(p).parent)
            save_settings(self.settings)
            saved_width=int(self.settings.get("width",0) or 0)
            saved_height=int(self.settings.get("height",0) or 0)
            if saved_width >= 100 and saved_height >= 100:
                self.resize_window_to_workspace(saved_width, saved_height)
            self.show_editor()
        except Exception as e: messagebox.showerror("Nie można otworzyć obrazu", str(e))

    def resize_window_to_workspace(self, width, height):
        """Size the application so its editor canvas matches the saved output."""
        self.minsize(300, 200)
        # Editor chrome: 270 px side panel + 32 px canvas padding + 2 px
        # canvas-shell border; vertically 79 px toolbar + 32 px padding +
        # the same 2 px shell border.
        self.geometry(f"{int(width)+304}x{int(height)+113}")

    def show_editor(self):
        self._opening_editor=True
        self._editor_geometry_attempts=0
        self.clear(); top = tk.Frame(self, bg="#111722", height=78); top.pack(fill="x"); top.pack_propagate(False)
        self.bind_all("<Control-c>",self.copy_selected_element)
        self.bind_all("<Control-C>",self.copy_selected_element)
        self.bind_all("<Control-v>",self.paste_element)
        self.bind_all("<Control-V>",self.paste_element)
        self.bind_all("<Control-z>",self.undo_last_added)
        self.bind_all("<Control-Z>",self.undo_last_added)
        self.bind_all("<Delete>",self.delete_selected_element)
        back=tk.Button(top,text="←  MENU",command=self.confirm_leave_editor,bg="#111722",fg="#aab4c7",activebackground="#202938",activeforeground="#ffffff",relief="flat",font=("Segoe UI",9,"bold"),cursor="hand2",padx=14,pady=10)
        back.pack(side="left",padx=(18,12),pady=14)
        back.bind("<Enter>",lambda _e:back.configure(bg="#202938")); back.bind("<Leave>",lambda _e:back.configure(bg="#111722"))
        tk.Frame(top,bg="#2a3343",width=1,height=34).pack(side="left",padx=(0,16))
        file_info=tk.Frame(top,bg="#111722"); file_info.pack(side="left",fill="y",pady=14)
        tk.Label(file_info,text="OBRAZ ROBOCZY",bg="#111722",fg="#78859b",font=("Segoe UI",7,"bold")).pack(anchor="w")
        self.filename_label=tk.Label(file_info,text=Path(self.image_path).name,bg="#111722",fg="#f6f3fb",font=("Segoe UI",10,"bold"))
        self.filename_label.pack(anchor="w",pady=(3,0))
        actions = tk.Frame(top, bg="#111722"); actions.pack(side="right", padx=18, pady=12)
        self.chat_toolbar_button=tk.Button(actions, text="＋  CHATLOG", command=self.open_chatlog, bg="#202938", fg="#f6f3fb", activebackground="#303b50", activeforeground="#ffffff", relief="flat",bd=0,highlightthickness=1,highlightbackground="#303b50",font=("Segoe UI",9,"bold"), cursor="hand2", padx=20, pady=10)
        self.chat_toolbar_button.pack(side="left", padx=5)
        self.export_toolbar_button=tk.Button(actions, text="↗  EKSPORTUJ SCREENSHOT", command=self.export_image, bg="#7659d6", fg="#ffffff", activebackground="#8a6bec", activeforeground="#ffffff", relief="flat",bd=0,highlightthickness=1,highlightbackground="#927bed",font=("Segoe UI",9,"bold"), cursor="hand2", padx=18, pady=10)
        self.export_toolbar_button.pack(side="left", padx=5)
        self.chat_toolbar_button.bind("<Enter>",lambda _e:self.chat_toolbar_button.configure(bg="#2d394c")); self.chat_toolbar_button.bind("<Leave>",lambda _e:self.chat_toolbar_button.configure(bg="#202938"))
        self.export_toolbar_button.bind("<Enter>",lambda _e:self.export_toolbar_button.configure(bg="#8a6bec")); self.export_toolbar_button.bind("<Leave>",lambda _e:self.export_toolbar_button.configure(bg="#7659d6"))
        top.bind("<Configure>",self.adapt_toolbar)
        tk.Frame(self,bg="#252e3d",height=1).pack(fill="x")
        body = tk.Frame(self, bg="#0d1119"); body.pack(fill="both", expand=True)
        canvas_shell=tk.Frame(body,bg="#202938",padx=1,pady=1); canvas_shell.pack(side="left",fill="both",expand=True,padx=16,pady=16)
        self.canvas = tk.Canvas(canvas_shell, bg="#090c12", highlightthickness=0); self.canvas.pack(fill="both",expand=True)
        self.canvas.bind("<Configure>", self.on_canvas_resize)
        side_shell=tk.Frame(body,bg="#111722",width=270); side_shell.pack(side="right",fill="y"); side_shell.pack_propagate(False)
        side_canvas=tk.Canvas(side_shell,bg="#111722",highlightthickness=0,width=252)
        side_scroll=ttk.Scrollbar(side_shell,orient="vertical",command=side_canvas.yview,style="Dark.Vertical.TScrollbar")
        side_canvas.configure(yscrollcommand=side_scroll.set); side_canvas.pack(side="left",fill="both",expand=True)
        side = tk.Frame(side_canvas, bg="#111722", width=252, padx=16, pady=18)
        side_window=side_canvas.create_window((0,0),window=side,anchor="nw")
        def update_side_scroll(_event=None):
            side_canvas.configure(scrollregion=side_canvas.bbox("all"))
            bounds=side_canvas.bbox("all")
            overflow=bool(bounds and bounds[3]-bounds[1] > side_canvas.winfo_height()+2)
            if overflow and not side_scroll.winfo_manager(): side_scroll.pack(side="right",fill="y")
            elif not overflow and side_scroll.winfo_manager():
                side_scroll.pack_forget(); side_canvas.yview_moveto(0)
        side.bind("<Configure>",update_side_scroll)
        side_canvas.bind("<Configure>",lambda e: (side_canvas.itemconfigure(side_window,width=e.width),update_side_scroll()))
        def wheel_side(event):
            left=side_shell.winfo_rootx(); top=side_shell.winfo_rooty()
            if left <= self.winfo_pointerx() <= left+side_shell.winfo_width() and top <= self.winfo_pointery() <= top+side_shell.winfo_height():
                side_canvas.yview_scroll(int(-event.delta/120),"units")
                return "break"
        side_canvas.bind_all("<MouseWheel>",wheel_side)
        size_card=tk.Frame(side,bg="#1a2230",highlightthickness=1,highlightbackground="#2a3445",padx=12,pady=11); size_card.pack(fill="x",pady=(0,15))
        tk.Label(size_card,text="ROZMIAR WYJŚCIOWY",bg="#1a2230",fg="#929db2",font=("Segoe UI",8,"bold")).pack(anchor="w")
        self.size_label = tk.Label(size_card,text="",bg="#1a2230",fg="#f6f3fb",font=("Segoe UI",13,"bold"),wraplength=205,justify="left"); self.size_label.pack(anchor="w",pady=(6,0))
        tk.Label(side,text="Dostosuj pole robocze (px)",bg="#111722",fg="#aab4c7",font=("Segoe UI",9,"bold")).pack(anchor="w",pady=(0,7))
        size_inputs=tk.Frame(side,bg="#111722"); size_inputs.pack(fill="x",pady=(0,6))
        self.target_width_var=tk.StringVar(value=str(self.settings.get("width",1280) or 1280))
        self.target_height_var=tk.StringVar(value=str(self.settings.get("height",720) or 720))
        self.target_width_entry=tk.Entry(size_inputs,textvariable=self.target_width_var,width=8,bg="#0b1019",fg="#f6f3fb",insertbackground="#ffffff",relief="flat",highlightthickness=1,highlightbackground="#283347",justify="center",font=("Segoe UI",9,"bold"))
        self.target_width_entry.pack(side="left",fill="x",expand=True,ipady=6)
        tk.Label(size_inputs,text="×",bg="#111722",fg="#7f8ba0").pack(side="left",padx=5)
        self.target_height_entry=tk.Entry(size_inputs,textvariable=self.target_height_var,width=8,bg="#0b1019",fg="#f6f3fb",insertbackground="#ffffff",relief="flat",highlightthickness=1,highlightbackground="#283347",justify="center",font=("Segoe UI",9,"bold"))
        self.target_height_entry.pack(side="left",fill="x",expand=True,ipady=6)
        self.action_button(side,"Zastosuj",self.apply_workspace_size,primary=True).pack_configure(pady=(0,14))
        for entry in (self.target_width_entry,self.target_height_entry): entry.bind("<Return>",lambda _e:self.apply_workspace_size())
        zoom_card=tk.Frame(side,bg="#1a2230",highlightthickness=1,highlightbackground="#2a3445",padx=10,pady=6); zoom_card.pack(fill="x",pady=(0,12))
        zoom_row=tk.Frame(zoom_card,bg="#1a2230"); zoom_row.pack(fill="x")
        tk.Label(zoom_row,text="ZOOM",bg="#1a2230",fg="#929db2",font=("Segoe UI",8,"bold")).pack(side="left")
        self.canvas_zoom_value_label=tk.Label(zoom_row,text=f"{round(self.canvas_zoom*100)}%",bg="#1a2230",fg="#d8ceff",font=("Segoe UI",9,"bold")); self.canvas_zoom_value_label.pack(side="right")
        self.canvas_zoom_var=tk.IntVar(value=round(self.canvas_zoom*100))
        zoom_scale=tk.Scale(zoom_card,from_=50,to=200,orient="horizontal",showvalue=False,resolution=5,variable=self.canvas_zoom_var,bg="#1a2230",fg="#f5f6fb",troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=18,width=11,command=self.change_canvas_zoom)
        zoom_scale.pack(fill="x",pady=(1,0))
        zoom_scale.bind("<ButtonRelease-1>",self.finish_canvas_zoom)
        self.chat_unlocked = tk.BooleanVar(value=False)
        tk.Checkbutton(side,text="Odblokuj przesuwanie chatlogu",variable=self.chat_unlocked,bg="#111722",fg="#aab4c7",selectcolor="#202938",activebackground="#111722",activeforeground="#f6f3fb",wraplength=205,justify="left",font=("Segoe UI",8)).pack(anchor="w",pady=(0,3))
        tk.Checkbutton(side,text="Elementy mogą nachodzić na chat",variable=self.elements_over_chat,command=self.toggle_elements_chat_overlap,bg="#111722",fg="#aab4c7",selectcolor="#202938",activebackground="#111722",activeforeground="#f6f3fb",wraplength=205,justify="left",font=("Segoe UI",8)).pack(anchor="w",pady=(0,12))
        tk.Label(side,text="NARZĘDZIA",bg="#111722",fg="#78859b",font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(0,3))
        tk.Button(side,text="Ustawienia screena",command=self.open_image_settings,bg="#1a2230",fg="#f6f3fb",activebackground="#2d394c",activeforeground="#ffffff",relief="flat",bd=0,highlightthickness=1,highlightbackground="#303b4d",font=("Segoe UI",9,"bold"),cursor="hand2",pady=11).pack(fill="x",pady=(8,5))
        tk.Button(side,text="Ustawienia czatu",command=self.open_chat_settings,bg="#1a2230",fg="#f6f3fb",activebackground="#2d394c",activeforeground="#ffffff",relief="flat",bd=0,highlightthickness=1,highlightbackground="#303b4d",font=("Segoe UI",9,"bold"),cursor="hand2",pady=11).pack(fill="x",pady=(12,5))
        tk.Button(side,text="Dodaj element",command=self.show_add_element_menu,bg="#1a2230",fg="#f6f3fb",activebackground="#2d394c",activeforeground="#ffffff",relief="flat",bd=0,highlightthickness=1,highlightbackground="#303b4d",font=("Segoe UI",9,"bold"),cursor="hand2",pady=11).pack(fill="x",pady=(5,5))
        self.blur_strength_card=tk.Frame(side,bg="#1a2230",highlightthickness=1,highlightbackground="#2a3445",padx=9,pady=5); self.blur_strength_card.pack(fill="x",pady=(0,8))
        blur_row=tk.Frame(self.blur_strength_card,bg="#1a2230"); blur_row.pack(fill="x")
        tk.Label(blur_row,text="MOC BLURU",bg="#1a2230",fg="#929db2",font=("Segoe UI",8,"bold")).pack(side="left")
        self.blur_strength_value_label=tk.Label(blur_row,text=f"{self.blur_strength} px",bg="#1a2230",fg="#d8ceff",font=("Segoe UI",8,"bold")); self.blur_strength_value_label.pack(side="right")
        tk.Scale(self.blur_strength_card,from_=0,to=10,orient="horizontal",showvalue=False,resolution=1,variable=self.blur_strength_var,bg="#1a2230",fg="#f5f6fb",troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=18,width=10,command=self.change_blur_strength).pack(fill="x",pady=(1,0))
        self.blur_strength_card.pack_forget()
        self.remove_element_button=tk.Button(side,text="Usuń zaznaczony element",command=self.remove_selected_element,bg="#202938",fg="#8792a6",activebackground="#303b50",activeforeground="#ffffff",relief="flat",bd=0,highlightthickness=1,highlightbackground="#303b4d",font=("Segoe UI",8,"bold"),cursor="hand2",pady=8,state="disabled")
        self.remove_element_button.pack(fill="x",pady=(0,5))
        self.element_color_button=tk.Button(side,text="Kolor kształtu",command=self.choose_element_color,bg="#202938",fg="#8792a6",activebackground="#303b50",activeforeground="#ffffff",relief="flat",bd=0,highlightthickness=1,highlightbackground="#303b4d",font=("Segoe UI",8,"bold"),cursor="hand2",pady=8,state="disabled")
        self.element_color_button.pack(fill="x",pady=(0,5))
        self.element_below_chat_check=tk.Checkbutton(side,text="Pod chatlogiem",variable=self.element_below_chat_var,command=self.toggle_selected_element_below_chat,bg="#111722",fg="#aab4c7",selectcolor="#202938",activebackground="#111722",activeforeground="#f6f6fb",font=("Segoe UI",8),state="disabled",anchor="w")
        self.element_below_chat_check.pack(fill="x",pady=(0,8))
        self.workspace = [self.settings["width"], self.settings["height"]]
        # Keep the loaded photo at its native pixel dimensions. Center it in
        # the workspace; panning and resizing remain available as manual edits.
        self._initial_photo_fit=True
        self.image_rect=self.native_photo_rect(self.workspace)
        self.canvas.bind("<Motion>", self.update_canvas_cursor)
        self.canvas.bind("<Button-1>", self.begin_crop); self.canvas.bind("<B1-Motion>", self.move_crop); self.canvas.bind("<ButtonRelease-1>", self.end_crop)
        self.canvas.bind("<Button-3>", self.show_element_context_menu)
        self.canvas.bind("<Escape>", self.stop_brush)
        if not getattr(self,"_brush_ui_binding",False):
            self.bind_all("<Button-1>",self.stop_brush_on_ui_click,add="+")
            self._brush_ui_binding=True
        self.after(120,self.finish_editor_open)

    def show_add_element_menu(self):
        popup=getattr(self,"add_element_popup",None)
        if popup and popup.winfo_exists(): popup.destroy()
        popup=tk.Toplevel(self); self.add_element_popup=popup
        popup.title("Dodaj element"); popup.configure(bg="#0d1119"); popup.resizable(False,False); popup.transient(self)
        popup_x=self.winfo_pointerx(); popup_y=max(20,min(self.winfo_screenheight()-575,self.winfo_pointery()-565))
        popup.geometry(f"320x555+{popup_x}+{popup_y}")
        popup.protocol("WM_DELETE_WINDOW",popup.destroy)
        head=tk.Frame(popup,bg="#151b27",padx=18,pady=14); head.pack(fill="x")
        tk.Label(head,text="DODAJ ELEMENT",bg="#151b27",fg="#f5f6fb",font=("Segoe UI",11,"bold")).pack(anchor="w")
        tk.Label(head,text="Wybierz obiekt do umieszczenia na screenie",bg="#151b27",fg="#929db2",font=("Segoe UI",8)).pack(anchor="w",pady=(3,0))
        body=tk.Frame(popup,bg="#0d1119",padx=14,pady=12); body.pack(fill="both",expand=True)
        choices=(("▧","Obszar blur","Rozmyj fragment obrazu i chatu.","blur"),("▬","Pasek","Zakryj wybrany obszar kolorem.","bar"),("×","X","Kolorowy znacznik.","x"),("○","Kółko","Kolorowa elipsa.","circle"),("T","Tekst","Dodaj napis własną czcionką.","text"),("✎","Pędzel","Rysuj odręcznie po screenie.","brush"))
        for glyph,title,subtitle,kind in choices:
            card=tk.Frame(body,bg="#171f2c",highlightthickness=1,highlightbackground="#283347",padx=10,pady=7); card.pack(fill="x",pady=3)
            btn=tk.Button(card,text=glyph,bg="#25203b",fg="#b8a5ff",activebackground="#7659d6",activeforeground="#ffffff",relief="flat",bd=0,font=("Segoe UI",15,"bold"),width=3,cursor="hand2",command=lambda k=kind:self._choose_element_from_popup(k)); btn.pack(side="left",padx=(0,10))
            info=tk.Frame(card,bg="#171f2c"); info.pack(side="left",fill="x",expand=True)
            tk.Label(info,text=title,bg="#171f2c",fg="#f5f6fb",font=("Segoe UI",9,"bold")).pack(anchor="w")
            tk.Label(info,text=subtitle,bg="#171f2c",fg="#929db2",font=("Segoe UI",8)).pack(anchor="w")
            card.bind("<Button-1>",lambda _e,k=kind:self._choose_element_from_popup(k))
            for child in info.winfo_children(): child.bind("<Button-1>",lambda _e,k=kind:self._choose_element_from_popup(k))
    def _choose_element_from_popup(self,kind):
        if kind=="brush": self.open_brush_dialog()
        else: self.add_editor_element(kind)
        popup=getattr(self,"add_element_popup",None)
        if popup and popup.winfo_exists(): popup.destroy()

    def open_brush_dialog(self):
        win=tk.Toplevel(self); win.title("Pędzel · PowerScreen"); win.geometry("470x455"); win.resizable(False,False); win.configure(bg="#0d1119"); win.transient(self); win.grab_set()
        tk.Frame(win,bg="#7659d6",height=4).pack(fill="x")
        header=tk.Frame(win,bg="#151b27",padx=20,pady=15); header.pack(fill="x")
        tk.Label(header,text="USTAWIENIA PĘDZLA",bg="#151b27",fg="#f5f6fb",font=("Segoe UI",13,"bold")).pack(anchor="w")
        tk.Label(header,text="Wybierz parametry, a następnie rysuj na podglądzie.",bg="#151b27",fg="#929db2",font=("Segoe UI",9)).pack(anchor="w",pady=(4,0))
        body=tk.Frame(win,bg="#0d1119",padx=20,pady=16); body.pack(fill="both",expand=True)
        thickness=tk.IntVar(value=12); hardness=tk.IntVar(value=80); color=tk.StringVar(value=DEFAULT_ELEMENT_COLOR)
        def setting_row(title,variable,from_,to,unit):
            row=tk.Frame(body,bg="#0d1119"); row.pack(fill="x",pady=(0,12))
            top=tk.Frame(row,bg="#0d1119"); top.pack(fill="x")
            tk.Label(top,text=title,bg="#0d1119",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(side="left")
            value=tk.Label(top,text=f"{variable.get()} {unit}",bg="#252e3d",fg="#d8ceff",font=("Segoe UI",9,"bold"),padx=8,pady=2); value.pack(side="right")
            tk.Scale(row,from_=from_,to=to,orient="horizontal",showvalue=False,variable=variable,bg="#0d1119",fg="#f5f6fb",troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=20,width=12,command=lambda v:value.config(text=f"{int(float(v))} {unit}")).pack(fill="x",pady=(3,0))
        setting_row("GRUBOŚĆ",thickness,1,100,"px")
        setting_row("TWARDOŚĆ KRAWĘDZI",hardness,0,100,"%")
        color_row=tk.Frame(body,bg="#0d1119"); color_row.pack(fill="x",pady=(2,0))
        tk.Label(color_row,text="KOLOR",bg="#0d1119",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(side="left")
        swatch=tk.Label(color_row,textvariable=color,bg=color.get(),fg="#ffffff",font=("Segoe UI",8,"bold"),width=12,pady=7); swatch.pack(side="left",padx=(16,8))
        def choose_brush_color():
            _rgb,value=colorchooser.askcolor(color=color.get(),parent=win,title="Kolor pędzla")
            if value: color.set(value.upper()); swatch.config(text=value.upper(),bg=value)
        tk.Button(color_row,text="Zmień kolor",command=choose_brush_color,bg="#202938",fg="#f5f6fb",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=10,pady=7).pack(side="left")
        tk.Label(body,text="Twardość 100% daje ostrą krawędź, niższa wartość tworzy miękkie rozmycie.",bg="#0d1119",fg="#77849a",font=("Segoe UI",8),wraplength=410,justify="left").pack(anchor="w",pady=(18,0))
        footer=tk.Frame(win,bg="#151b27",padx=20,pady=13); footer.pack(fill="x")
        tk.Button(footer,text="Anuluj",command=win.destroy,bg="#202938",fg="#d7dbea",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=15,pady=9).pack(side="right",padx=(8,0))
        tk.Button(footer,text="Dodaj pędzel",command=lambda:(self.add_brush_element(thickness.get(),color.get(),hardness.get()),win.destroy()),bg="#7659d6",fg="#ffffff",activebackground="#8a6bec",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=15,pady=9).pack(side="right")

    def change_blur_strength(self,value):
        self.blur_strength=max(0,min(10,int(float(value))))
        if hasattr(self,"blur_strength_var") and int(self.blur_strength_var.get())!=self.blur_strength: self.blur_strength_var.set(self.blur_strength)
        label=getattr(self,"blur_strength_value_label",None)
        if label:
            try: label.config(text=f"{self.blur_strength} px")
            except tk.TclError: pass
        if self.selected_element is not None and 0<=self.selected_element<len(self.elements) and self.elements[self.selected_element].get("kind")=="blur":
            self.elements[self.selected_element]["strength"]=self.blur_strength
            self.schedule_editor_render()

    def add_brush_element(self,thickness,color,hardness):
        if not hasattr(self,"workspace"): return
        ww,wh=self.workspace
        element={"kind":"brush","x":0,"y":0,"w":1,"h":1,"color":color,"thickness":int(thickness),"hardness":int(hardness),"strokes":[],"below_chat":False}
        self.elements.append(element); self.added_element_history.append(element)
        self.selected_element=len(self.elements)-1
        self.brush_active_index=self.selected_element
        if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="normal",fg="#f6f3fb")
        self.update_element_color_button()
        self.render(interactive=True)

    def update_brush_bounds(self,element):
        """Keep a brush element's hit area limited to its painted strokes."""
        points=[point for stroke in element.get("strokes",[]) for point in stroke]
        if not points:
            element.update(x=0,y=0,w=1,h=1)
            return
        pad=max(1.0,float(element.get("thickness",12))/2.0)
        ww,wh=self.workspace
        left=max(0.0,min(x for x,_y in points)-pad); top=max(0.0,min(y for _x,y in points)-pad)
        right=min(float(ww),max(x for x,_y in points)+pad); bottom=min(float(wh),max(y for _x,y in points)+pad)
        element.update(x=left,y=top,w=max(1.0,right-left),h=max(1.0,bottom-top))

    def add_editor_element(self,kind):
        if not hasattr(self,"workspace"): return
        if kind=="text":
            self.open_add_text_dialog()
            return
        ww,wh=self.workspace
        if kind=="blur":
            width=min(360,max(40,int(ww*0.42))); height=min(150,max(35,int(wh*0.22)))
        elif kind in ("x","circle"):
            width=height=min(140,max(48,int(min(ww,wh)*0.20)))
        else:
            width=min(380,max(40,int(ww*0.46))); height=min(80,max(25,int(wh*0.12)))
        preferred=((ww-width)/2,(wh-height)/2)
        position=self.find_element_position(width,height,preferred)
        if position is None:
            messagebox.showinfo("Brak miejsca","Nie ma wolnego miejsca obok chatloga. Zaznacz opcję „Elementy mogą nachodzić na chat” i spróbuj ponownie.",parent=self)
            return
        element={"kind":kind,"x":position[0],"y":position[1],"w":width,"h":height,"color":DEFAULT_ELEMENT_COLOR,"strength":self.blur_strength,"below_chat":False}
        self.elements.append(element); self.added_element_history.append(element)
        self.selected_element=len(self.elements)-1
        if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="normal",fg="#f6f3fb")
        self.update_element_color_button()
        self.render(interactive=True)

    def open_add_text_dialog(self):
        win=tk.Toplevel(self); win.title("Dodaj tekst · PowerScreen"); win.geometry("620x650"); win.minsize(560,600); win.configure(bg="#0d1119"); win.transient(self); win.grab_set()
        tk.Frame(win,bg="#7659d6",height=4).pack(fill="x")
        header=tk.Frame(win,bg="#151b27",padx=22,pady=16); header.pack(fill="x")
        tk.Label(header,text="DODAJ TEKST",bg="#151b27",fg="#f5f6fb",font=("Segoe UI",13,"bold")).pack(anchor="w")
        tk.Label(header,text="Wpisz treść, wybierz czcionkę i zobacz jej podgląd.",bg="#151b27",fg="#929db2",font=("Segoe UI",9)).pack(anchor="w",pady=(4,0))
        body=tk.Frame(win,bg="#0d1119",padx=22,pady=16); body.pack(fill="both",expand=True)
        tk.Label(body,text="TREŚĆ",bg="#0d1119",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(0,5))
        text_input=tk.Text(body,height=5,wrap="word",bg="#101621",fg="#f5f6fb",insertbackground="white",selectbackground="#7659d6",relief="flat",highlightthickness=1,highlightbackground="#30394b",highlightcolor="#7659d6",font=("Segoe UI",10),padx=10,pady=8)
        text_input.pack(fill="x"); text_input.focus_set()
        system_families={name for name in tkfont.families(self) if name and not name.startswith("@")}
        system_families.update(record[0] for record in installed_font_catalog().values())
        families=sorted(system_families,key=str.casefold)
        if "Arial" not in families: families.insert(0,"Arial")
        font_family_var=tk.StringVar(value="Arial" if "Arial" in families else families[0])
        font_size_var=tk.StringVar(value="32"); text_color_var=tk.StringVar(value="#FFFFFF"); outline_var=tk.BooleanVar(value=False); outline_color_var=tk.StringVar(value="#000000"); opacity_var=tk.IntVar(value=100)
        font_row=tk.Frame(body,bg="#0d1119"); font_row.pack(fill="x",pady=(13,0))
        font_group=tk.Frame(font_row,bg="#0d1119"); font_group.pack(side="left",fill="x",expand=True,padx=(0,12))
        tk.Label(font_group,text="CZCIONKA · ZAINSTALOWANE KROJE",bg="#0d1119",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(0,5))
        font_combo=ttk.Combobox(font_group,textvariable=font_family_var,values=families,state="readonly")
        font_combo.pack(fill="x",ipady=3)
        size_group=tk.Frame(font_row,bg="#0d1119"); size_group.pack(side="right")
        tk.Label(size_group,text="ROZMIAR",bg="#0d1119",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(0,5))
        size_box=tk.Spinbox(size_group,from_=8,to=128,textvariable=font_size_var,width=6,bg="#101621",fg="#f5f6fb",insertbackground="white",buttonbackground="#252e3d",relief="flat",highlightthickness=1,highlightbackground="#30394b",font=("Segoe UI",10,"bold"))
        size_box.pack(ipady=6)
        preview_card=tk.Frame(body,bg="#151b27",highlightthickness=1,highlightbackground="#30394b",padx=12,pady=10); preview_card.pack(fill="x",pady=(13,0))
        tk.Label(preview_card,text="PODGLĄD KROJU",bg="#151b27",fg="#929db2",font=("Segoe UI",8,"bold")).pack(anchor="w")
        font_preview=tk.Label(preview_card,bg="#151b27",anchor="w",pady=4)
        font_preview.pack(fill="x")

        options=tk.Frame(body,bg="#0d1119"); options.pack(fill="x",pady=(13,0))
        tk.Label(options,text="KOLOR TEKSTU",bg="#0d1119",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(side="left")
        color_swatch=tk.Label(options,text="  #FFFFFF  ",bg=text_color_var.get(),fg="#111722",font=("Segoe UI",8,"bold"),padx=6,pady=7); color_swatch.pack(side="left",padx=(10,0))
        def choose_text_color():
            _rgb,value=colorchooser.askcolor(color=text_color_var.get(),parent=win,title="Kolor tekstu")
            if value:
                text_color_var.set(value.upper()); color_swatch.config(text=f"  {value.upper()}  ",bg=value)
                update_font_preview()
        tk.Button(options,text="Zmień kolor",command=choose_text_color,bg="#202938",fg="#f5f6fb",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=10,pady=7).pack(side="left",padx=(8,0))
        outline_row=tk.Frame(body,bg="#0d1119"); outline_row.pack(fill="x",pady=(9,0))
        tk.Checkbutton(outline_row,text="Obwódka tekstu",variable=outline_var,bg="#0d1119",fg="#c4ccdb",selectcolor="#151b27",activebackground="#0d1119",activeforeground="white",font=("Segoe UI",9)).pack(side="left")
        outline_color_button=tk.Button(outline_row,text="Kolor obwódki · #000000",bg="#202938",fg="#f5f6fb",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=10,pady=7,state="disabled")
        outline_color_button.pack(side="right")

        def choose_outline_color():
            _rgb,value=colorchooser.askcolor(color=outline_color_var.get(),parent=win,title="Kolor obwódki")
            if value:
                outline_color_var.set(value.upper()); outline_color_button.config(text=f"Kolor obwódki · {value.upper()}"); update_font_preview()

        outline_color_button.config(command=choose_outline_color)

        def toggle_outline(*_args):
            outline_color_button.config(state="normal" if outline_var.get() else "disabled")
            opacity_slider.config(state="normal" if outline_var.get() else "disabled")
            update_font_preview()

        outline_var.trace_add("write",toggle_outline)

        opacity_card=tk.Frame(body,bg="#151b27",highlightthickness=1,highlightbackground="#30394b",padx=12,pady=8); opacity_card.pack(fill="x",pady=(12,0))
        opacity_header=tk.Frame(opacity_card,bg="#151b27"); opacity_header.pack(fill="x")
        tk.Label(opacity_header,text="PRZEZROCZYSTOŚĆ OBRYSU",bg="#151b27",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(side="left")
        opacity_value=tk.Label(opacity_header,text="100%",bg="#252e3d",fg="#d8ceff",font=("Segoe UI",9,"bold"),padx=8,pady=2); opacity_value.pack(side="right")
        tk.Label(opacity_card,text="Reguluje tylko obwódkę — sam tekst pozostaje nieprzezroczysty.",bg="#151b27",fg="#929db2",font=("Segoe UI",8)).pack(anchor="w",pady=(3,0))
        opacity_slider=tk.Scale(opacity_card,from_=0,to=100,orient="horizontal",showvalue=False,resolution=1,variable=opacity_var,bg="#151b27",fg="#f5f6fb",troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=20,width=12,command=lambda value:(opacity_value.config(text=f"{int(float(value))}%"),update_font_preview()))
        opacity_slider.pack(fill="x",pady=(3,0)); opacity_slider.config(state="disabled")

        def update_font_preview(*_args):
            try: size=max(8,min(128,int(font_size_var.get())))
            except ValueError: size=32
            family=font_family_var.get(); path,index=system_font_info(family)
            sample={"text":"PowerScreen  AaĄą  123","font_family":family,"font_file":path,"font_index":index,"font_size":min(46,size),"outline":outline_var.get(),"outline_color":outline_color_var.get(),"opacity":opacity_var.get(),"color":text_color_var.get()}
            preview_image=Image.new("RGBA",(510,58),(21,27,39,255)); preview_image.alpha_composite(render_text_overlay(sample,510,58))
            photo=ImageTk.PhotoImage(preview_image); font_preview.configure(image=photo); font_preview.image=photo
        font_family_var.trace_add("write",update_font_preview); font_size_var.trace_add("write",update_font_preview); outline_var.trace_add("write",update_font_preview); opacity_var.trace_add("write",update_font_preview)
        font_combo.bind("<<ComboboxSelected>>",update_font_preview)
        update_font_preview()
        footer=tk.Frame(win,bg="#151b27",padx=22,pady=13); footer.pack(fill="x")
        tk.Button(footer,text="Anuluj",command=win.destroy,bg="#202938",fg="#d7dbea",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=15,pady=9).pack(side="right",padx=(8,0))

        def add_text(_event=None):
            text=text_input.get("1.0","end-1c").strip()
            if not text:
                messagebox.showinfo("Dodaj tekst","Wpisz treść napisu.",parent=win); text_input.focus_set(); return "break"
            try: size=max(8,min(128,int(font_size_var.get())))
            except ValueError:
                messagebox.showinfo("Rozmiar tekstu","Podaj rozmiar od 8 do 128 px.",parent=win); return "break"
            ww,wh=self.workspace; max_width=max(20,ww-16)
            measure=ImageDraw.Draw(Image.new("RGBA",(1,1)))
            while size>8:
                selected_font=load_system_font(font_family_var.get(),size)
                wrapped=wrap_pil_text(measure,text,selected_font,max_width-12)
                bbox=measure.multiline_textbbox((0,0),wrapped,font=selected_font,spacing=2,stroke_width=2 if outline_var.get() else 0)
                if bbox[3]-bbox[1]+12<=wh: break
                size-=1
            element_width=min(max_width,max(24,int(bbox[2]-bbox[0]+12)))
            element_height=min(wh,max(20,int(bbox[3]-bbox[1]+12)))
            preferred=((ww-element_width)/2,(wh-element_height)/2)
            position=self.find_element_position(element_width,element_height,preferred)
            if position is None:
                messagebox.showinfo("Brak miejsca","Nie ma wolnego miejsca na napis. Włącz „Elementy mogą nachodzić na chat” albo zmień jego treść.",parent=win); return "break"
            selected_family=font_family_var.get(); font_file,font_index=system_font_info(selected_family)
            element={"kind":"text","x":position[0],"y":position[1],"w":element_width,"h":element_height,"text":text,"font_family":selected_family,"font_file":font_file,"font_index":font_index,"font_size":size,"color":text_color_var.get(),"outline":outline_var.get(),"outline_color":outline_color_var.get(),"opacity":opacity_var.get(),"below_chat":False}
            self.elements.append(element); self.added_element_history.append(element)
            self.selected_element=len(self.elements)-1
            if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="normal",fg="#f6f3fb")
            self.update_element_color_button(); self.render(interactive=True); win.destroy(); return "break"

        tk.Button(footer,text="Dodaj tekst",command=add_text,bg="#7659d6",fg="white",activebackground="#886ced",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=16,pady=9).pack(side="right")
        text_input.bind("<Control-Return>",add_text)

    def update_element_color_button(self):
        if not hasattr(self,"element_color_button"): return
        item=self.elements[self.selected_element] if self.selected_element is not None and 0<=self.selected_element<len(self.elements) else None
        enabled=bool(item and item.get("kind") in ("x","circle","bar","black"))
        color=item.get("color",DEFAULT_ELEMENT_COLOR) if enabled else "#202938"
        self.element_color_button.config(state="normal" if enabled else "disabled",bg=color,fg="#ffffff" if enabled else "#8792a6",text=f"Kolor elementu · {color.upper()}" if enabled else "Kolor elementu")
        layer_check=getattr(self,"element_below_chat_check",None)
        if layer_check is not None:
            self.element_below_chat_var.set(bool(item and item.get("below_chat",False)))
            layer_check.config(state="normal" if item else "disabled")
        self.update_blur_controls()

    def toggle_selected_element_below_chat(self):
        if self.selected_element is None or not (0<=self.selected_element<len(self.elements)): return
        item=self.elements[self.selected_element]
        item["below_chat"]=bool(self.element_below_chat_var.get())
        if hasattr(self,"canvas"):
            self._blur_base_cache_key=None
            self.render(interactive=True)

    def update_blur_controls(self):
        card=getattr(self,"blur_strength_card",None)
        if not card: return
        selected=self.selected_element is not None and 0<=self.selected_element<len(self.elements)
        item=self.elements[self.selected_element] if selected else None
        if item and item.get("kind")=="blur":
            value=max(0,min(10,int(round(item.get("strength",5)))))
            self.blur_strength=value; self.blur_strength_var.set(value)
            self.blur_strength_value_label.config(text=f"{value} px")
            if not card.winfo_manager(): card.pack(fill="x",before=self.remove_element_button,pady=(0,8))
        elif card.winfo_manager():
            card.pack_forget()

    def choose_element_color(self):
        if self.selected_element is None or not (0<=self.selected_element<len(self.elements)): return
        item=self.elements[self.selected_element]
        if item.get("kind") not in ("x","circle","bar","black"): return
        win=tk.Toplevel(self); win.title("Kolor elementu · PowerScreen"); win.geometry("470x430"); win.resizable(False,False); win.configure(bg="#0d1119"); win.transient(self); win.grab_set()
        current=item.get("color",DEFAULT_ELEMENT_COLOR).upper(); draft=tk.StringVar(value=current)
        tk.Frame(win,bg="#7659d6",height=4).pack(fill="x")
        header=tk.Frame(win,bg="#151b27",padx=20,pady=15); header.pack(fill="x")
        tk.Label(header,text="KOLOR KSZTAŁTU",bg="#151b27",fg="#f5f6fb",font=("Segoe UI",12,"bold")).pack(anchor="w")
        tk.Label(header,text="Wybierz próbkę lub wpisz własny kod HEX.",bg="#151b27",fg="#929db2",font=("Segoe UI",9)).pack(anchor="w",pady=(4,0))
        body=tk.Frame(win,bg="#0d1119",padx=20,pady=14); body.pack(fill="both",expand=True)
        tk.Label(body,text="PALETA",bg="#0d1119",fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(0,8))
        palette=(
            "#FF2D2D","#FF1744","#F50057","#D500F9","#651FFF","#3D5AFE","#2979FF","#00B0FF","#00E5FF","#1DE9B6",
            "#76FF03","#C6FF00","#FFEA00","#FFC400","#FF9100","#FF3D00","#F44336","#E91E63","#9C27B0","#673AB7",
            "#3F51B5","#2196F3","#03A9F4","#00BCD4","#009688","#4CAF50","#8BC34A","#CDDC39","#FFEB3B","#FFC107",
            "#FF9800","#FF5722","#795548","#9E9E9E","#607D8B","#F8FAFC","#CBD5E1","#64748B","#334155","#111827",
        )
        grid=tk.Frame(body,bg="#0d1119"); grid.pack(anchor="w")
        swatches=[]
        def normalized(value):
            raw=value.strip().lstrip("#")
            if len(raw)==3 and all(c in "0123456789abcdefABCDEF" for c in raw): raw="".join(c*2 for c in raw)
            return "#"+raw.upper() if len(raw)==6 and all(c in "0123456789abcdefABCDEF" for c in raw) else None
        preview=tk.Frame(body,bg="#111722",highlightthickness=1,highlightbackground="#283347",padx=10,pady=8); preview.pack(fill="x",pady=(14,0))
        swatch=tk.Frame(preview,bg=current,width=48,height=36,highlightthickness=1,highlightbackground="#ffffff"); swatch.pack(side="left"); swatch.pack_propagate(False)
        code=tk.Entry(preview,textvariable=draft,bg="#0b1019",fg="#f6f3fb",insertbackground="#ffffff",relief="flat",highlightthickness=1,highlightbackground="#303b4d",font=("Consolas",11,"bold"),width=12)
        code.pack(side="left",fill="x",expand=True,ipady=8,padx=(10,0))
        def sync_preview(*_args):
            value=normalized(draft.get())
            if value:
                swatch.config(bg=value)
                for chip,color in swatches: chip.config(highlightbackground="#ffffff" if value==color else "#283347",highlightthickness=2 if value==color else 1)
        draft.trace_add("write",sync_preview)
        for index,color in enumerate(palette):
            chip=tk.Button(grid,bg=color,activebackground=color,relief="flat",bd=0,width=3,height=1,cursor="hand2",command=lambda c=color:draft.set(c))
            chip.grid(row=index//10,column=index%10,padx=(0,6),pady=(0,6),ipady=3)
            chip.config(highlightthickness=2 if current==color else 1,highlightbackground="#ffffff" if current==color else "#283347")
            swatches.append((chip,color))
        footer=tk.Frame(win,bg="#151b27",padx=20,pady=13); footer.pack(fill="x")
        status=tk.Label(footer,text="",bg="#151b27",fg="#ffba69",font=("Segoe UI",8)); status.pack(side="left")
        def apply_color(_event=None):
            value=normalized(draft.get())
            if not value:
                status.config(text="Wpisz poprawny kolor, np. #FF2D2D."); return "break"
            item["color"]=value; self.update_element_color_button(); self.render(interactive=True); win.destroy()
            return "break"
        tk.Button(footer,text="Anuluj",command=win.destroy,bg="#202938",fg="#d7dbea",activebackground="#303b50",activeforeground="#ffffff",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=16,pady=9).pack(side="right",padx=(8,0))
        tk.Button(footer,text="Zastosuj kolor",command=apply_color,bg="#7659d6",fg="#ffffff",activebackground="#8a6bec",activeforeground="#ffffff",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=16,pady=9).pack(side="right")
        code.bind("<Return>",apply_color); code.focus_set()

    def undo_last_added(self,event=None):
        widget=getattr(event,"widget",None)
        if widget is not None:
            try:
                if widget.winfo_toplevel() is not self or widget.winfo_class() in ("Entry","TEntry","Text","TCombobox"):
                    return None
            except tk.TclError:
                return None
        while self.added_element_history:
            candidate=self.added_element_history.pop()
            index=next((i for i,item in enumerate(self.elements) if item is candidate),None)
            if index is None: continue
            self.elements.pop(index)
            if self.brush_active_index==index:
                self.brush_active_index=None; self.brush_stroke=None; self.canvas.delete("brush-live")
            elif self.brush_active_index is not None and self.brush_active_index>index:
                self.brush_active_index-=1
            if self.selected_element==index: self.selected_element=None
            elif self.selected_element is not None and self.selected_element>index: self.selected_element-=1
            if hasattr(self,"remove_element_button"):
                self.remove_element_button.config(state="normal" if self.elements else "disabled",fg="#f6f3fb" if self.elements else "#8792a6")
            self.update_element_color_button()
            self.render(interactive=True)
            return "break"
        return "break"

    def remove_selected_element(self):
        if self.selected_element is None or not (0<=self.selected_element<len(self.elements)): return
        removed=self.elements.pop(self.selected_element)
        self.added_element_history=[item for item in self.added_element_history if item is not removed]
        if self.brush_active_index==self.selected_element:
            self.brush_active_index=None; self.brush_stroke=None; self.canvas.delete("brush-live")
        self.selected_element=None
        if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="disabled",fg="#8792a6")
        self.update_element_color_button()
        self.render(interactive=True)

    def delete_selected_element(self,event=None):
        widget=getattr(event,"widget",None)
        if widget is not None:
            try:
                if widget.winfo_toplevel() is not self or widget.winfo_class() in ("Entry","TEntry","Text","TCombobox"):
                    return None
            except tk.TclError:
                return None
        if self.selected_element is None or not (0<=self.selected_element<len(self.elements)):
            return None
        self.remove_selected_element()
        return "break"

    def copy_element_to_clipboard(self,index):
        if index is None or not (0<=index<len(self.elements)): return None
        source=self.elements[index]
        self.element_clipboard=source.copy()
        if source.get("kind")=="brush":
            self.element_clipboard["strokes"]=[list(stroke) for stroke in source.get("strokes",[])]
        self.element_clipboard_paste_count=0
        return "break"

    def copy_selected_element(self,event=None):
        widget=getattr(event,"widget",None)
        if widget is not None:
            try:
                if widget.winfo_toplevel() is not self or widget.winfo_class() in ("Entry","TEntry","Text","TCombobox"):
                    return None
            except tk.TclError:
                return None
        if self.selected_element is None or not (0<=self.selected_element<len(self.elements)):
            return None
        return self.copy_element_to_clipboard(self.selected_element)

    def paste_element(self,event=None):
        widget=getattr(event,"widget",None)
        if widget is not None:
            try:
                if widget.winfo_toplevel() is not self or widget.winfo_class() in ("Entry","TEntry","Text","TCombobox"):
                    return None
            except tk.TclError:
                return None
        if not self.element_clipboard or not hasattr(self,"workspace"):
            return None
        source=self.element_clipboard
        self.element_clipboard_paste_count+=1
        offset=20*self.element_clipboard_paste_count
        preferred=(source["x"]+offset,source["y"]+offset)
        position=self.find_element_position(source["w"],source["h"],preferred,below_chat=bool(source.get("below_chat",False)))
        if position is None:
            messagebox.showinfo("Brak miejsca","Nie ma miejsca na wklejenie elementu poza chatlogiem. Zaznacz opcję „Elementy mogą nachodzić na chat” i spróbuj ponownie.",parent=self)
            return "break"
        duplicate=source.copy()
        if source.get("kind")=="brush":
            dx=position[0]-source["x"]; dy=position[1]-source["y"]
            duplicate["strokes"]=[[(x+dx,y+dy) for x,y in stroke] for stroke in source.get("strokes",[])]
        duplicate["x"],duplicate["y"]=position
        self.elements.append(duplicate); self.added_element_history.append(duplicate); self.selected_element=len(self.elements)-1
        if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="normal",fg="#f6f3fb")
        self.update_element_color_button(); self.render(interactive=True)
        return "break"

    def element_overlaps_chat(self,x,y,width,height,below_chat=False):
        if below_chat or self.elements_over_chat.get() or not self.chat_lines: return False
        bx,by,bw,bh=getattr(self,"chat_bbox",(-1,-1,0,0))
        if bw<=0 or bh<=0: return False
        gap=3
        return x < bx+bw+gap and x+width > bx-gap and y < by+bh+gap and y+height > by-gap

    def find_element_position(self,width,height,preferred,below_chat=False):
        ww,wh=self.workspace
        # Keep a 1 px safe area from the workspace edge for every element.
        edge_x=min(1,max(0,(ww-width)/2)); edge_y=min(1,max(0,(wh-height)/2))
        max_x=max(edge_x,ww-width-edge_x); max_y=max(edge_y,wh-height-edge_y)
        px=max(edge_x,min(max_x,float(preferred[0]))); py=max(edge_y,min(max_y,float(preferred[1])))
        bx,by,bw,bh=getattr(self,"chat_bbox",(-1,-1,0,0))
        candidates=[(px,py),(edge_x,edge_y),(max_x,edge_y),(edge_x,max_y),(max_x,max_y),((ww-width)/2,(wh-height)/2)]
        if bw>0 and bh>0:
            candidates.extend(((bx-width-5,py),(bx+bw+5,py),(px,by-height-5),(px,by+bh+5)))
        valid=[]
        for x,y in candidates:
            x=max(edge_x,min(max_x,float(x))); y=max(edge_y,min(max_y,float(y)))
            if not self.element_overlaps_chat(x,y,width,height,below_chat=below_chat): valid.append((x,y))
        if not valid: return None
        return min(valid,key=lambda point:(point[0]-px)**2+(point[1]-py)**2)

    def toggle_elements_chat_overlap(self):
        allowed=self.elements_over_chat.get()
        self.settings["elements_over_chat"]=allowed; save_settings(self.settings)
        if not allowed and hasattr(self,"workspace"):
            for item in self.elements:
                if self.element_overlaps_chat(item["x"],item["y"],item["w"],item["h"],below_chat=bool(item.get("below_chat",False))):
                    position=self.find_element_position(item["w"],item["h"],(item["x"],item["y"]),below_chat=bool(item.get("below_chat",False)))
                    if position is None:
                        self.elements_over_chat.set(True); self.settings["elements_over_chat"]=True; save_settings(self.settings)
                        messagebox.showinfo("Brak miejsca","Nie można ustawić wszystkich elementów poza chatlogiem.",parent=self)
                        return
                    item["x"],item["y"]=position
        if hasattr(self,"canvas"): self.render(interactive=True)

    def open_image_settings(self):
        bg="#0d1119"; panel="#151b27"; muted="#929db2"; white="#f5f6fb"; purple="#7659d6"
        win=tk.Toplevel(self); win.title("Ustawienia screena · PowerScreen"); win.geometry("560x850"); win.minsize(530,800); win.resizable(False,False); win.configure(bg=bg); win.transient(self)
        outer=tk.Frame(win,bg=bg); outer.pack(fill="both",expand=True)
        header=tk.Frame(outer,bg=bg); header.pack(fill="x",padx=24,pady=(20,15))
        mark=tk.Frame(header,bg=purple,width=42,height=42); mark.pack(side="left"); mark.pack_propagate(False)
        tk.Label(mark,text="◐",bg=purple,fg="white",font=("Segoe UI",19,"bold")).pack(expand=True)
        heading=tk.Frame(header,bg=bg); heading.pack(side="left",padx=(12,0))
        tk.Label(heading,text="Ustawienia screena",bg=bg,fg=white,font=("Segoe UI",16,"bold")).pack(anchor="w")
        tk.Label(heading,text="Dopasuj wygląd obrazu. Podgląd zmienia się na żywo.",bg=bg,fg=muted,font=("Segoe UI",9)).pack(anchor="w",pady=(3,0))
        tk.Frame(outer,bg="#252d3b",height=1).pack(fill="x",padx=24)
        content_shell=tk.Frame(outer,bg=bg); content_shell.pack(fill="both",expand=True,padx=24,pady=(12,8))
        content_canvas=tk.Canvas(content_shell,bg=bg,highlightthickness=0,bd=0)
        content_scrollbar=ttk.Scrollbar(content_shell,orient="vertical",command=content_canvas.yview,style="Dark.Vertical.TScrollbar")
        content_canvas.configure(yscrollcommand=content_scrollbar.set)
        content_canvas.pack(side="left",fill="both",expand=True)
        content=tk.Frame(content_canvas,bg=bg)
        content_window=content_canvas.create_window((0,0),window=content,anchor="nw")

        def sync_filter_scroll(_event=None):
            content_canvas.configure(scrollregion=content_canvas.bbox("all"))
            content_canvas.itemconfigure(content_window,width=content_canvas.winfo_width())
            content_canvas.after_idle(update_filter_scrollbar)

        def update_filter_scrollbar():
            bounds=content_canvas.bbox("all")
            canvas_height=content_canvas.winfo_height()
            if bounds and bounds[3]-bounds[1]>canvas_height+2:
                if not content_scrollbar.winfo_manager(): content_scrollbar.pack(side="right",fill="y")
            elif content_scrollbar.winfo_manager():
                content_scrollbar.pack_forget()

        def wheel_filter_settings(event):
            if event.delta:
                content_canvas.yview_scroll(-int(event.delta/120) or (-1 if event.delta>0 else 1),"units")
            elif getattr(event,"num",None)==4:
                content_canvas.yview_scroll(-1,"units")
            elif getattr(event,"num",None)==5:
                content_canvas.yview_scroll(1,"units")

        content.bind("<Configure>",sync_filter_scroll)
        content_canvas.bind("<Configure>",sync_filter_scroll)
        content_canvas.bind("<Enter>",lambda _event:content_canvas.bind_all("<MouseWheel>",wheel_filter_settings))
        content_canvas.bind("<Leave>",lambda _event:content_canvas.unbind_all("<MouseWheel>"))
        content_canvas.bind("<Destroy>",lambda event:content_canvas.unbind_all("<MouseWheel>") if event.widget is content_canvas else None)
        filter_heading=tk.Frame(content,bg=bg); filter_heading.pack(fill="x",pady=(0,5))
        tk.Label(filter_heading,text="FILTRY",bg=bg,fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(side="left")
        selected_name=tk.Label(filter_heading,text=self.image_filters.get("preset","Oryginalny"),bg=bg,fg="#c9bfff",font=("Segoe UI",8,"bold")); selected_name.pack(side="right")
        gallery=tk.Frame(content,bg=bg); gallery.pack(fill="x",pady=(0,8))
        thumbnail_source=ImageOps.fit(self.original,(108,60),method=Image.Resampling.LANCZOS)
        thumbnails=[]; win.filter_preview_images=thumbnails
        tiles={}; custom_tiles={}; controls={}; control_vars={}; badges={}; updating_controls={"value":False}

        def update_tile_selection():
            current=self.image_filters.get("preset")
            for name,(shell,inner) in tiles.items():
                shell.configure(bg=purple if current==name else "#30394b")
                inner.configure(bg="#202938" if current==name else "#151b27")
            for token,(shell,inner) in custom_tiles.items():
                shell.configure(bg=purple if current==token else "#30394b")
                inner.configure(bg="#202938" if current==token else "#151b27")

        def select_preset(name):
            self.image_filters={"preset":name,**FILTER_PRESETS[name],"noise":0,"temperature":0}
            updating_controls["value"]=True
            for key,scale in controls.items():
                amount=self.image_filters.get(key,0 if key=="noise" else 1.0)
                scale.set(amount); badges[key].config(text=(f"{amount:.0f}" if key in ("noise","temperature") else f"{amount:.2f}×"))
            updating_controls["value"]=False
            selected_name.config(text=name); update_tile_selection(); self.schedule_filter_render()

        custom_gallery=tk.Frame(content,bg=bg)

        def select_custom_preset(name):
            entry=next((item for item in self.settings.get("custom_filter_presets",[]) if item.get("name")==name),None)
            if not entry: return
            token=f"custom:{name}"
            self.image_filters={**DEFAULT_FILTER_SETTINGS,**entry.get("filters",{}),"preset":token}
            updating_controls["value"]=True
            for key,scale in controls.items():
                amount=self.image_filters.get(key,0 if key in ("noise","temperature") else 1.0)
                scale.set(amount)
                badges[key].config(text=(f"{amount:+.0f}" if key=="temperature" else f"{amount:.0f}" if key=="noise" else f"{amount:.2f}×"))
            updating_controls["value"]=False
            selected_name.config(text=name); update_tile_selection(); self.schedule_filter_render()

        def delete_custom_preset(name):
            if not messagebox.askyesno("Usuń preset",f"Usunąć preset „{name}”?",parent=win): return
            self.settings["custom_filter_presets"]=[item for item in self.settings.get("custom_filter_presets",[]) if item.get("name")!=name]
            save_settings(self.settings); render_custom_presets()
            if self.image_filters.get("preset")==f"custom:{name}": select_preset("Oryginalny")

        def render_custom_presets():
            for child in custom_gallery.winfo_children(): child.destroy()
            custom_tiles.clear()
            for index,item in enumerate(self.settings.get("custom_filter_presets",[])):
                name=item.get("name",""); filters=item.get("filters",{})
                if not name or not isinstance(filters,dict): continue
                row,column=divmod(index,4)
                shell=tk.Frame(custom_gallery,bg="#30394b",padx=1,pady=1,cursor="hand2")
                shell.grid(row=row,column=column,sticky="nsew",padx=3,pady=3)
                inner=tk.Frame(shell,bg="#151b27",padx=4,pady=4,cursor="hand2"); inner.pack(fill="both",expand=True)
                preview=self.apply_image_filters(thumbnail_source.copy(),filters)
                preview_photo=ImageTk.PhotoImage(preview); thumbnails.append(preview_photo)
                preview_label=tk.Label(inner,image=preview_photo,bg="#0b1018",bd=0,cursor="hand2"); preview_label.pack(fill="x")
                title_row=tk.Frame(inner,bg="#151b27"); title_row.pack(fill="x",pady=(3,0))
                title=tk.Label(title_row,text=name,bg="#151b27",fg=white,font=("Segoe UI",8,"bold"),cursor="hand2",anchor="w"); title.pack(side="left",fill="x",expand=True)
                delete=tk.Button(title_row,text="×",command=lambda n=name:delete_custom_preset(n),bg="#252e3d",fg="#aab4c7",activebackground="#9d3e54",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),width=2,cursor="hand2"); delete.pack(side="right",padx=(3,0))
                token=f"custom:{name}"; custom_tiles[token]=(shell,inner)
                for widget in (shell,inner,preview_label,title): widget.bind("<Button-1>",lambda _event,n=name:select_custom_preset(n))
                custom_gallery.grid_columnconfigure(column,weight=1,uniform="custom-filter")
            update_tile_selection()

        custom_heading=tk.Frame(content,bg=bg)
        tk.Label(custom_heading,text="MOJE PRESETY",bg=bg,fg="#aab4c7",font=("Segoe UI",8,"bold")).pack(side="left")
        custom_entry_row=tk.Frame(content,bg=bg)
        custom_name_var=tk.StringVar()
        custom_name_entry=tk.Entry(custom_entry_row,textvariable=custom_name_var,bg="#101621",fg=white,insertbackground=white,relief="flat",highlightthickness=1,highlightbackground="#30394b",highlightcolor="#7659d6",font=("Segoe UI",9))
        custom_name_entry.pack(side="left",fill="x",expand=True,ipady=7,padx=(0,8))

        def save_custom_preset():
            name=custom_name_var.get().strip()
            if not name:
                messagebox.showinfo("Nazwa presetu","Wpisz nazwę swojego presetu.",parent=win); custom_name_entry.focus_set(); return
            presets=self.settings.setdefault("custom_filter_presets",[])
            existing=next((item for item in presets if item.get("name","").casefold()==name.casefold()),None)
            if existing and not messagebox.askyesno("Nadpisz preset",f"Preset „{existing['name']}” już istnieje. Zastąpić go bieżącymi ustawieniami?",parent=win): return
            filters={key:value for key,value in self.image_filters.items() if key in {"grayscale","brightness","contrast","saturation","sharpness","tint","tint_strength","noise","temperature"}}
            if existing:
                existing["name"]=name; existing["filters"]=filters
            else:
                presets.append({"name":name,"filters":filters})
            save_settings(self.settings); custom_name_var.set(""); render_custom_presets(); select_custom_preset(name)

        tk.Button(custom_entry_row,text="Zapisz preset",command=save_custom_preset,bg=purple,fg="white",activebackground="#886ced",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=10,pady=7).pack(side="right")
        for index,(name,preset) in enumerate(FILTER_PRESETS.items()):
            row,column=divmod(index,4)
            shell=tk.Frame(gallery,bg="#30394b",padx=1,pady=1,cursor="hand2")
            shell.grid(row=row,column=column,sticky="nsew",padx=3,pady=3)
            inner=tk.Frame(shell,bg="#151b27",padx=4,pady=4,cursor="hand2"); inner.pack(fill="both",expand=True)
            preview=self.apply_image_filters(thumbnail_source.copy(),{"preset":name,**preset})
            preview_photo=ImageTk.PhotoImage(preview); thumbnails.append(preview_photo)
            preview_label=tk.Label(inner,image=preview_photo,bg="#0b1018",bd=0,cursor="hand2"); preview_label.pack(fill="x")
            name_label=tk.Label(inner,text=name,bg="#151b27",fg=white,font=("Segoe UI",8,"bold"),cursor="hand2"); name_label.pack(fill="x",pady=(4,1))
            tiles[name]=(shell,inner)
            for widget in (shell,inner,preview_label,name_label):
                widget.bind("<Button-1>",lambda _event,selected=name:select_preset(selected))
            gallery.grid_columnconfigure(column,weight=1,uniform="filter")
        update_tile_selection()

        controls_heading=tk.Label(content,text="DOSTOSUJ FILTR",bg=bg,fg="#aab4c7",font=("Segoe UI",8,"bold")); controls_heading.pack(anchor="w",pady=(1,5))
        definitions=(
            ("brightness","Jasność","Rozjaśnij lub przyciemnij obraz.",0.0,2.0,0.05),
            ("contrast","Kontrast","Zwiększ lub zmniejsz różnicę między jasnymi i ciemnymi partiami.",0.0,2.0,0.05),
            ("saturation","Nasycenie","Zmień intensywność kolorów.",0.0,2.0,0.05),
            ("sharpness","Ostrość","Dodaj lub zmniejsz wyrazistość detali.",0.0,2.0,0.05),
            ("temperature","Temperatura","Przesuń balans kolorów w stronę chłodnych lub ciepłych barw.",-100.0,100.0,1.0),
            ("noise","Szum","Dodaj subtelne ziarno filmowe.",0.0,40.0,1.0),
        )
        for key,title,description,minimum,maximum,resolution in definitions:
            shell=tk.Frame(content,bg="#283246",padx=1,pady=1); shell.pack(fill="x",pady=(0,8))
            body=tk.Frame(shell,bg=panel,padx=14,pady=8); body.pack(fill="x")
            top=tk.Frame(body,bg=panel); top.pack(fill="x")
            tk.Label(top,text=title,bg=panel,fg=white,font=("Segoe UI",9,"bold")).pack(side="left")
            initial_value=self.image_filters.get(key,0 if key in ("noise","temperature") else 1.0)
            badge=tk.Label(top,text=(f"{initial_value:+.0f}" if key=="temperature" else f"{initial_value:.0f}" if key=="noise" else f"{initial_value:.2f}×"),bg="#252e3d",fg="#d8ceff",font=("Segoe UI",9,"bold"),padx=8,pady=2); badge.pack(side="right")
            badges[key]=badge
            tk.Label(body,text=description,bg=panel,fg=muted,font=("Segoe UI",8)).pack(anchor="w",pady=(2,0))
            def set_value(value,filter_key=key,value_badge=badge):
                amount=int(round(float(value))) if filter_key in ("noise","temperature") else round(float(value),2)
                display=(f"{amount:+d}" if filter_key=="temperature" else f"{amount}" if filter_key=="noise" else f"{amount:.2f}×")
                if updating_controls["value"]:
                    value_badge.config(text=display)
                    return
                self.image_filters[filter_key]=amount
                if filter_key=="saturation" and amount>0: self.image_filters["grayscale"]=False
                self.image_filters["preset"]="Własny"
                value_badge.config(text=display)
                selected_name.config(text="Własny"); update_tile_selection()
                self.schedule_filter_render()
            control_var=tk.DoubleVar(value=initial_value); control_vars[key]=control_var
            scale=tk.Scale(body,from_=minimum,to=maximum,orient="horizontal",showvalue=False,resolution=resolution,variable=control_var,bg=panel,fg=white,troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=20,width=13,command=set_value)
            scale.pack(fill="x",pady=(3,0)); controls[key]=scale

        custom_heading.pack(fill="x",pady=(8,4))
        custom_entry_row.pack(fill="x",pady=(0,8))
        custom_gallery.pack(fill="x",pady=(0,8))
        render_custom_presets()

        footer=tk.Frame(outer,bg=bg); footer.pack(side="bottom",fill="x",padx=24,pady=(0,16))
        def footer_button(parent,text,command,primary=False):
            base=purple if primary else "#202938"; hover="#886ced" if primary else "#303b50"
            button=tk.Button(parent,text=text,command=command,bg=base,fg=white,activebackground=hover,activeforeground=white,relief="flat",bd=0,highlightthickness=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=15,pady=9)
            button.bind("<Enter>",lambda _event:button.configure(bg=hover)); button.bind("<Leave>",lambda _event:button.configure(bg=base)); return button
        def reset_filters():
            select_preset("Oryginalny")
        footer_button(footer,"Przywróć domyślnie",reset_filters).pack(side="left")
        footer_button(footer,"Gotowe",win.destroy,primary=True).pack(side="right")

    def adapt_toolbar(self,event):
        narrow=event.width < 950
        if narrow:
            if self.filename_label.winfo_manager(): self.filename_label.pack_forget()
            self.chat_toolbar_button.configure(text="＋  CHATLOG",padx=12,font=("Segoe UI",9,"bold"))
            self.export_toolbar_button.configure(text="↗  EKSPORTUJ",padx=12,font=("Segoe UI",9,"bold"))
        else:
            if not self.filename_label.winfo_manager(): self.filename_label.pack(side="left",padx=14)
            self.chat_toolbar_button.configure(text="＋  CHATLOG",padx=20,font=("Segoe UI",10,"bold"))
            self.export_toolbar_button.configure(text="↗  EKSPORTUJ SCREENSHOT",padx=16,font=("Segoe UI",10,"bold"))

    def finish_editor_open(self):
        if not getattr(self,"_opening_editor",False) or not self.winfo_exists(): return
        self.update_idletasks()
        target_width,target_height=map(int,self.workspace)
        canvas_width,canvas_height=self.canvas.winfo_width(),self.canvas.winfo_height()
        if canvas_width < 100 or canvas_height < 100:
            self.after(60,self.finish_editor_open)
            return
        if (canvas_width,canvas_height)!=(target_width,target_height):
            attempts=getattr(self,"_editor_geometry_attempts",0)
            if attempts < 10:
                self._editor_geometry_attempts=attempts+1
                # Window manager decorations and DPI scaling can make the
                # nominal geometry slightly different from the canvas size.
                # Correct by the measured canvas delta while keeping the
                # configured workspace dimensions authoritative.
                window_width=max(300,self.winfo_width()+target_width-canvas_width)
                window_height=max(200,self.winfo_height()+target_height-canvas_height)
                self.geometry(f"{window_width}x{window_height}")
                self.after(60,self.finish_editor_open)
                return
        self._opening_editor=False
        self.render(interactive=False)

    def on_canvas_resize(self, event):
        if getattr(self,"_opening_editor",False): return
        if not hasattr(self, "workspace") or event.width < 100 or event.height < 100:
            return
        new_size=[int(event.width),int(event.height)]
        if new_size != self.workspace:
            self.workspace=new_size
            if getattr(self,"_initial_photo_fit",False):
                self.image_rect=self.native_photo_rect(new_size)
            if hasattr(self,"target_width_var"):
                self.target_width_var.set(str(new_size[0])); self.target_height_var.set(str(new_size[1]))
            if hasattr(self, "size_label"):
                self.size_label.config(text=f"Końcowy screenshot\n{new_size[0]} × {new_size[1]} px")
            if not getattr(self,"_resize_frame_job",None):
                self._resize_frame_job=self.after(35,self._render_resize_frame)
            if getattr(self,"_resize_final_job",None):
                self.after_cancel(self._resize_final_job)
            self._resize_final_job=self.after(150,self._render_resize_final)

    def apply_workspace_size(self):
        try:
            width=int(self.target_width_var.get()); height=int(self.target_height_var.get())
            if not (100 <= width <= 10000 and 100 <= height <= 10000): raise ValueError
        except (ValueError,tk.TclError):
            messagebox.showerror("Nieprawidłowy rozmiar","Wpisz szerokość i wysokość od 100 do 10000 px.")
            return
        # This changes only the active screenshot's workspace. The default
        # dimensions in Settings remain the size used for future screenshots.
        self.resize_window_to_workspace(width, height)

    def native_photo_rect(self,size):
        width,height=size
        return [(width-self.original.width)//2,(height-self.original.height)//2,self.original.width,self.original.height]

    def _render_resize_frame(self):
        self._resize_frame_job=None
        self.render(interactive=True)

    def _render_resize_final(self):
        self._resize_final_job=None
        if self._resize_frame_job:
            self.after_cancel(self._resize_frame_job); self._resize_frame_job=None
        if getattr(self,"_initial_photo_fit",False): self._initial_photo_fit=False
        self.render(interactive=False)

    def schedule_filter_render(self):
        self.schedule_editor_render()

    def schedule_editor_render(self):
        """Coalesce rapid slider events and render one crisp frame after they settle."""
        for name in ("_editor_render_job","_editor_render_final_job"):
            job=getattr(self,name,None)
            if job:
                try: self.after_cancel(job)
                except tk.TclError: pass
                setattr(self,name,None)
        self._editor_render_job=self.after(16,self._render_editor_interactive)
        self._editor_render_final_job=self.after(130,self._render_editor_final)

    def _render_editor_interactive(self):
        self._editor_render_job=None
        self.render(interactive=True)

    def _render_editor_final(self):
        self._editor_render_final_job=None
        if self._editor_render_job:
            try: self.after_cancel(self._editor_render_job)
            except tk.TclError: pass
            self._editor_render_job=None
        self.render(interactive=False)

    def schedule_live_render(self):
        # Throttle continuous pointer motion to about 60 updates per second;
        # restarting this timer on every mouse event starved redraws until
        # the user released the button.
        if self._live_render_job is None:
            self._live_render_job=self.after(16,self._render_live_frame)

    def _render_live_frame(self):
        self._live_render_job=None
        self.render(interactive=True)

    def change_canvas_zoom(self,value):
        next_zoom=max(0.5,min(2.0,float(value)/100.0))
        previous=max(0.01,self.canvas_zoom)
        if hasattr(self,"image_rect") and hasattr(self,"workspace"):
            ratio=next_zoom/previous; cx=self.workspace[0]/2; cy=self.workspace[1]/2
            ix,iy,iw,ih=self.image_rect
            self.image_rect=[cx+(ix-cx)*ratio,cy+(iy-cy)*ratio,iw*ratio,ih*ratio]
        self.canvas_zoom=next_zoom
        if hasattr(self,"canvas_zoom_value_label"):
            self.canvas_zoom_value_label.config(text=f"{round(self.canvas_zoom*100)}%")
        if self._zoom_render_job:
            try: self.after_cancel(self._zoom_render_job)
            except tk.TclError: pass
        self._zoom_render_job=self.after(16,self._render_canvas_zoom)

    def _render_canvas_zoom(self):
        self._zoom_render_job=None
        self.render(interactive=True)

    def finish_canvas_zoom(self,_event=None):
        if self._zoom_final_job:
            try: self.after_cancel(self._zoom_final_job)
            except tk.TclError: pass
        self._zoom_final_job=self.after(100,self._render_canvas_zoom_final)

    def _render_canvas_zoom_final(self):
        self._zoom_final_job=None
        if self._zoom_render_job:
            try: self.after_cancel(self._zoom_render_job)
            except tk.TclError: pass
            self._zoom_render_job=None
        self.render(interactive=False)

    def _render_filter_preview(self):
        self._filter_render_job=None
        self.render(interactive=True)

    def apply_image_filters(self,image,filters=None,noise_cache=None):
        filters=filters or self.image_filters
        noise_cache=self._noise_cache if noise_cache is None else noise_cache
        if filters.get("grayscale"):
            image=ImageOps.grayscale(image).convert("RGB")
        for key,enhancer in (("brightness",ImageEnhance.Brightness),("contrast",ImageEnhance.Contrast),("saturation",ImageEnhance.Color),("sharpness",ImageEnhance.Sharpness)):
            amount=float(filters.get(key,1.0))
            if amount!=1.0: image=enhancer(image).enhance(amount)
        tint=filters.get("tint"); tint_strength=float(filters.get("tint_strength",0.0))
        if tint and tint_strength>0:
            image=Image.blend(image,Image.new("RGB",image.size,tint),min(1.0,tint_strength))
        temperature=max(-100,min(100,int(filters.get("temperature",0))))
        if temperature:
            red,green,blue=image.split()
            red_gain=1.0+temperature/400.0
            blue_gain=1.0-temperature/400.0
            red=red.point([min(255,round(value*red_gain)) for value in range(256)])
            blue=blue.point([min(255,round(value*blue_gain)) for value in range(256)])
            image=Image.merge("RGB",(red,green,blue))
        noise_amount=int(filters.get("noise",0))
        if noise_amount>0:
            bucket_size=tuple(max(128,((dimension+127)//128)*128) for dimension in image.size)
            cached=noise_cache.get(bucket_size)
            if cached is None or cached[0]!=noise_amount:
                noise=Image.effect_noise(bucket_size,max(1,noise_amount*2))
                offset=128-ImageStat.Stat(noise).mean[0]
                noise=Image.eval(noise,lambda pixel:max(0,min(255,round(pixel+offset)))).convert("RGB")
                noise_cache[bucket_size]=(noise_amount,noise)
                while len(noise_cache)>2:
                    noise_cache.pop(next(iter(noise_cache)))
            else:
                noise=cached[1]
            if noise.size!=image.size:
                noise=noise.resize(image.size,Image.Resampling.BILINEAR)
            grain=ImageChops.overlay(image,noise)
            image=Image.blend(image,grain,min(0.5,noise_amount/80.0))
        return image

    def request_image_layer(self,key,source,size,filters,interactive):
        self._last_layer_request_key=key
        if not (self._image_layer_worker_running and self._active_image_layer_key==key) and not (self._pending_image_layer and self._pending_image_layer[0]==key):
            self._pending_image_layer=(key,source,size,dict(filters),bool(interactive),dict(self._noise_cache))
        if not self._image_layer_worker_running:
            self.start_image_layer_worker()
        if not self._image_layer_poll_job:
            self._image_layer_poll_job=self.after(12,self.poll_image_layer_results)

    def start_image_layer_worker(self):
        if self._image_layer_worker_running or not self._pending_image_layer: return
        request=self._pending_image_layer; self._pending_image_layer=None
        self._image_layer_worker_running=True
        self._active_image_layer_key=request[0]
        threading.Thread(target=self.compute_image_layer,args=(request,),daemon=True,name="PowerScreenImageRender").start()

    def compute_image_layer(self,request):
        key,source,size,filters,interactive,noise_cache=request
        try:
            if size==source.size:
                layer=source.copy()
            else:
                resample=Image.Resampling.BILINEAR if interactive else Image.Resampling.LANCZOS
                layer=source.resize(size,resample)
            layer=self.apply_image_filters(layer,filters,noise_cache)
            self._image_layer_results.put((key,layer,noise_cache,None))
        except Exception as error:
            self._image_layer_results.put((key,None,noise_cache,error))

    def poll_image_layer_results(self):
        self._image_layer_poll_job=None
        try:
            while True:
                key,layer,noise_cache,error=self._image_layer_results.get_nowait()
                self._image_layer_worker_running=False
                self._active_image_layer_key=None
                if layer is not None:
                    if len(self._render_layer_cache)>=3: self._render_layer_cache.popitem(last=False)
                    self._render_layer_cache[key]=layer
                    self._noise_cache.update(noise_cache)
                    while len(self._noise_cache)>2: self._noise_cache.pop(next(iter(self._noise_cache)))
                    if key==self._last_layer_request_key and getattr(self,"original",None) is not None and key[0]==id(self.original) and hasattr(self,"canvas"):
                        if self.drag is not None:
                            self._render_after_drag=True
                        else:
                            self.render(interactive=key[-1])
                if self._pending_image_layer:
                    self.start_image_layer_worker()
                    break
        except queue.Empty:
            pass
        if self._image_layer_worker_running or self._pending_image_layer or not self._image_layer_results.empty():
            self._image_layer_poll_job=self.after(12,self.poll_image_layer_results)

    def render(self, interactive=False):
        if not self.original or not hasattr(self, "canvas"): return
        cw, ch = max(200, self.canvas.winfo_width()), max(200, self.canvas.winfo_height()); ww, wh = self.workspace
        # Zoom the photo rectangle only; the output workspace, chat and overlays
        # keep their screen-space scale and position.
        scale = min(cw/ww, ch/wh)
        self.canvas.delete("all"); x, y = (cw-int(ww*scale))//2, (ch-int(wh*scale))//2; self.view_origin=(x,y); self.view_scale=scale
        self.canvas.create_rectangle(x,y,x+ww*scale,y+wh*scale,fill="#05070b",outline="")
        ix, iy, iw, ih = map(int, self.image_rect)
        target_size=(max(1,int(iw*scale)), max(1,int(ih*scale)))
        filter_key=tuple(sorted((key,repr(value)) for key,value in self.image_filters.items()))
        layer_key=(id(self.original),target_size,filter_key,bool(interactive))
        layer=self._render_layer_cache.get(layer_key)
        self._last_layer_request_key=layer_key
        if layer is None:
            self.request_image_layer(layer_key,self.original,target_size,self.image_filters,interactive)
            last_key=self._last_rendered_layer_key
            if self._last_rendered_pil_layer is not None and last_key and last_key[0]==id(self.original) and last_key[2]==filter_key:
                fallback=self._last_rendered_pil_layer
            else:
                fallback=self.original
            layer=fallback if fallback.size==target_size else fallback.resize(target_size,Image.Resampling.BILINEAR)
        else:
            self._render_layer_cache.move_to_end(layer_key)
            self._last_rendered_pil_layer=layer; self._last_rendered_layer_key=layer_key
        self._render_layer_cache_key=layer_key
        self.preview_tk=ImageTk.PhotoImage(layer)
        self.image_canvas_item=self.canvas.create_image(x+ix*scale,y+iy*scale,image=self.preview_tk,anchor="nw",tags=("photo",))
        # Cover portions of the image that fall outside the fixed workspace.
        right=x+ww*scale; bottom=y+wh*scale
        self.canvas.create_rectangle(0,0,x,ch,fill="#0b0e14",outline="",tags=("mask",))
        self.canvas.create_rectangle(right,0,cw,ch,fill="#0b0e14",outline="",tags=("mask",))
        self.canvas.create_rectangle(x,0,right,y,fill="#0b0e14",outline="",tags=("mask",))
        self.canvas.create_rectangle(x,bottom,right,ch,fill="#0b0e14",outline="",tags=("mask",))
        self.workspace_border=self.canvas.create_rectangle(x,y,right,bottom, outline="#ffffff", width=2)
        self.draw_image_controls()
        self.element_preview_photos=[]
        self._text_canvas_items={}; self._text_photo_refs={}
        self.draw_elements(x,y,scale,layer,below_chat=True)
        self.draw_chat_preview(x,y,scale)
        self.draw_elements(x,y,scale,layer,below_chat=False)
        if self.selected_element is not None:
            self.draw_element_controls(self.selected_element)
        self.size_label.config(text=f"Końcowy screenshot\n{ww} × {wh} px")

    def draw_elements(self,origin_x,origin_y,scale,rendered_layer,below_chat=False):
        draw_items=[(index,element) for index,element in enumerate(self.elements) if bool(element.get("below_chat",False))==bool(below_chat)]
        if not draw_items: return
        ix,iy,iw,ih=map(int,self.image_rect)
        blur_base=None
        if any(element.get("kind")=="blur" for _index,element in draw_items):
            ww,wh=self.workspace
            chat_key=(tuple(self.chat_lines),tuple(self.chat_pos),self.chat_font_size,self.chat_line_spacing,self.chat_font_family,self.chat_stroke,self.chat_background_enabled,self.chat_background_color,tuple(sorted(self.settings.get("colors",{}).items())))
            blur_key=(getattr(self,"_render_layer_cache_key",None),id(rendered_layer),tuple(self.workspace),tuple(self.image_rect),scale,chat_key,bool(below_chat))
            if blur_key==self._blur_base_cache_key and self._blur_base_cache is not None:
                blur_base=self._blur_base_cache
            else:
                base_size=(max(1,round(ww*scale)),max(1,round(wh*scale)))
                blur_base=Image.new("RGB",base_size,"#05070b")
                bx,by=round(ix*scale),round(iy*scale)
                blur_base.paste(rendered_layer,(bx,by))
                self.draw_chat(blur_base,scale)
                self._blur_base_cache_key=blur_key; self._blur_base_cache=blur_base
        for index,element in draw_items:
            element_tag=f"element-item-{index}"
            ex,ey,ew,eh=(float(element[k]) for k in ("x","y","w","h"))
            x1=origin_x+ex*scale; y1=origin_y+ey*scale
            x2=origin_x+(ex+ew)*scale; y2=origin_y+(ey+eh)*scale
            if element["kind"] in ("black","bar"):
                fallback="#000000" if element["kind"]=="black" else DEFAULT_ELEMENT_COLOR
                self.canvas.create_rectangle(x1,y1,x2,y2,fill=element.get("color",fallback),outline="",tags=("editor-element",element_tag))
            elif element["kind"]=="blur":
                left=max(0,ex); top=max(0,ey); right=min(self.workspace[0],ex+ew); bottom=min(self.workspace[1],ey+eh)
                if blur_base is not None and right>left and bottom>top:
                    crop_box=(max(0,round(left*scale)),max(0,round(top*scale)),min(blur_base.width,round(right*scale)),min(blur_base.height,round(bottom*scale)))
                    if crop_box[2]>crop_box[0] and crop_box[3]>crop_box[1]:
                        strength=max(0,float(element.get("strength",5)))
                        patch_key=(blur_key,crop_box,strength)
                        patch=self._blur_patch_cache.get(patch_key)
                        if patch is None:
                            patch=blur_base.crop(crop_box).filter(ImageFilter.GaussianBlur(radius=max(1,strength*scale)))
                            if len(self._blur_patch_cache)>=5: self._blur_patch_cache.popitem(last=False)
                            self._blur_patch_cache[patch_key]=patch
                        else:
                            self._blur_patch_cache.move_to_end(patch_key)
                        photo=self._blur_photo_cache.get(patch_key)
                        if photo is None:
                            photo=ImageTk.PhotoImage(patch)
                            if len(self._blur_photo_cache)>=5: self._blur_photo_cache.popitem(last=False)
                            self._blur_photo_cache[patch_key]=photo
                        else:
                            self._blur_photo_cache.move_to_end(patch_key)
                        self.element_preview_photos.append(photo)
                        self.canvas.create_image(origin_x+left*scale,origin_y+top*scale,image=photo,anchor="nw",tags=("editor-element",element_tag,f"element-blur-image-{index}"))
            elif element["kind"]=="x":
                color=element.get("color",DEFAULT_ELEMENT_COLOR); stroke=max(2,min(ew,eh)*0.10*scale)
                self.canvas.create_line(x1,y1,x2,y2,fill=color,width=stroke,capstyle="round",tags=("editor-element",element_tag))
                self.canvas.create_line(x2,y1,x1,y2,fill=color,width=stroke,capstyle="round",tags=("editor-element",element_tag))
            elif element["kind"]=="circle":
                color=element.get("color",DEFAULT_ELEMENT_COLOR); stroke=max(2,min(ew,eh)*0.07*scale)
                self.canvas.create_oval(x1,y1,x2,y2,fill="",outline=color,width=stroke,tags=("editor-element",element_tag))
            elif element["kind"]=="brush":
                overlay=render_brush_overlay(element,max(1,round(self.workspace[0]*scale)),max(1,round(self.workspace[1]*scale)),scale)
                photo=ImageTk.PhotoImage(overlay); self.element_preview_photos.append(photo)
                self.canvas.create_image(origin_x,origin_y,image=photo,anchor="nw",tags=("editor-element",element_tag,f"element-brush-image-{index}"))
            elif element["kind"]=="text":
                overlay=render_text_overlay(element,max(1,round(ew*scale)),max(1,round(eh*scale)),scale)
                photo=ImageTk.PhotoImage(overlay); self.element_preview_photos.append(photo)
                self._text_photo_refs[index]=photo
                self._text_canvas_items[index]=self.canvas.create_image(x1,y1,image=photo,anchor="nw",tags=("editor-element",element_tag,f"element-text-image-{index}"))

    def draw_element_controls(self,index):
        self.canvas.delete("element-controls")
        if index is None or not (0<=index<len(self.elements)): return
        item=self.elements[index]; ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
        ox,oy=self.view_origin; scale=self.view_scale
        x1,y1=ox+ex*scale,oy+ey*scale; x2,y2=ox+(ex+ew)*scale,oy+(ey+eh)*scale
        element_tag=f"element-item-{index}"
        control_tags=("editor-element","element-controls",f"element-controls-{index}")
        self.canvas.create_rectangle(x1,y1,x2,y2,outline="#ffffff",width=2,dash=(5,3),tags=control_tags)
        self.canvas.create_rectangle(x1,y1,x2,y2,outline="#7659d6",width=1,tags=control_tags)
        hs=6
        handles=((x1,y1),(x1+(x2-x1)/2,y1),(x2,y1),(x1,y1+(y2-y1)/2),(x2,y1+(y2-y1)/2),(x1,y2),(x1+(x2-x1)/2,y2),(x2,y2))
        for hx,hy in handles:
            self.canvas.create_oval(hx-hs,hy-hs,hx+hs,hy+hs,fill="#ffffff",outline="#7659d6",width=2,tags=control_tags)

    def update_element_controls(self,index):
        """Update existing handles during a drag without destroying/recreating canvas items."""
        if index is None or not (0<=index<len(self.elements)): return
        control_tag=f"element-controls-{index}"
        controls=self.canvas.find_withtag(control_tag)
        if len(controls)<10: return self.draw_element_controls(index)
        item=self.elements[index]; ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
        ox,oy=self.view_origin; scale=self.view_scale
        x1,y1=ox+ex*scale,oy+ey*scale; x2,y2=ox+(ex+ew)*scale,oy+(ey+eh)*scale
        for control in controls[:2]: self.canvas.coords(control,x1,y1,x2,y2)
        hs=6
        handles=((x1,y1),(x1+(x2-x1)/2,y1),(x2,y1),(x1,y1+(y2-y1)/2),(x2,y1+(y2-y1)/2),(x1,y2),(x1+(x2-x1)/2,y2),(x2,y2))
        for control,(hx,hy) in zip(controls[2:],handles): self.canvas.coords(control,hx-hs,hy-hs,hx+hs,hy+hs)

    def update_element_shape_preview(self,index):
        """Resize simple shapes directly on Tk without rebuilding the editor."""
        if index is None or not (0<=index<len(self.elements)): return
        item=self.elements[index]; ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
        ox,oy=self.view_origin; scale=self.view_scale
        x1,y1=ox+ex*scale,oy+ey*scale; x2,y2=ox+(ex+ew)*scale,oy+(ey+eh)*scale
        tag=f"element-item-{index}"; objects=self.canvas.find_withtag(tag)
        kind=item.get("kind")
        if kind in ("bar","black","circle") and objects:
            self.canvas.coords(objects[0],x1,y1,x2,y2)
        elif kind=="x" and len(objects)>=2:
            self.canvas.coords(objects[0],x1,y1,x2,y2)
            self.canvas.coords(objects[1],x2,y1,x1,y2)
        self.update_element_controls(index)

    def update_text_element_preview(self,index):
        if not (0<=index<len(self.elements)): return
        item=self.elements[index]; canvas_item=self._text_canvas_items.get(index)
        if not canvas_item: return
        scale=self.view_scale; origin_x,origin_y=self.view_origin
        width=max(1,round(item["w"]*scale)); height=max(1,round(item["h"]*scale))
        photo=ImageTk.PhotoImage(render_text_overlay(item,width,height,scale))
        self._text_photo_refs[index]=photo
        self.canvas.itemconfigure(canvas_item,image=photo,state="normal")
        self.canvas.coords(canvas_item,origin_x+item["x"]*scale,origin_y+item["y"]*scale)

    def apply_elements_to_image(self,image,below_chat=False):
        width,height=image.size
        for element in self.elements:
            if bool(element.get("below_chat",False))!=bool(below_chat): continue
            x1=max(0,min(width,int(round(element["x"]))))
            y1=max(0,min(height,int(round(element["y"]))))
            x2=max(0,min(width,int(round(element["x"]+element["w"]))))
            y2=max(0,min(height,int(round(element["y"]+element["h"]))))
            if x2<=x1 or y2<=y1: continue
            if element["kind"] in ("black","bar"):
                fallback="#000000" if element["kind"]=="black" else DEFAULT_ELEMENT_COLOR
                ImageDraw.Draw(image).rectangle((x1,y1,x2-1,y2-1),fill=element.get("color",fallback))
            elif element["kind"]=="blur":
                region=image.crop((x1,y1,x2,y2)).filter(ImageFilter.GaussianBlur(radius=max(0,float(element.get("strength",5)))))
                image.paste(region,(x1,y1))
            elif element["kind"] in ("x","circle"):
                draw=ImageDraw.Draw(image); color=element.get("color",DEFAULT_ELEMENT_COLOR)
                stroke=max(2,int(round(min(x2-x1,y2-y1)*(0.10 if element["kind"]=="x" else 0.07))))
                if element["kind"]=="x":
                    draw.line((x1,y1,x2-1,y2-1),fill=color,width=stroke)
                    draw.line((x2-1,y1,x1,y2-1),fill=color,width=stroke)
                else:
                    draw.ellipse((x1+stroke//2,y1+stroke//2,x2-1-stroke//2,y2-1-stroke//2),outline=color,width=stroke)
            elif element["kind"]=="brush":
                overlay=render_brush_overlay(element,width,height,1.0)
                image.paste(overlay,(0,0),overlay)
            elif element["kind"]=="text":
                overlay=render_text_overlay(element,x2-x1,y2-y1,1.0)
                image.paste(overlay,(x1,y1),overlay)

    def draw_image_controls(self):
        self.canvas.delete("image-controls")
        x,y=self.view_origin; scale=self.view_scale; ix,iy,iw,ih=self.image_rect
        rx,ry,rw,rh=x+ix*scale,y+iy*scale,iw*scale,ih*scale
        self.canvas.create_rectangle(rx,ry,rx+rw,ry+rh,outline="#ffffff",width=2,dash=(5,3),tags=("image-controls",))
        hs=7
        for hx,hy in [(rx,ry),(rx+rw/2,ry),(rx+rw,ry),(rx,ry+rh/2),(rx+rw,ry+rh/2),(rx,ry+rh),(rx+rw/2,ry+rh),(rx+rw,ry+rh)]:
            self.canvas.create_oval(hx-hs,hy-hs,hx+hs,hy+hs,fill="#ffffff",outline="#7659d6",width=2,tags=("image-controls",))

    def draw_chat_preview(self, origin_x, origin_y, scale):
        if getattr(self, "chat_preview_item", None): self.canvas.delete(self.chat_preview_item)
        if not self.chat_lines: return
        key=(tuple(self.chat_lines),tuple(self.chat_pos),tuple(self.workspace),self.chat_font_size,self.chat_line_spacing,self.chat_font_family,self.chat_stroke,self.chat_background_enabled,self.chat_background_color,scale)
        cached=getattr(self,"_chat_preview_cache",None)
        if cached and cached[0]==key:
            self.chat_preview_photo=cached[1]; self.chat_preview_offset=cached[2]; self.chat_bbox=cached[3]
            self.chat_preview_item=self.canvas.create_image(origin_x+self.chat_pos[0]*scale+self.chat_preview_offset[0],origin_y+self.chat_pos[1]*scale+self.chat_preview_offset[1],image=self.chat_preview_photo,anchor="nw")
            return
        ww,wh=self.workspace; aa=4
        fs,f,wrapped_rows,line_h=self.fit_chat_layout(ww,wh,aa)
        # Render only the chat's tight bounding area. Allocating a transparent
        # 4x copy of the entire screenshot on each settings toggle was costly
        # for large workspaces and made switching the background feel stuck.
        padding=8*aa
        row_widths=[sum(self._text_measure_draw.textlength(value,font=f) for value,_color in spans) for spans in wrapped_rows]
        layer_width=max(1,int(max(row_widths,default=1))+padding*2)
        layer_height=max(1,len(wrapped_rows)*line_h+padding*2)
        layer=Image.new("RGBA",(layer_width,layer_height),(0,0,0,0)); d=ImageDraw.Draw(layer)
        x=padding; y=padding
        for row,spans in enumerate(wrapped_rows):
            xx=x; yy=y+row*line_h
            for value,color in spans:
                sw=round(1.25*aa) if self.chat_stroke else 0
                d.text((xx,yy),value,font=f,fill=color,stroke_width=sw,stroke_fill="#08090c")
                xx+=int(d.textlength(value,font=f))
        bounds=layer.getbbox()
        if not bounds: return
        left,top,right,bottom=bounds
        layer=layer.crop(bounds)
        if self.chat_background_enabled:
            chat_layer=Image.new("RGBA",layer.size,self.chat_background_color)
            chat_layer.alpha_composite(layer)
            layer=chat_layer
        display=layer.resize((max(1,int(layer.width/aa*scale)),max(1,int(layer.height/aa*scale))),Image.Resampling.LANCZOS)
        display.putalpha(display.getchannel("A").filter(ImageFilter.UnsharpMask(radius=0.45,percent=135,threshold=2)))
        self.chat_preview_photo=ImageTk.PhotoImage(display)
        # The alpha bbox is measured from the workspace origin, while canvas
        # positioning also adds chat_pos. Store only the glyph offset here.
        glyph_offset_x=left/aa-padding/aa
        glyph_offset_y=top/aa-padding/aa
        self.chat_preview_offset=(glyph_offset_x*scale,glyph_offset_y*scale)
        self.chat_preview_item=self.canvas.create_image(origin_x+self.chat_pos[0]*scale+self.chat_preview_offset[0],origin_y+self.chat_pos[1]*scale+self.chat_preview_offset[1],image=self.chat_preview_photo,anchor="nw")
        self.chat_bbox=(self.chat_pos[0]+glyph_offset_x,self.chat_pos[1]+glyph_offset_y,max(1,(right-left)/aa),max(1,(bottom-top)/aa))
        self._chat_preview_cache=(key,self.chat_preview_photo,self.chat_preview_offset,self.chat_bbox)

    def draw_chat(self, img, scale=1.0):
        if not self.chat_lines: return
        # Render at 4x resolution then downsample for smooth, high quality glyph edges.
        aa=4
        overlay=Image.new("RGBA", (img.width*aa, img.height*aa), (0,0,0,0))
        d=ImageDraw.Draw(overlay)
        logical_width=max(1,int(img.width/max(scale,0.01))); logical_height=max(1,int(img.height/max(scale,0.01)))
        fs,f,wrapped_rows,line_h=self.fit_chat_layout(logical_width,logical_height,aa)
        if scale != 1.0:
            fs=max(1,round(fs*scale)); f=font(fs*aa,family=self.chat_font_family)
        x=int(self.chat_pos[0]*scale); y=int(self.chat_pos[1]*scale)
        for i,spans in enumerate(wrapped_rows):
            yy=y+round(i*(line_h/aa)*scale); xx=x
            for text, color in spans:
                sw=max(1,round(1.25*scale*aa)) if self.chat_stroke else 0
                d.text((xx*aa,yy*aa), text, font=f, fill=color, stroke_width=sw, stroke_fill="#08090c")
                xx += d.textlength(text, font=f)/aa
        text_bounds=overlay.getchannel("A").getbbox()
        if self.chat_background_enabled and text_bounds:
            left,top,right,bottom=text_bounds
            background_box=(max(0,int(left/aa)),max(0,int(top/aa)),min(img.width,int((right+aa-1)/aa)),min(img.height,int((bottom+aa-1)/aa)))
            if background_box[2]>background_box[0] and background_box[3]>background_box[1]:
                ImageDraw.Draw(img).rectangle((background_box[0],background_box[1],background_box[2]-1,background_box[3]-1),fill=self.chat_background_color)
        overlay=overlay.resize(img.size, Image.Resampling.LANCZOS)
        overlay.putalpha(overlay.getchannel("A").filter(ImageFilter.UnsharpMask(radius=0.45,percent=135,threshold=2)))
        img.paste(Image.alpha_composite(img.convert("RGBA"), overlay).convert("RGB"))
        self.chat_bbox = (self.chat_pos[0], self.chat_pos[1], max(120, int(xx/scale-self.chat_pos[0])), max(line_h/aa, len(wrapped_rows)*line_h/aa))

    def fit_chat_layout(self,width,height,aa=4):
        """Keep the configured chat size fixed and wrap lines to the workspace width."""
        colors=tuple(sorted(self.settings.get("colors",{}).items()))
        key=(tuple(self.chat_lines),int(width),int(self.chat_pos[0]),self.chat_font_size,self.chat_line_spacing,self.chat_font_family,colors,aa)
        cached=self._chat_layout_cache.get(key)
        if cached is not None:
            self._chat_layout_cache.move_to_end(key)
            return cached
        origin_x=max(0,int(self.chat_pos[0])); origin_y=max(0,int(self.chat_pos[1]))
        available_width=max(1,int(width)-origin_x-7)
        fs=max(1,int(self.chat_font_size))
        f=font(fs*aa,family=self.chat_font_family)
        max_width=available_width*aa
        rows=[]
        for line in self.chat_lines:
            rows.extend(self.wrap_chat_spans(self.parse_line(line),f,max_width))
        line_height=max(1,round((fs*1.25+self.chat_line_spacing)*aa))
        result=(fs,f,rows,line_height)
        if len(self._chat_layout_cache)>=4: self._chat_layout_cache.popitem(last=False)
        self._chat_layout_cache[key]=result
        return result

    def wrap_chat_spans(self, spans, font_obj, max_width):
        """Wrap styled text without dropping characters or changing its colors."""
        rows=[]; current=[]; current_width=0.0; continuation=False
        measure=self._text_measure_draw.textlength
        source_line="".join(text for text,_color in spans)
        star_line=source_line.lstrip().startswith("*")

        def append(text, color):
            nonlocal current_width, continuation
            if not text:
                return
            if continuation and not current:
                indent="" if color.lower()==self.settings["colors"]["normal"].lower() else ("   " if star_line else " ")
                if indent:
                    current.append((indent,color))
                    current_width += measure(indent,font=font_obj)
                continuation=False
            if current and current[-1][1] == color:
                current[-1] = (current[-1][0] + text, color)
            else:
                current.append((text, color))
            current_width += measure(text,font=font_obj)

        def flush():
            nonlocal current, current_width, continuation
            rows.append(current)
            current=[]; current_width=0.0
            continuation=True

        for text, color in spans:
            for token_match in re.finditer(r"\s+|\S+", text):
                token=token_match.group(0)
                token_width=measure(token,font=font_obj)
                if token.isspace():
                    # Keep whitespace with the preceding text; it is retained
                    # even when a wrap happens immediately after it.
                    append(token,color)
                    continue
                if current and current_width + token_width > max_width:
                    flush()
                if token_width <= max_width:
                    append(token,color)
                    continue
                # A single unbroken word can exceed the whole workspace.
                # Split it by measured character widths rather than clipping it.
                for char in token:
                    char_width=measure(char,font=font_obj)
                    if current and current_width + char_width > max_width:
                        flush()
                    append(char,color)
        if current or not rows:
            flush()
        return rows

    def parse_line(self, line):
        c=self.settings["colors"]
        if re.search(r"(?:\[Telefon\]|\((?:do telefonu|przez telefon)\))", line, re.IGNORECASE): return [(line, c["phone"])]
        if re.match(r"^\s*\*\s*.*?\(\(", line): return [(line, c["do"])]
        if re.match(r"^\s*\*\s*[^.(].*", line): return [(line, c["me"])]
        parts=[]; pos=0
        for m in re.finditer(r"\*[^*]+\*", line):
            if m.start()>pos: parts.append((line[pos:m.start()], c["normal"]))
            parts.append((m.group(0), c["me"])); pos=m.end()
        if pos<len(line): parts.append((line[pos:], c["normal"]))
        return parts or [(line,c["normal"])]

    def element_drag_action(self,index,px,py):
        item=self.elements[index]
        ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
        scale=max(self.view_scale,0.01)
        if item.get("kind") in ("blur","bar","black","text"):
            # Treat the whole blur/bar plus a small grab margin as a move target.
            # Resize starts only in a separate outer ring, never from its body.
            move_margin=4/scale
            if ex-move_margin<=px<=ex+ew+move_margin and ey-move_margin<=py<=ey+eh+move_margin:
                return "move",(False,False,False,False),"fleur"
            resize_margin=14/scale
            near_l=ex-resize_margin<=px<ex-move_margin
            near_r=ex+ew+move_margin<px<=ex+ew+resize_margin
            near_t=ey-resize_margin<=py<ey-move_margin
            near_b=ey+eh+move_margin<py<=ey+eh+resize_margin
            if not (near_l or near_r or near_t or near_b):
                return "move",(False,False,False,False),"fleur"
            if (near_l or near_r) and (near_t or near_b):
                cursor="size_ne_sw" if (near_l==near_t) else "size_nw_se"
            elif near_l or near_r:
                cursor="sb_h_double_arrow"
            else:
                cursor="sb_v_double_arrow"
            return "resize",(near_l,near_r,near_t,near_b),cursor

        edge=8/scale
        near_l,near_r=abs(px-ex)<=edge,abs(px-(ex+ew))<=edge
        near_t,near_b=abs(py-ey)<=edge,abs(py-(ey+eh))<=edge
        if near_l and near_r:
            near_l=abs(px-ex)<=abs(px-(ex+ew)); near_r=not near_l
        if near_t and near_b:
            near_t=abs(py-ey)<=abs(py-(ey+eh)); near_b=not near_t
        if not (near_l or near_r or near_t or near_b):
            return "move",(False,False,False,False),"fleur"
        if (near_l or near_r) and (near_t or near_b):
            cursor="size_ne_sw" if (near_l==near_t) else "size_nw_se"
        elif near_l or near_r:
            cursor="sb_h_double_arrow"
        else:
            cursor="sb_v_double_arrow"
        return "resize",(near_l,near_r,near_t,near_b),cursor

    def update_canvas_cursor(self,e):
        if not hasattr(self,"view_origin") or getattr(self,"drag",None): return
        ox,oy=self.view_origin; scale=max(self.view_scale,0.01)
        px=(e.x-ox)/scale; py=(e.y-oy)/scale
        cursor="arrow"
        for index in range(len(self.elements)-1,-1,-1):
            item=self.elements[index]
            if item.get("kind")=="brush" and index==getattr(self,"brush_active_index",None): continue
            ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
            padding=(14 if item.get("kind") in ("blur","bar","black","text") else 8)/scale
            if ex-padding<=px<=ex+ew+padding and ey-padding<=py<=ey+eh+padding:
                cursor=self.element_drag_action(index,px,py)[2]
                break
        try: self.canvas.configure(cursor=cursor)
        except tk.TclError: self.canvas.configure(cursor="sizing")

    def stop_brush(self,event=None):
        had_brush_drag=bool(self.drag and self.drag[0]=="brush")
        if had_brush_drag:
            index=self.drag[1]
            if 0<=index<len(self.elements): self.update_brush_bounds(self.elements[index])
        self.canvas.delete("brush-live")
        self.brush_active_index=None
        self.brush_stroke=None
        self.drag=None
        if had_brush_drag: self.render(interactive=False)
        self.canvas.configure(cursor="arrow")
        return "break"

    def stop_brush_on_ui_click(self,event):
        """Leave brush mode whenever the user clicks an editor control."""
        if getattr(self,"brush_active_index",None) is None or event.widget is self.canvas: return
        self.stop_brush()

    def show_element_context_menu(self,event):
        """Show copy/delete actions for the element under the pointer."""
        if not hasattr(self,"view_origin"): return "break"
        ox,oy=self.view_origin; scale=max(self.view_scale,0.01)
        px=(event.x-ox)/scale; py=(event.y-oy)/scale
        hit=None
        for index in range(len(self.elements)-1,-1,-1):
            item=self.elements[index]; ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
            padding=(14 if item.get("kind") in ("blur","bar","black","text") else 8)/scale
            if ex-padding<=px<=ex+ew+padding and ey-padding<=py<=ey+eh+padding:
                hit=index; break
        if hit is None: return "break"
        self.stop_brush()
        self.selected_element=hit
        self.update_element_color_button()
        if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="normal",fg="#f6f3fb")
        self.render(interactive=True)
        menu=tk.Menu(self,tearoff=0,bg="#151b27",fg="#d9deea",activebackground="#7659d6",activeforeground="#ffffff",relief="flat",bd=1,font=("Segoe UI",9))
        menu.add_command(label="Skopiuj",command=lambda index=hit:self.copy_element_to_clipboard(index))
        menu.add_command(label="Usuń",command=self.remove_selected_element)
        try: menu.tk_popup(event.x_root,event.y_root)
        finally: menu.grab_release()
        return "break"

    def draw_brush_live_segment(self,first,second):
        """Draw the current brush segment directly on Tk for a fluid preview."""
        if not hasattr(self,"view_origin"): return
        index=getattr(self,"brush_active_index",None)
        if index is None or not (0<=index<len(self.elements)): return
        element=self.elements[index]; scale=max(self.view_scale,0.01); ox,oy=self.view_origin
        x1,y1=ox+first[0]*scale,oy+first[1]*scale; x2,y2=ox+second[0]*scale,oy+second[1]*scale
        width=max(1,float(element.get("thickness",12))*scale)
        color=element.get("color",DEFAULT_ELEMENT_COLOR)
        if first==second:
            radius=width/2
            self.canvas.create_oval(x1-radius,y1-radius,x1+radius,y1+radius,fill=color,outline=color,tags=("brush-live",))
        else:
            self.canvas.create_line(x1,y1,x2,y2,fill=color,width=width,capstyle="round",smooth=True,tags=("brush-live",))
        if element.get("below_chat") and getattr(self,"chat_preview_item",None):
            self.canvas.tag_lower("brush-live",self.chat_preview_item)

    def begin_crop(self, e):
        if not hasattr(self,"view_origin"): return
        self.canvas.focus_set()
        ox,oy=self.view_origin; px=(e.x-ox)/self.view_scale; py=(e.y-oy)/self.view_scale
        ww,wh=self.workspace
        # Keep the selected brush active for subsequent strokes.  A full
        # render after the previous stroke can clear the visual selection,
        # but it must not disable drawing with the same brush.
        if self.brush_active_index is None and self.selected_element is not None and 0<=self.selected_element<len(self.elements) and self.elements[self.selected_element].get("kind")=="brush":
            self.brush_active_index=self.selected_element
        self.canvas.delete("brush-live")
        element_index=None
        for index in range(len(self.elements)-1,-1,-1):
            item=self.elements[index]; ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
            if item.get("kind")=="brush" and index==getattr(self,"brush_active_index",None): continue
            pixel_scale=max(self.view_scale,0.01)
            edge=(14 if item.get("kind") in ("blur","bar","black","text") else 8)/pixel_scale
            if ex-edge<=px<=ex+ew+edge and ey-edge<=py<=ey+eh+edge:
                element_index=index; break
        if element_index is not None:
            item=self.elements[element_index]; ex,ey,ew,eh=(float(item[k]) for k in ("x","y","w","h"))
            action,edges,cursor=self.element_drag_action(element_index,px,py)
            near_l,near_r,near_t,near_b=edges
            self.canvas.delete("element-controls")
            self.selected_element=element_index
            if item.get("kind")!="brush": self.brush_active_index=None
            self.update_element_color_button()
            if item.get("kind")=="blur":
                strength=max(0,min(10,int(round(item.get("strength",5)))))
                self.blur_strength=strength; self.blur_strength_var.set(strength)
                self.blur_strength_value_label.config(text=f"{strength} px")
            if action=="resize":
                self.drag=("element-resize",element_index,near_l,near_r,near_t,near_b,(ex,ey,ew,eh),item.get("font_size",0))
            else:
                self.drag=("element-move",element_index,px-ex,py-ey)
            self.canvas.configure(cursor=cursor)
            if item.get("kind")=="blur":
                image_tag=f"element-blur-image-{element_index}" if item.get("kind")=="blur" else f"element-text-image-{element_index}"
                self.canvas.itemconfigure(image_tag,state="hidden")
            if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="normal",fg="#f6f3fb")
            self.draw_element_controls(element_index)
            return
        if self.selected_element is not None:
            self.canvas.delete("element-controls")
            self.selected_element=None
            if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="disabled",fg="#8792a6")
            self.update_element_color_button()
        brush_index=getattr(self,"brush_active_index",None)
        if brush_index is not None and 0<=brush_index<len(self.elements) and self.elements[brush_index].get("kind")=="brush":
            if 0<=px<=self.workspace[0] and 0<=py<=self.workspace[1]:
                point=(max(0,min(self.workspace[0],px)),max(0,min(self.workspace[1],py)))
                stroke=[point]
                self.elements[brush_index].setdefault("strokes",[]).append(stroke)
                self.selected_element=brush_index
                if hasattr(self,"remove_element_button"): self.remove_element_button.config(state="normal",fg="#f6f3fb")
                self.brush_stroke=stroke
                self.drag=("brush",brush_index)
                self.draw_brush_live_segment(point,point)
                return
        x,y,w,h=self.image_rect
        bx, by, bw, bh = getattr(self, "chat_bbox", (-1,-1,0,0))
        if self.chat_unlocked.get() and bx <= px <= bx+bw and by <= py <= by+bh:
            self.drag=("chat",px-self.chat_pos[0],py-self.chat_pos[1]); return
        # Hit-test every side and corner, not only the bottom-right corner.
        edge = 24 / max(self.view_scale, 0.01)
        left, right, top, bottom = x, x+w, y, y+h
        near_l, near_r = abs(px-left) <= edge, abs(px-right) <= edge
        near_t, near_b = abs(py-top) <= edge, abs(py-bottom) <= edge
        if near_l or near_r or near_t or near_b:
            self.drag=("resize",px,py,near_l,near_r,near_t,near_b, self.image_rect.copy()); return
        if x <= px <= x+w and y <= py <= y+h:
            self.drag=("move",px-x,py-y); return

    def move_crop(self,e):
        if not self.drag: return
        ox,oy=self.view_origin; px=(e.x-ox)/self.view_scale; py=(e.y-oy)/self.view_scale
        if self.drag[0]=="brush":
            _,index=self.drag
            if self.brush_stroke is not None:
                point=(max(0,min(self.workspace[0],px)),max(0,min(self.workspace[1],py)))
                if not self.brush_stroke or abs(point[0]-self.brush_stroke[-1][0])+abs(point[1]-self.brush_stroke[-1][1])>=0.5:
                    previous=self.brush_stroke[-1]
                    self.brush_stroke.append(point)
                    self.draw_brush_live_segment(previous,point)
        elif self.drag[0]=="element-move":
            _,index,dx,dy=self.drag
            item=self.elements[index]; ww,wh=self.workspace
            edge_x=min(1,max(0,(ww-item["w"])/2)); edge_y=min(1,max(0,(wh-item["h"])/2))
            max_x=max(edge_x,ww-item["w"]-edge_x); max_y=max(edge_y,wh-item["h"]-edge_y)
            new_x=max(edge_x,min(max_x,px-dx)); new_y=max(edge_y,min(max_y,py-dy))
            if self.element_overlaps_chat(new_x,new_y,item["w"],item["h"],below_chat=bool(item.get("below_chat",False))):
                position=self.find_element_position(item["w"],item["h"],(new_x,new_y))
                if position is None: return
                new_x,new_y=position
            old_x,old_y=item["x"],item["y"]
            item["x"]=new_x; item["y"]=new_y
            controls_only=item.get("kind")=="blur"
            move_tag=f"element-controls-{index}" if controls_only else f"element-item-{index}"
            self.canvas.move(move_tag,(new_x-old_x)*self.view_scale,(new_y-old_y)*self.view_scale)
        elif self.drag[0]=="element-resize":
            _,index,nl,nr,nt,nb,start,initial_font_size=self.drag
            x0,y0,w0,h0=start; ww,wh=self.workspace
            edge_x=min(1,max(0,(ww-w0)/2)); edge_y=min(1,max(0,(wh-h0)/2))
            x1,y1,x2,y2=x0,y0,x0+w0,y0+h0
            item=self.elements[index]
            minimum=1 if item.get("kind")=="blur" else 24
            if item.get("kind") in ("circle","x","text"):
                ratio=1.0 if item["kind"]=="circle" else max(0.01,w0/max(1,h0))
                if (nl or nr) and (nt or nb):
                    sx=-1 if nl else 1; sy=-1 if nt else 1
                    ax=x0+w0 if nl else x0; ay=y0+h0 if nt else y0
                    wanted_w=max(minimum,sx*(px-ax)); wanted_h=max(minimum,sy*(py-ay))
                    max_w=ax-edge_x if sx<0 else (ww-edge_x)-ax; max_h=ay-edge_y if sy<0 else (wh-edge_y)-ay
                    new_w=min(max(wanted_w,wanted_h*ratio),max_w,max_h*ratio); new_h=new_w/ratio
                    x1=ax-new_w if sx<0 else ax; x2=x1+new_w
                    y1=ay-new_h if sy<0 else ay; y2=y1+new_h
                elif nl or nr:
                    sx=-1 if nl else 1; ax=x0+w0 if nl else x0; cy=y0+h0/2
                    max_h=max(0,2*min(cy-edge_y,(wh-edge_y)-cy)); new_w=min(max(minimum,sx*(px-ax)),max_h*ratio)
                    new_h=new_w/ratio; x1=ax-new_w if sx<0 else ax; x2=x1+new_w; y1=cy-new_h/2; y2=cy+new_h/2
                else:
                    sy=-1 if nt else 1; ay=y0+h0 if nt else y0; cx=x0+w0/2
                    max_w=max(0,2*min(cx-edge_x,(ww-edge_x)-cx)); new_h=min(max(minimum,sy*(py-ay)),max_w/ratio)
                    new_w=new_h*ratio; y1=ay-new_h if sy<0 else ay; y2=y1+new_h
                    x1=cx-new_w/2; x2=cx+new_w/2
            else:
                if nl: x1=max(edge_x,min(px,x2-minimum))
                if nr: x2=min(ww-edge_x,max(x1+minimum,px))
                if nt: y1=max(edge_y,min(py,y2-minimum))
                if nb: y2=min(wh-edge_y,max(y1+minimum,py))
            if self.element_overlaps_chat(x1,y1,x2-x1,y2-y1,below_chat=bool(item.get("below_chat",False))): return
            item.update(x=x1,y=y1,w=x2-x1,h=y2-y1)
            if item.get("kind")=="text":
                item["font_size"]=max(1,int(round(initial_font_size*(item["h"]/max(1,h0)))))
                self.update_element_controls(index)
                self.update_text_element_preview(index)
            elif item.get("kind")=="blur":
                self.update_element_controls(index)
                self.schedule_live_render()
            else:
                self.update_element_shape_preview(index)
        elif self.drag[0]=="resize":
            _, sx, sy, nl, nr, nt, nb, start = self.drag
            x0,y0,w0,h0 = start; min_size=80
            if nl:
                nx=min(px,x0+w0-min_size); self.image_rect[0]=nx; self.image_rect[2]=x0+w0-nx
            if nr: self.image_rect[2]=max(min_size,px-x0)
            if nt:
                ny=min(py,y0+h0-min_size); self.image_rect[1]=ny; self.image_rect[3]=y0+h0-ny
            if nb: self.image_rect[3]=max(min_size,py-y0)
            self.schedule_live_render()
        elif self.drag[0]=="move":
            x0,y0,w,h=self.image_rect; self.image_rect=[px-self.drag[1],py-self.drag[2],w,h]
            ox,oy=self.view_origin; scale=self.view_scale
            self.canvas.coords(self.image_canvas_item,ox+self.image_rect[0]*scale,oy+self.image_rect[1]*scale)
            self.draw_image_controls()
        elif self.drag[0]=="chat":
            scale=max(self.view_scale,0.01); gap=7*scale
            item_box=self.canvas.bbox(self.chat_preview_item)
            if not item_box: return
            left=self.view_origin[0]+gap; top=self.view_origin[1]+gap
            right=self.view_origin[0]+(self.workspace[0]*scale)-gap
            bottom=self.view_origin[1]+(self.workspace[1]*scale)-gap
            desired_x=(px-self.drag[1]-self.chat_pos[0])*scale
            desired_y=(py-self.drag[2]-self.chat_pos[1])*scale
            dx=max(left-item_box[0],min(right-item_box[2],desired_x))
            dy=max(top-item_box[1],min(bottom-item_box[3],desired_y))
            if not self.elements_over_chat.get() and self.elements:
                bx,by,bw,bh=getattr(self,"chat_bbox",(self.chat_pos[0],self.chat_pos[1],item_box[2]-item_box[0],item_box[3]-item_box[1]))
                chat_x=self.chat_pos[0]+dx/scale+(bx-self.chat_pos[0])
                chat_y=self.chat_pos[1]+dy/scale+(by-self.chat_pos[1])
                for element in self.elements:
                    ex,ey,ew,eh=(element[k] for k in ("x","y","w","h"))
                    if chat_x < ex+ew+3 and chat_x+bw > ex-3 and chat_y < ey+eh+3 and chat_y+bh > ey-3:
                        return
            self.canvas.move(self.chat_preview_item,dx,dy)
            self.chat_pos[0]+=dx/scale; self.chat_pos[1]+=dy/scale
    def end_crop(self,e):
        drag=self.drag; self.drag=None
        self.brush_stroke=None
        if drag and drag[0]=="brush":
            index=drag[1]
            if 0<=index<len(self.elements): self.update_brush_bounds(self.elements[index])
            self.canvas.delete("brush-live")
        if self._live_render_job:
            try: self.after_cancel(self._live_render_job)
            except tk.TclError: pass
            self._live_render_job=None
        refresh=(drag and drag[0] in ("brush","element-move","element-resize","resize","move")) or self._render_after_drag
        self._render_after_drag=False
        if refresh:
            self.render(interactive=False)
        self.update_canvas_cursor(e)

    def remove_chat(self): self.chat_lines=[]; self.render()

    def change_chat_size(self, value):
        self.chat_font_size = max(5, min(15, int(float(value))))
        self.settings["chat_size"] = self.chat_font_size
        save_settings(self.settings)
        self.schedule_editor_render()

    def open_chat_settings(self):
        bg="#0d1119"; panel="#151b27"; field="#0e131d"; white="#f5f6fb"; muted="#929db2"; purple="#7659d6"
        win=tk.Toplevel(self); win.title("Wygląd chatloga · PowerScreen"); win.geometry("620x850"); win.minsize(590,810); win.resizable(False,False); win.configure(bg=bg); win.transient(self)
        outer=tk.Frame(win,bg=bg); outer.pack(fill="both",expand=True)

        header=tk.Frame(outer,bg=bg); header.pack(fill="x",padx=25,pady=(20,15))
        mark=tk.Frame(header,bg=purple,width=44,height=44); mark.pack(side="left"); mark.pack_propagate(False)
        tk.Label(mark,text="Aa",bg=purple,fg="white",font=("Segoe UI",15,"bold")).pack(expand=True)
        heading=tk.Frame(header,bg=bg); heading.pack(side="left",padx=(13,0))
        tk.Label(heading,text="Wygląd chatloga",bg=bg,fg=white,font=("Segoe UI",16,"bold")).pack(anchor="w")
        tk.Label(heading,text="Ustaw wygląd tekstu wyświetlanego na screenie.",bg=bg,fg=muted,font=("Segoe UI",9)).pack(anchor="w",pady=(3,0))
        tk.Frame(outer,bg="#252d3b",height=1).pack(fill="x",padx=25)

        content_shell=tk.Frame(outer,bg=bg); content_shell.pack(fill="both",expand=True,padx=25,pady=(10,7))
        content_canvas=tk.Canvas(content_shell,bg=bg,highlightthickness=0,bd=0)
        content_scroll=ttk.Scrollbar(content_shell,orient="vertical",command=content_canvas.yview,style="Dark.Vertical.TScrollbar")
        content_canvas.configure(yscrollcommand=content_scroll.set)
        content_canvas.pack(side="left",fill="both",expand=True)
        content_scroll.pack(side="right",fill="y",padx=(7,0))
        content=tk.Frame(content_canvas,bg=bg)
        content_window=content_canvas.create_window((0,0),window=content,anchor="nw")
        content.bind("<Configure>",lambda _e:content_canvas.configure(scrollregion=content_canvas.bbox("all")))
        content_canvas.bind("<Configure>",lambda e:content_canvas.itemconfigure(content_window,width=e.width))
        wheel_tag="PowerScreenChatSettingsWheel"
        def scroll_chat_settings(event):
            delta=int(-event.delta/120)
            if delta==0: delta=-1 if event.delta>0 else 1
            content_canvas.yview_scroll(delta,"units")
            return "break"
        win.bind_class(wheel_tag,"<MouseWheel>",scroll_chat_settings)
        def enable_wheel(widget):
            try: widget.bindtags((wheel_tag,)+widget.bindtags())
            except tk.TclError: pass
            for child in widget.winfo_children(): enable_wheel(child)
        def card(title,subtitle=None):
            shell=tk.Frame(content,bg="#283246",padx=1,pady=1); shell.pack(fill="x",pady=(0,10))
            body=tk.Frame(shell,bg=panel,padx=15,pady=8); body.pack(fill="x")
            tk.Label(body,text=title,bg=panel,fg=white,font=("Segoe UI",9,"bold")).pack(anchor="w")
            if subtitle:
                tk.Label(body,text=subtitle,bg=panel,fg=muted,font=("Segoe UI",8)).pack(anchor="w",pady=(3,8))
            return body

        family_var=tk.StringVar(value=self.chat_font_family)
        size_var=tk.IntVar(value=self.chat_font_size)
        stroke_var=tk.BooleanVar(value=self.chat_stroke)
        typography=card("CZCIONKA","Wybierz krój używany w chatlogu i eksporcie.")
        font_field=tk.Frame(typography,bg="#30394b",padx=1,pady=1)
        font_field.pack(fill="x")
        font_field_inner=tk.Frame(font_field,bg=field)
        font_field_inner.pack(fill="x")
        font_name=tk.Label(font_field_inner,textvariable=family_var,bg=field,fg=white,font=("Segoe UI",10,"bold"),anchor="w",padx=12,pady=9)
        font_name.pack(side="left",fill="x",expand=True)
        font_arrow=tk.Label(font_field_inner,text="⌄",bg="#202938",fg="#bcb0ed",font=("Segoe UI",13,"bold"),width=4,pady=5,cursor="hand2")
        font_arrow.pack(side="right",fill="y",padx=3,pady=3)
        font_menu=tk.Menu(win,tearoff=0,bg="#151b27",fg="#d9deea",activebackground=purple,activeforeground="#ffffff",disabledforeground="#69758b",relief="flat",bd=1,borderwidth=1,activeborderwidth=0,font=("Segoe UI",10),selectcolor="#bcb0ed")

        def choose_font(name):
            family_var.set(name)
            set_family()
            for menu_index,value in enumerate(("Arial","Calibri","Tahoma","Verdana")):
                font_menu.entryconfigure(menu_index,label=("✓   " if value==name else "     ")+value)

        for name in ("Arial","Calibri","Tahoma","Verdana"):
            font_menu.add_command(label=("✓   " if name==self.chat_font_family else "     ")+name,command=lambda value=name:choose_font(value))

        def show_font_menu(_event=None):
            try:
                font_menu.tk_popup(font_field.winfo_rootx(),font_field.winfo_rooty()+font_field.winfo_height())
            finally:
                font_menu.grab_release()

        for widget in (font_field,font_field_inner,font_name,font_arrow):
            widget.bind("<Button-1>",show_font_menu)

        size_card=card("ROZMIAR TEKSTU","Rozmiar pozostaje stały. Długie linie zawijają się w obrębie kadru.")
        size_top=tk.Frame(size_card,bg=panel); size_top.pack(fill="x")
        tk.Label(size_top,text="Rozmiar bazowy",bg=panel,fg=muted,font=("Segoe UI",8,"bold")).pack(side="left")
        size_badge=tk.Label(size_top,text=f"{self.chat_font_size} px",bg="#252e3d",fg="#d8ceff",font=("Segoe UI",10,"bold"),padx=10,pady=4); size_badge.pack(side="right")
        def set_size(value):
            self.chat_font_size=max(5,min(15,int(float(value))))
            size_badge.config(text=f"{self.chat_font_size} px")
            self.settings["chat_size"]=self.chat_font_size; save_settings(self.settings)
            self.schedule_editor_render()
        slider=tk.Scale(size_card,from_=5,to=15,orient="horizontal",variable=size_var,showvalue=False,resolution=1,length=500,bg=panel,fg=white,troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=20,width=14,command=set_size)
        slider.pack(fill="x",pady=(8,0))
        tk.Frame(size_card,bg=panel).pack(fill="x")
        ticks=tk.Frame(size_card,bg=panel); ticks.pack(fill="x")
        tk.Label(ticks,text="5 px",bg=panel,fg="#77849a",font=("Segoe UI",8)).pack(side="left")
        tk.Label(ticks,text="15 px",bg=panel,fg="#77849a",font=("Segoe UI",8)).pack(side="right")

        spacing_card=card("ODSTĘP MIĘDZY WIERSZAMI","Ustaw dodatkową przerwę między liniami chatlogu.")
        spacing_top=tk.Frame(spacing_card,bg=panel); spacing_top.pack(fill="x")
        tk.Label(spacing_top,text="Dodatkowy odstęp",bg=panel,fg=muted,font=("Segoe UI",8,"bold")).pack(side="left")
        spacing_badge=tk.Label(spacing_top,text=f"{self.chat_line_spacing} px",bg="#252e3d",fg="#d8ceff",font=("Segoe UI",10,"bold"),padx=10,pady=4); spacing_badge.pack(side="right")
        spacing_var=tk.IntVar(value=self.chat_line_spacing)
        def set_line_spacing(value):
            self.chat_line_spacing=max(0,min(8,int(float(value))))
            spacing_badge.config(text=f"{self.chat_line_spacing} px")
            self.settings["chat_line_spacing"]=self.chat_line_spacing; save_settings(self.settings)
            self.schedule_editor_render()
        spacing_slider=tk.Scale(spacing_card,from_=0,to=8,orient="horizontal",variable=spacing_var,showvalue=False,resolution=1,length=500,bg=panel,fg=white,troughcolor="#30394b",activebackground="#927bed",highlightthickness=0,bd=0,sliderrelief="flat",sliderlength=20,width=14,command=set_line_spacing)
        spacing_slider.pack(fill="x",pady=(8,0))
        spacing_ticks=tk.Frame(spacing_card,bg=panel); spacing_ticks.pack(fill="x")
        tk.Label(spacing_ticks,text="Ciasno",bg=panel,fg="#77849a",font=("Segoe UI",8)).pack(side="left")
        tk.Label(spacing_ticks,text="Szeroko",bg=panel,fg="#77849a",font=("Segoe UI",8)).pack(side="right")

        outline=card("OBRYS TEKSTU","Czarny obrys pomaga odczytać chat na jasnym i ciemnym tle.")
        choice_row=tk.Frame(outline,bg=panel); choice_row.pack(fill="x")
        choices={}
        def update_outline(value):
            self.chat_stroke=bool(value); stroke_var.set(bool(value))
            self.settings["chat_stroke"]=self.chat_stroke; save_settings(self.settings)
            for state,button in choices.items():
                selected=(state==self.chat_stroke)
                button.configure(bg="#393052" if selected else "#1b2331",fg="#e8e2ff" if selected else "#9ca7ba",highlightbackground="#7659d6" if selected else "#2a3445")
            self.render()
        for text,value in (("Włączony",True),("Wyłączony",False)):
            button=tk.Button(choice_row,text=text,command=lambda v=value:update_outline(v),bg="#1b2331",fg="#9ca7ba",activebackground="#30394a",activeforeground=white,relief="flat",bd=0,highlightthickness=1,highlightbackground="#2a3445",font=("Segoe UI",9,"bold"),cursor="hand2",pady=9)
            button.pack(side="left",fill="x",expand=True,padx=(0,6) if value else (6,0)); choices[value]=button
        for value,button in choices.items():
            selected=(value==self.chat_stroke)
            button.configure(bg="#393052" if selected else "#1b2331",fg="#e8e2ff" if selected else "#9ca7ba",highlightbackground="#7659d6" if selected else "#2a3445")

        background_card=card("TŁO CHATLOGA","Kolor wypełni prostokąt od lewego górnego do prawego dolnego rogu tekstu.")
        background_enabled_var=tk.BooleanVar(value=self.chat_background_enabled)
        background_toggle=tk.Checkbutton(background_card,text="Włącz kolorowe tło czatu",variable=background_enabled_var,bg=panel,fg=white,selectcolor="#202938",activebackground=panel,activeforeground=white,command=lambda:save_chat_background_enabled())
        background_toggle.pack(anchor="w",pady=(0,7))
        background_color_row=tk.Frame(background_card,bg=panel); background_color_row.pack(fill="x")
        tk.Label(background_color_row,text="Kolor tła",bg=panel,fg=muted,font=("Segoe UI",8,"bold")).pack(side="left")
        background_color_sample=tk.Label(background_color_row,text=self.chat_background_color,width=12,bg=self.chat_background_color,fg=white,font=("Consolas",8,"bold"),padx=5,pady=5)
        background_color_sample.pack(side="right",padx=(8,0))
        def save_chat_background_enabled():
            self.chat_background_enabled=bool(background_enabled_var.get())
            self.settings["chat_background_enabled"]=self.chat_background_enabled
            save_settings(self.settings); self._chat_preview_cache=None; self._blur_base_cache_key=None; self.schedule_editor_render()
        def choose_chat_background_color():
            chosen=colorchooser.askcolor(color=self.chat_background_color,parent=win,title="Kolor tła chatloga")
            value=chosen[1]
            if value and re.fullmatch(r"#[0-9a-fA-F]{6}",value):
                self.chat_background_color=value.upper()
                self.settings["chat_background_color"]=self.chat_background_color
                background_color_sample.configure(text=self.chat_background_color,bg=self.chat_background_color)
                save_settings(self.settings); self._chat_preview_cache=None; self._blur_base_cache_key=None; self.schedule_editor_render()
        tk.Button(background_color_row,text="Wybierz kolor…",command=choose_chat_background_color,bg="#202938",fg="#d9deea",activebackground="#303b50",activeforeground=white,relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=10,pady=6).pack(side="right")

        color_card=card("KOLORY CHATLOGA","Kolory zapisują się automatycznie po wpisaniu poprawnej wartości HEX.")
        color_grid=tk.Frame(color_card,bg=panel); color_grid.pack(fill="x")
        color_vars={}; color_samples={}
        color_items=(("me","/me i akcje"),("do","/do"),("phone","[Telefon], (do telefonu) lub (przez telefon)"),("normal","Tekst ogólny"))
        for index,(key,label) in enumerate(color_items):
            row=index//2; column=index%2
            tile=tk.Frame(color_grid,bg="#1b2331",padx=10,pady=7)
            tile.grid(row=row,column=column,sticky="ew",padx=(0,5) if column==0 else (5,0),pady=4)
            title_row=tk.Frame(tile,bg="#1b2331"); title_row.pack(fill="x")
            tk.Label(title_row,text=label,bg="#1b2331",fg="#d7dbea",font=("Segoe UI",8,"bold")).pack(side="left")
            sample=tk.Label(title_row,text="Aa",bg="#1b2331",fg=self.settings["colors"][key],font=("Segoe UI",9,"bold")); sample.pack(side="right")
            color_samples[key]=sample
            variable=tk.StringVar(value=self.settings["colors"][key]); color_vars[key]=variable
            tk.Entry(tile,textvariable=variable,bg=field,fg=white,insertbackground="white",relief="flat",bd=0,font=("Consolas",9)).pack(fill="x",pady=(5,0),ipady=5)
            def persist_color(*_args,color_key=key,color_var=variable,preview=sample):
                value=color_var.get().strip()
                if re.fullmatch(r"#[0-9a-fA-F]{6}",value):
                    value=value.upper(); preview.configure(fg=value)
                    if self.settings["colors"].get(color_key)!=value:
                        self.settings["colors"][color_key]=value; save_settings(self.settings); self.render()
            variable.trace_add("write",persist_color)
            color_grid.grid_columnconfigure(column,weight=1)

        def set_family(_event=None):
            self.chat_font_family=family_var.get(); self.settings["chat_font"]=self.chat_font_family; save_settings(self.settings)
            self.render()
        footer=tk.Frame(outer,bg=bg); footer.pack(side="bottom",fill="x",padx=25,pady=(0,17))
        def footer_button(parent,text,command,primary=False):
            base=purple if primary else "#202938"; hover="#886ced" if primary else "#303b50"
            btn=tk.Button(parent,text=text,command=command,bg=base,fg=white,activebackground=hover,activeforeground="white",relief="flat",bd=0,highlightthickness=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=15,pady=9)
            btn.bind("<Enter>",lambda _e:btn.configure(bg=hover)); btn.bind("<Leave>",lambda _e:btn.configure(bg=base)); return btn

        def defaults():
            self.chat_font_family="Arial"; self.chat_font_size=11; self.chat_line_spacing=0; self.chat_stroke=True; self.chat_background_enabled=False; self.chat_background_color="#000000"
            family_var.set("Arial"); size_var.set(11); stroke_var.set(True); size_badge.config(text="11 px")
            spacing_var.set(0); spacing_badge.config(text="0 px")
            self.settings.update(chat_font="Arial",chat_size=11,chat_line_spacing=0,chat_stroke=True,chat_background_enabled=False,chat_background_color="#000000")
            background_enabled_var.set(False); background_color_sample.configure(text=self.chat_background_color,bg=self.chat_background_color)
            self._chat_preview_cache=None; self._blur_base_cache_key=None
            for key,value in DEFAULTS["colors"].items(): color_vars[key].set(value)
            save_settings(self.settings)
            update_outline(True)

        footer_button(footer,"Przywróć domyślnie",defaults).pack(side="left")
        footer_button(footer,"Gotowe",win.destroy,primary=True).pack(side="right")
        enable_wheel(content)
    def open_chatlog(self):
        win=tk.Toplevel(self); win.title("Chatlog"); win.geometry("760x640"); win.minsize(640,520); win.configure(bg="#171c27"); win.transient(self)
        tk.Label(win,text="Wklej chatlog",bg="#171c27",fg="#f6f3f6",font=("Segoe UI",13,"bold")).pack(anchor="w",padx=18,pady=(18,5))
        spellbar=tk.Frame(win,bg="#171c27"); spellbar.pack(fill="x",padx=18,pady=(2,4))
        spell_actions=tk.Frame(spellbar,bg="#171c27"); spell_actions.pack(fill="x")
        spell_button=tk.Button(spell_actions,text="Sprawdź pisownię",bg="#7659d6",fg="white",activebackground="#886ced",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=12,pady=7)
        spell_button.pack(side="left",padx=(0,6))
        ooc_button=tk.Button(spell_actions,text="Usuń OOC",bg="#202938",fg="#aab4c7",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=12,pady=7)
        ooc_button.pack(side="left",padx=3)
        fix_all_button=tk.Button(spell_actions,text="Popraw wszystko",bg="#202938",fg="#aab4c7",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=12,pady=7,state="disabled")
        spell_status=tk.Label(spellbar,text="Kliknij sprawdzanie, aby znaleźć literówki.",bg="#171c27",fg="#929db2",font=("Segoe UI",8),anchor="w")
        spell_status.pack(fill="x",pady=(5,0))
        txt=tk.Text(win,bg="#0f131c",fg="#f6f3f6",insertbackground="white",font=("Consolas",10),relief="flat",wrap="word"); txt.pack(fill="both",expand=True,padx=18,pady=8)
        if self.chat_lines: txt.insert("1.0", "\n".join(self.chat_lines))
        txt.tag_configure("spelling_error",foreground="#ffb4c0",background="#3c202b",underline=True)
        spell_menu=tk.Menu(win,tearoff=0,bg="#151b27",fg="#d9deea",activebackground="#7659d6",activeforeground="#ffffff",relief="flat",bd=1,font=("Segoe UI",9))
        spell_items={}
        next_spell_id=0
        check_queue=queue.Queue()
        suggestion_queue=queue.Queue()
        check_running=False
        suggestion_running=False
        tk.Label(win,text="Każda wiadomość w osobnej linii. Program rozpozna /me, /do, telefon i *akcje*.",bg="#171c27",fg="#8b93a7").pack(anchor="w",padx=18)
        rev=tk.BooleanVar();

        def invalidate_spellcheck(_event=None):
            if txt.edit_modified():
                txt.tag_remove("spelling_error","1.0","end")
                for tag in tuple(spell_items): txt.tag_delete(tag)
                spell_items.clear()
                fix_all_button.config(state="disabled")
                spell_status.config(text="Tekst się zmienił — sprawdź pisownię ponownie.",fg="#929db2")
                txt.edit_modified(False)

        txt.bind("<<Modified>>",invalidate_spellcheck)
        txt.edit_modified(False)

        def preserve_case(original,suggestion):
            if original.isupper(): return suggestion.upper()
            if original[:1].isupper(): return suggestion[:1].upper()+suggestion[1:]
            return suggestion

        def update_fix_buttons():
            can_fix=bool(spell_items)
            fix_all_button.config(state="normal" if can_fix and not suggestion_running else "disabled")

        def item_range(tag):
            ranges=txt.tag_ranges(tag)
            return (ranges[0],ranges[1]) if len(ranges)>=2 else None

        def replace_item(tag,suggestion):
            span=item_range(tag)
            if not span or tag not in spell_items: return False
            start,end=span; old=txt.get(start,end); replacement=preserve_case(old,suggestion)
            txt.delete(start,end); txt.insert(start,replacement)
            new_end=txt.index(f"{start}+{len(replacement)}c")
            txt.tag_remove("spelling_error",start,new_end)
            txt.tag_delete(tag); spell_items.pop(tag,None)
            txt.edit_modified(False)
            return True

        def finish_corrections(corrected):
            remaining=len(spell_items)
            update_fix_buttons()
            if remaining:
                spell_status.config(text=f"Zastosowano {corrected} poprawek. Pozostałe {remaining} błędy nadal są zaznaczone — nie trzeba skanować ponownie.",fg="#9bd4b0")
            else:
                spell_status.config(text=f"Zastosowano {corrected} poprawek. Wszystkie znalezione błędy są poprawione.",fg="#9bd4b0")

        def show_error_menu(tag,x,y):
            item=spell_items.get(tag); span=item_range(tag)
            if not item or not span: return
            wrong=txt.get(*span); suggestions=item["suggestions"] or []
            spell_menu.delete(0,"end")
            spell_menu.add_command(label=f"Propozycje dla: {wrong}",state="disabled")
            if suggestions:
                for suggestion in suggestions:
                    spell_menu.add_command(label=preserve_case(wrong,suggestion),command=lambda item_tag=tag,new=suggestion:replace_item(item_tag,new) and finish_corrections(1))
            else:
                spell_menu.add_command(label="Brak propozycji",state="disabled")
            spell_menu.add_separator()
            spell_menu.add_command(label="Dodaj do ignorowanych",command=lambda word=wrong,item_tag=tag:add_ignored(word,item_tag))
            spell_menu.tk_popup(x,y)

        def request_suggestions(tags,mode,coords=None):
            nonlocal suggestion_running
            if suggestion_running: return
            pending={}
            for tag in tags:
                item=spell_items.get(tag); span=item_range(tag)
                if item and item["suggestions"] is None and span:
                    pending[tag]=txt.get(*span)
            if not pending:
                if mode=="one" and coords and tags: show_error_menu(tags[0],*coords)
                elif mode=="bulk": apply_items(tags)
                return
            suggestion_running=True; update_fix_buttons()
            spell_status.config(text=(f"Szukam propozycji dla {len(pending)} słów…" if mode=="bulk" else f"Szukam poprawki dla „{next(iter(pending.values()))}”…"),fg="#bcb0ed")

            def worker():
                global _POLISH_DICTIONARY
                try:
                    dictionary=_POLISH_DICTIONARY
                    if dictionary is None:
                        with _POLISH_DICTIONARY_LOCK:
                            if _POLISH_DICTIONARY is None:
                                from spylls.hunspell import Dictionary
                                dictionary_path=Path(getattr(sys,"_MEIPASS",BASE)) / "spellcheck" / "pl_PL"
                                _POLISH_DICTIONARY=Dictionary.from_files(str(dictionary_path))
                            dictionary=_POLISH_DICTIONARY
                    cache={}
                    for word in pending.values():
                        key=word.casefold()
                        if key not in cache:
                            limit=1 if mode=="bulk" else 5
                            cache[key]=list(islice((value for value in dictionary.suggest(word.lower()) if value.casefold()!=key),limit))
                    suggestion_queue.put((tags,mode,coords,pending,cache,None))
                except Exception as error:
                    suggestion_queue.put((tags,mode,coords,pending,{},str(error)))

            threading.Thread(target=worker,daemon=True).start()

            def poll_suggestions():
                nonlocal suggestion_running
                if not win.winfo_exists():
                    suggestion_running=False; return
                try: completed_tags,completed_mode,completed_coords,words,cache,error=suggestion_queue.get_nowait()
                except queue.Empty:
                    win.after(60,poll_suggestions); return
                suggestion_running=False
                if error:
                    spell_status.config(text="Nie udało się uzyskać propozycji poprawy.",fg="#ff9d9d")
                    update_fix_buttons()
                    return
                for tag,word in words.items():
                    item=spell_items.get(tag)
                    if item is not None:
                        item["suggestions"]=cache.get(word.casefold(),[])
                update_fix_buttons()
                if completed_mode=="one" and completed_tags:
                    show_error_menu(completed_tags[0],*(completed_coords or (0,0)))
                else:
                    apply_items(completed_tags)

            win.after(60,poll_suggestions)

        def apply_items(tags):
            if any((spell_items.get(tag) or {}).get("suggestions") is None for tag in tags):
                request_suggestions(tags,"bulk")
                return
            corrected=0
            spans=[]
            for tag in tags:
                span=item_range(tag)
                item=spell_items.get(tag)
                if span and item and item["suggestions"]:
                    start=str(span[0]); line,col=map(int,start.split(".")); spans.append(((line,col),tag,item["suggestions"][0]))
            for _position,tag,suggestion in sorted(spans,reverse=True):
                corrected+=int(replace_item(tag,suggestion))
            finish_corrections(corrected)

        fix_all_button.config(command=lambda:apply_items(tuple(spell_items)))

        def locate_error(event):
            index=txt.index(f"@{event.x},{event.y}")
            if "spelling_error" not in txt.tag_names(index): return "break"
            item_tag=next((tag for tag in txt.tag_names(index) if tag.startswith("spelling_item_")),None)
            item=spell_items.get(item_tag)
            span=item_range(item_tag) if item_tag else None
            if not item or not span: return "break"
            if item["suggestions"] is None:
                request_suggestions((item_tag,),"one",(event.x_root,event.y_root))
            else:
                show_error_menu(item_tag,event.x_root,event.y_root)
            return "break"

        def add_ignored(word,tag):
            ignored=set(self.settings.get("spell_ignore",[])); ignored.add(word.casefold())
            self.settings["spell_ignore"]=sorted(ignored); save_settings(self.settings)
            span=item_range(tag)
            if span:
                txt.tag_remove("spelling_error",span[0],span[1]); txt.tag_delete(tag)
            spell_items.pop(tag,None)
            update_fix_buttons()
            spell_status.config(text=f"„{word}” dodano do ignorowanych. Pozostałe błędy są nadal zaznaczone.",fg="#9bd4b0")

        txt.tag_bind("spelling_error","<Button-1>",locate_error)

        def check_spelling():
            nonlocal check_running
            if check_running: return
            if not fix_all_button.winfo_ismapped():
                fix_all_button.pack(side="left",padx=3)
            check_running=True; spell_button.config(state="disabled",text="Sprawdzam…")
            spell_status.config(text="Wczytuję polski słownik i sprawdzam tekst…",fg="#bcb0ed")
            txt.tag_remove("spelling_error","1.0","end")
            for tag in tuple(spell_items): txt.tag_delete(tag)
            spell_items.clear(); update_fix_buttons()
            source=txt.get("1.0","end-1c")
            ignored={str(word).casefold() for word in self.settings.get("spell_ignore",[])}

            def worker():
                global _POLISH_DICTIONARY
                try:
                    dictionary=_POLISH_DICTIONARY
                    if dictionary is None:
                        with _POLISH_DICTIONARY_LOCK:
                            if _POLISH_DICTIONARY is None:
                                from spylls.hunspell import Dictionary
                                dictionary_path=Path(getattr(sys,"_MEIPASS",BASE)) / "spellcheck" / "pl_PL"
                                _POLISH_DICTIONARY=Dictionary.from_files(str(dictionary_path))
                            dictionary=_POLISH_DICTIONARY
                    lines=source.splitlines()
                    player_names=set()
                    for line in lines:
                        separator=re.search(r"\s+(?:mówi:|\[Telefon\]\s*:)",line,re.IGNORECASE)
                        if separator:
                            name=line[:separator.start()].strip()
                            if name: player_names.add(name)
                        player_names.update(match.group(1).strip() for match in re.finditer(r"\(\((.*?)\)\)",line) if match.group(1).strip())
                    word_pattern=re.compile(r"[^\W\d_]+(?:['’][^\W\d_]+)*",re.UNICODE)
                    found=[]
                    lookup_cache={}
                    def is_valid(word):
                        key=word.casefold()
                        if key not in lookup_cache: lookup_cache[key]=dictionary.lookup(word.lower())
                        return lookup_cache[key]
                    split_exceptions={"raz","jeden","zawsze","tylko","dużo","mało","bardzo","wszystko","wszędzie","wszyscy","wiele","każdy","każda","każde","każdym","kto","co","jak","gdzie","kiedy","tam","tu","tak","inaczej","bardziej","mniej"}
                    for line_number,line in enumerate(lines,1):
                        protected=[]
                        separator=re.search(r"\s+(?:mówi:|\[Telefon\]\s*:)",line,re.IGNORECASE)
                        if separator: protected.append((0,separator.start()))
                        protected.extend((match.start(),match.end()) for match in re.finditer(r"\(\(.*?\)\)",line))
                        if line.lstrip().startswith("*"):
                            marker_end=line.find("*",len(line)-len(line.lstrip()))+1
                            leading_words=list(word_pattern.finditer(line,marker_end))[:2]
                            if leading_words: protected.append((leading_words[0].start(),leading_words[-1].end()))
                        for name in player_names:
                            if not name: continue
                            name_pattern=re.compile(r"(?<!\w)"+re.escape(name)+r"(?!\w)",re.IGNORECASE)
                            protected.extend((match.start(),match.end()) for match in name_pattern.finditer(line))
                        joined_phrases=[]
                        for phrase in re.finditer(r"(?<!\w)(nie)\s+([^\W\d_]+)(?!\w)",line,re.IGNORECASE|re.UNICODE):
                            start,end=phrase.span(); following=phrase.group(2); folded=following.casefold()
                            if not folded.endswith("nie") or folded in split_exceptions or folded in ignored or any(start<right and end>left for left,right in protected): continue
                            combined="nie"+following.lower()
                            if is_valid(combined):
                                found.append((line_number,start,end,phrase.group(0),[combined]))
                                joined_phrases.append((start,end))
                        for match in word_pattern.finditer(line):
                            word=match.group(0); folded=word.casefold()
                            if any(match.start()>=left and match.end()<=right for left,right in joined_phrases): continue
                            if folded in ignored or any(match.start()>=left and match.end()<=right for left,right in protected): continue
                            if not is_valid(word):
                                found.append((line_number,match.start(),match.end(),word,None))
                    check_queue.put((found,None))
                except Exception as error:
                    check_queue.put((None,str(error)))

            threading.Thread(target=worker,daemon=True).start()

            def poll_result():
                nonlocal check_running,next_spell_id
                if not win.winfo_exists():
                    check_running=False; return
                try: result,error=check_queue.get_nowait()
                except queue.Empty:
                    win.after(60,poll_result); return
                check_running=False; spell_button.config(state="normal",text="Sprawdź pisownię")
                if error:
                    spell_status.config(text="Nie udało się uruchomić polskiego słownika.",fg="#ff9d9d")
                    messagebox.showerror("Sprawdzanie pisowni",error,parent=win)
                    return
                if txt.get("1.0","end-1c")!=source:
                    spell_status.config(text="Tekst się zmienił w trakcie sprawdzania — uruchom sprawdzanie ponownie.",fg="#929db2")
                    return
                for line_number,start_col,end_col,word,suggestions in result:
                    start=f"{line_number}.{start_col}"; end=f"{line_number}.{end_col}"
                    txt.tag_add("spelling_error",start,end)
                    item_tag=f"spelling_item_{next_spell_id}"; next_spell_id+=1
                    txt.tag_add(item_tag,start,end)
                    spell_items[item_tag]={"suggestions":suggestions}
                count=len(result)
                update_fix_buttons()
                spell_status.config(text=(f"Znaleziono {count} podejrzanych słów. Kliknij błąd, aby wybrać poprawkę, lub popraw wszystko." if count else "Nie znaleziono błędów."),fg="#f0bd76" if count else "#9bd4b0")

            win.after(60,poll_result)

        spell_button.config(command=check_spelling)

        def reverse_chat_text():
            current=txt.get("1.0","end-1c").splitlines()
            txt.delete("1.0","end")
            txt.insert("1.0", "\n".join(reversed(current)))
            txt.edit_modified(False)

        def remove_ooc():
            lines=txt.get("1.0","end-1c").splitlines()
            candidates=[(index,line) for index,line in enumerate(lines) if is_ooc_line(line)]
            if not candidates:
                spell_status.config(text="Nie znaleziono wpisów OOC do usunięcia.",fg="#9bd4b0")
                return

            preview=tk.Toplevel(win); preview.title("Usuń OOC — wybierz wpisy"); preview.geometry("760x620"); preview.minsize(600,420); preview.configure(bg="#171c27"); preview.transient(win); preview.grab_set()
            tk.Label(preview,text="Wybierz wpisy do usunięcia",bg="#171c27",fg="#f6f3f6",font=("Segoe UI",13,"bold")).pack(anchor="w",padx=18,pady=(18,4))
            tk.Label(preview,text="Wszystkie wykryte wpisy są zaznaczone. Odznacz te, które chcesz zostawić.",bg="#171c27",fg="#929db2",font=("Segoe UI",9)).pack(anchor="w",padx=18,pady=(0,12))

            list_shell=tk.Frame(preview,bg="#0f131c"); list_shell.pack(fill="both",expand=True,padx=18,pady=(0,10))
            list_canvas=tk.Canvas(list_shell,bg="#0f131c",highlightthickness=0)
            scrollbar=ttk.Scrollbar(list_shell,orient="vertical",command=list_canvas.yview)
            list_frame=tk.Frame(list_canvas,bg="#0f131c")
            list_window=list_canvas.create_window((0,0),window=list_frame,anchor="nw")
            list_canvas.configure(yscrollcommand=scrollbar.set)
            list_canvas.pack(side="left",fill="both",expand=True); scrollbar.pack(side="right",fill="y")
            list_frame.bind("<Configure>",lambda _event:list_canvas.configure(scrollregion=list_canvas.bbox("all")))
            list_canvas.bind("<Configure>",lambda event:list_canvas.itemconfigure(list_window,width=event.width))

            selected_vars=[]
            for row_number,(line_index,line) in enumerate(candidates,1):
                variable=tk.BooleanVar(value=True); selected_vars.append((line_index,variable))
                display=line if line.strip() else "(pusta linia)"
                check=tk.Checkbutton(list_frame,text=f"{row_number}.  {display}",variable=variable,anchor="w",justify="left",wraplength=680,bg="#0f131c",fg="#d9deea",selectcolor="#252e3d",activebackground="#151b27",activeforeground="#ffffff",font=("Consolas",9),padx=10,pady=7)
                check.pack(fill="x",anchor="w")

            controls=tk.Frame(preview,bg="#171c27"); controls.pack(fill="x",padx=18,pady=(0,8))
            def set_all(value):
                for _index,variable in selected_vars: variable.set(value)
            tk.Button(controls,text="Zaznacz wszystkie",command=lambda:set_all(True),bg="#202938",fg="#aab4c7",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=10,pady=6).pack(side="left",padx=(0,5))
            tk.Button(controls,text="Odznacz wszystkie",command=lambda:set_all(False),bg="#202938",fg="#aab4c7",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",8,"bold"),cursor="hand2",padx=10,pady=6).pack(side="left")

            footer=tk.Frame(preview,bg="#171c27"); footer.pack(fill="x",padx=18,pady=(0,16))
            def close_preview():
                preview.grab_release(); preview.destroy()
            def confirm_removal():
                selected=[index for index,variable in selected_vars if variable.get()]
                if not selected:
                    close_preview()
                    spell_status.config(text="Nie usunięto żadnych wpisów — wszystko zostało odznaczone.",fg="#f0bd76")
                    return
                filtered,removed=remove_ooc_lines(lines,selected)
                txt.delete("1.0","end")
                txt.insert("1.0","\n".join(filtered))
                txt.edit_modified(False)
                close_preview()
                spell_status.config(text=f"Usunięto {removed} wybranych wpisów OOC.",fg="#9bd4b0")
            tk.Button(footer,text="Anuluj",command=close_preview,bg="#202938",fg="#aab4c7",activebackground="#303b50",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=14,pady=8).pack(side="right",padx=(6,0))
            tk.Button(footer,text="Usuń zaznaczone",command=confirm_removal,bg="#7659d6",fg="white",activebackground="#886ced",activeforeground="white",relief="flat",bd=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=14,pady=8).pack(side="right")
            preview.protocol("WM_DELETE_WINDOW",close_preview)

        ooc_button.config(command=remove_ooc)
        tk.Checkbutton(win,text="Odwrócony chat (od góry do dołu)",variable=rev,command=reverse_chat_text,bg="#171c27",fg="#f6f3f6",selectcolor="#171c27",activebackground="#171c27").pack(anchor="w",padx=18,pady=7)
        def apply():
            lines=txt.get("1.0","end").strip().splitlines(); self.chat_lines=lines; win.destroy(); self.render()
        ttk.Button(win,text="Zatwierdź",command=apply).pack(anchor="e",padx=18,pady=14)
        win.protocol("WM_DELETE_WINDOW", apply)

    def open_settings(self, first=False):
        bg="#0d1119"; panel="#151b27"; field="#0e131d"; white="#f5f6fb"; muted="#929db2"; purple="#7659d6"
        win=tk.Toplevel(self); win.title("Ustawienia · PowerScreen"); win.geometry("720x740"); win.minsize(680,700); win.resizable(False,False); win.configure(bg=bg); win.transient(self)
        outer=tk.Frame(win,bg=bg); outer.pack(fill="both",expand=True)

        header=tk.Frame(outer,bg=bg); header.pack(fill="x",padx=26,pady=(20,16))
        icon=tk.Frame(header,bg=purple,width=42,height=42); icon.pack(side="left"); icon.pack_propagate(False)
        tk.Label(icon,text="⚙",bg=purple,fg="white",font=("Segoe UI",19,"bold")).pack(expand=True)
        heading=tk.Frame(header,bg=bg); heading.pack(side="left",padx=(12,0))
        tk.Label(heading,text="Ustawienia programu",bg=bg,fg=white,font=("Segoe UI",16,"bold")).pack(anchor="w")
        tk.Label(heading,text="Dostosuj pole robocze, foldery i wygląd chatloga.",bg=bg,fg=muted,font=("Segoe UI",9)).pack(anchor="w",pady=(3,0))
        tk.Frame(outer,bg="#252d3b",height=1).pack(fill="x",padx=26)

        content=tk.Frame(outer,bg=bg); content.pack(fill="both",expand=True,padx=26,pady=14)
        def section(title,description):
            shell=tk.Frame(content,bg="#263044",padx=1,pady=1); shell.pack(fill="x",pady=(0,11))
            body=tk.Frame(shell,bg=panel,padx=16,pady=12); body.pack(fill="x")
            tk.Label(body,text=title,bg=panel,fg=white,font=("Segoe UI",10,"bold")).pack(anchor="w")
            tk.Label(body,text=description,bg=panel,fg=muted,font=("Segoe UI",8)).pack(anchor="w",pady=(2,9))
            return body

        def styled_button(parent,text,command,primary=False,width=None):
            base=purple if primary else "#252e3d"; hover="#886ced" if primary else "#354158"
            button=tk.Button(parent,text=text,command=command,bg=base,fg="white",activebackground=hover,activeforeground="white",relief="flat",bd=0,highlightthickness=0,font=("Segoe UI",9,"bold"),cursor="hand2",padx=16,pady=9,width=width)
            button.bind("<Enter>",lambda _e:button.configure(bg=hover)); button.bind("<Leave>",lambda _e:button.configure(bg=base))
            return button

        if first:
            note=tk.Frame(content,bg="#302819",highlightthickness=1,highlightbackground="#665126",padx=12,pady=9); note.pack(fill="x",pady=(0,10))
            tk.Label(note,text="Ustaw wymiary pola roboczego, aby rozpocząć pracę.",bg="#302819",fg="#f5c768",font=("Segoe UI",9,"bold")).pack(anchor="w")

        w=tk.StringVar(value=str(self.settings["width"])); h=tk.StringVar(value=str(self.settings["height"]))
        dims=section("Pole robocze","Domyślny rozmiar używany przy każdym nowym screenshocie.")
        dimension_row=tk.Frame(dims,bg=panel); dimension_row.pack(fill="x")
        for column,(label,var) in enumerate((("Szerokość",w),("Wysokość",h))):
            group=tk.Frame(dimension_row,bg=panel); group.grid(row=0,column=column,sticky="ew",padx=(0,12) if column==0 else (12,0))
            tk.Label(group,text=label,bg=panel,fg=muted,font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(0,5))
            entry_shell=tk.Frame(group,bg=field); entry_shell.pack(fill="x")
            tk.Entry(entry_shell,textvariable=var,bg=field,fg=white,insertbackground="white",relief="flat",bd=0,font=("Segoe UI",11,"bold")).pack(side="left",fill="x",expand=True,ipady=9,padx=(11,4))
            tk.Label(entry_shell,text="PX",bg=field,fg="#778196",font=("Segoe UI",8,"bold")).pack(side="right",padx=12)
            dimension_row.grid_columnconfigure(column,weight=1)

        folders=section("Foldery","Wybierz, skąd wczytywać i gdzie zapisywać screenshoty.")
        def folder_row(parent,label,key):
            row=tk.Frame(parent,bg=panel); row.pack(fill="x",pady=(0,8))
            tk.Label(row,text=label,bg=panel,fg=muted,font=("Segoe UI",8,"bold")).pack(anchor="w",pady=(0,4))
            controls=tk.Frame(row,bg=panel); controls.pack(fill="x")
            entry=tk.Entry(controls,bg=field,fg=white,insertbackground="white",relief="flat",bd=0,font=("Segoe UI",9))
            entry.insert(0,self.settings[key]); entry.pack(side="left",fill="x",expand=True,ipady=9,padx=(0,9))
            styled_button(controls,"Wybierz folder",lambda: self.choose_folder(entry)).pack(side="right")
            return entry
        inp=folder_row(folders,"Folder odczytu","input_dir")
        out=folder_row(folders,"Folder zapisu","output_dir")

        footer=tk.Frame(outer,bg=bg); footer.pack(side="bottom",fill="x",padx=26,pady=(0,18))
        tk.Label(footer,text="Zmiany zostaną zapisane na tym urządzeniu.",bg=bg,fg="#778196",font=("Segoe UI",8)).pack(side="left")

        def apply():
            try:
                new_w,new_h=int(w.get()),int(h.get())
                if not (100<=new_w<=10000 and 100<=new_h<=10000): raise ValueError
                self.settings.update(width=new_w,height=new_h,input_dir=inp.get().strip(),output_dir=out.get().strip())
                save_settings(self.settings); win.destroy()
                if self.original:
                    self.resize_window_to_workspace(new_w,new_h)
                    self.show_editor()
            except (ValueError,tk.TclError):
                messagebox.showerror("Nieprawidłowy rozmiar","Podaj szerokość i wysokość od 100 do 10000 px.",parent=win)

        styled_button(footer,"Zapisz ustawienia",apply,primary=True).pack(side="right")

    def choose_folder(self, entry):
        p=filedialog.askdirectory(initialdir=entry.get());
        if p: entry.delete(0,"end"); entry.insert(0,p)

    def export_image(self):
        if not self.original: return
        ww, wh = self.workspace; crop = Image.new("RGB", (ww, wh), "#05070b"); ix, iy, iw, ih = map(int, self.image_rect); layer = self.original.resize((max(1,iw), max(1,ih)), Image.Resampling.LANCZOS); layer=self.apply_image_filters(layer); crop.paste(layer, (ix, iy)); self.apply_elements_to_image(crop,below_chat=True); self.draw_chat(crop, 1.0); self.apply_elements_to_image(crop,below_chat=False)
        Path(self.settings["output_dir"]).mkdir(parents=True,exist_ok=True); p=filedialog.asksaveasfilename(initialdir=self.settings["output_dir"],defaultextension=".png",filetypes=[("PNG","*.png"),("JPEG","*.jpg")],initialfile="screenshot.png")
        if p: crop.save(p); self.settings["output_dir"]=str(Path(p).parent); save_settings(self.settings); messagebox.showinfo("Gotowe",f"Zapisano screenshot:\n{p}")

if __name__ == "__main__": Studio().mainloop()
