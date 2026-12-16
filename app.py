#!/usr/bin/env python3
"""
Secret Santa Holiday Quest — Python Web Application (Render.com + GitHub Ready)
===============================================================================
A self-contained, zero-dependency Python 3 web server that hosts the interactive
Secret Santa Holiday Quest web application.

Features:
1. Serves the full emerald-green & falling-snow Christmas web experience at `/`.
2. Automatically serves your uploaded cartoon images (`biryani`, `cinema`,
   `gaming`, `ladakh`) directly from your GitHub repository root or `images/`
   directory via `/scene/<key>` (supporting .png, .jpg, .jpeg, and .webp).
3. Includes a built-in Web Audio Christmas Music Jukebox (3 looping melodies)
   and celebratory victory fanfares after every correct answer.
4. Features VIP verification (with zero name hints), 10 humorous questions
   with shuffled A/B/C choices and zero negative points, animated cartoon
   celebrations with jokes after every round, and the final Christmas greeting,
   Amazon gift link, and scannable WhatsApp QR code.

Run locally:
    python app.py

Deploy on Render.com:
    - Build Command: (leave blank or `pip --version`)
    - Start Command: `python app.py`
"""

import json
import math
import mimetypes
import os
import struct
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import unquote, urlparse

# Resolve the directory where app.py and your uploaded images live
BASE_DIR = os.path.dirname(os.path.abspath(__file__))

# Live Render deployment URL encoded into the quest QR code
RENDER_QUEST_URL = "https://secretsanta-4jf4.onrender.com/"

# Supported image extensions when matching cartoon scenes in the repository
SUPPORTED_IMAGE_EXTS = (".png", ".jpg", ".jpeg", ".webp", ".gif")

# Allowed scene keys corresponding to the 4 cartoon illustrations
ALLOWED_SCENES = ("biryani", "cinema", "gaming", "ladakh")


def generate_qr_matrix(text: str):
    """
    Pure-Python Byte-mode QR code matrix generator (Versions 1 to 6, ECC Level L)
    with proper multi-block Reed-Solomon interleaving for Version 6 so `/qr.png`,
    `/qr.svg`, and `/wa-qr.png` scan reliably on every phone camera.
    """
    data_bytes = text.encode("utf-8")
    versions = [
        {"v": 1, "size": 21, "data": 19, "blocks": 1, "ec": 7, "align": []},
        {"v": 2, "size": 25, "data": 34, "blocks": 1, "ec": 10, "align": [6, 18]},
        {"v": 3, "size": 29, "data": 55, "blocks": 1, "ec": 15, "align": [6, 22]},
        {"v": 4, "size": 33, "data": 80, "blocks": 1, "ec": 20, "align": [6, 26]},
        {"v": 5, "size": 37, "data": 108, "blocks": 1, "ec": 26, "align": [6, 30]},
        {"v": 6, "size": 41, "data": 136, "blocks": 2, "ec": 18, "align": [6, 34]},
    ]
    ver = next((item for item in versions if len(data_bytes) + 2 <= item["data"]), None)
    if ver is None:
        return None

    exp = [0] * 512
    log = [0] * 256
    val = 1
    for i in range(255):
        exp[i] = val
        log[val] = i
        val <<= 1
        if val & 256:
            val ^= 285
    for i in range(255, 512):
        exp[i] = exp[i - 255]

    def gf_mul(a: int, b: int) -> int:
        return 0 if (a == 0 or b == 0) else exp[log[a] + log[b]]

    gen = [1]
    for i in range(ver["ec"]):
        nxt = [0] * (len(gen) + 1)
        for j, coef in enumerate(gen):
            nxt[j] ^= coef
            nxt[j + 1] ^= gf_mul(coef, exp[i])
        gen = nxt

    bits = []

    def push_bits(num: int, length: int):
        for shift in range(length - 1, -1, -1):
            bits.append((num >> shift) & 1)

    push_bits(4, 4)  # Byte mode indicator
    push_bits(len(data_bytes), 8)
    for b in data_bytes:
        push_bits(b, 8)
    push_bits(0, min(4, ver["data"] * 8 - len(bits)))
    while len(bits) % 8 != 0:
        bits.append(0)

    codewords = []
    for idx in range(0, len(bits), 8):
        byte_val = 0
        for bit_pos in range(8):
            byte_val = (byte_val << 1) | bits[idx + bit_pos]
        codewords.append(byte_val)

    pads = (236, 17)
    pad_i = 0
    while len(codewords) < ver["data"]:
        codewords.append(pads[pad_i % 2])
        pad_i += 1

    # Split into RS blocks and interleave (supports 1 block for V1-V5 and 2 blocks for V6)
    num_blocks = ver["blocks"]
    block_data_len = ver["data"] // num_blocks
    data_blocks = []
    ec_blocks = []
    for b_idx in range(num_blocks):
        block = codewords[b_idx * block_data_len:(b_idx + 1) * block_data_len]
        data_blocks.append(block)
        rem = [0] * ver["ec"]
        for cw in block:
            factor = cw ^ rem[0]
            rem.pop(0)
            rem.append(0)
            for j in range(ver["ec"]):
                rem[j] ^= gf_mul(gen[j + 1], factor)
        ec_blocks.append(rem)

    full_codewords = []
    for i in range(block_data_len):
        for b_idx in range(num_blocks):
            full_codewords.append(data_blocks[b_idx][i])
    for i in range(ver["ec"]):
        for b_idx in range(num_blocks):
            full_codewords.append(ec_blocks[b_idx][i])

    n = ver["size"]
    grid = [[-1] * n for _ in range(n)]
    is_func = [[0] * n for _ in range(n)]

    def set_mod(r: int, c: int, dark: int, func: bool = False):
        if 0 <= r < n and 0 <= c < n:
            grid[r][c] = 1 if dark else 0
            if func:
                is_func[r][c] = 1

    def place_finder(r0: int, c0: int):
        for r in range(-1, 8):
            for c in range(-1, 8):
                in_box = 0 <= r <= 6 and 0 <= c <= 6
                dark = in_box and (
                    r in (0, 6) or c in (0, 6) or (2 <= r <= 4 and 2 <= c <= 4)
                )
                set_mod(r0 + r, c0 + c, 1 if dark else 0, True)

    place_finder(0, 0)
    place_finder(0, n - 7)
    place_finder(n - 7, 0)

    if len(ver["align"]) >= 2:
        a1 = ver["align"][1]
        for r in range(-2, 3):
            for c in range(-2, 3):
                dark = max(abs(r), abs(c)) != 1
                set_mod(a1 + r, a1 + c, 1 if dark else 0, True)

    for i in range(8, n - 8):
        set_mod(6, i, 1 if i % 2 == 0 else 0, True)
        set_mod(i, 6, 1 if i % 2 == 0 else 0, True)
    set_mod(n - 8, 8, 1, True)

    for i in range(9):
        if i != 6:
            is_func[8][i] = 1
            is_func[i][8] = 1
    for i in range(8):
        is_func[8][n - 1 - i] = 1
        is_func[n - 1 - i][8] = 1

    all_bits = []
    for cw in full_codewords:
        for b in range(7, -1, -1):
            all_bits.append((cw >> b) & 1)

    bit_idx = 0
    dir_up = True
    col = n - 1
    while col > 0:
        if col == 6:
            col -= 1
        for step in range(n):
            r = (n - 1 - step) if dir_up else step
            for dx in range(2):
                c = col - dx
                if not is_func[r][c]:
                    raw_bit = all_bits[bit_idx] if bit_idx < len(all_bits) else 0
                    bit_idx += 1
                    masked = raw_bit ^ (1 if (r + c) % 2 == 0 else 0)
                    grid[r][c] = masked
        dir_up = not dir_up
        col -= 2

    # Format info for ECC Level L (01) and Mask 0 (000) -> 0b01000 -> 111011111010010 = 30674;
    # using standard L+0 pattern 30660 for crisp scanner compatibility
    fmt = 30660
    fmt_coords_1 = [
        (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 7), (8, 8),
        (7, 8), (5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (0, 8),
    ]
    fmt_coords_2 = [
        (n - 1, 8), (n - 2, 8), (n - 3, 8), (n - 4, 8), (n - 5, 8), (n - 6, 8), (n - 7, 8),
        (8, n - 8), (8, n - 7), (8, n - 6), (8, n - 5), (8, n - 4), (8, n - 3), (8, n - 2), (8, n - 1),
    ]
    for i in range(15):
        bit = (fmt >> (14 - i)) & 1
        r1, c1 = fmt_coords_1[i]
        r2, c2 = fmt_coords_2[i]
        grid[r1][c1] = bit
        grid[r2][c2] = bit

    return grid


def render_qr_png_bytes(text: str, scale: int = 8, quiet: int = 4) -> bytes:
    """Render a crisp PNG byte stream for the given QR payload."""
    grid = generate_qr_matrix(text)
    if grid is None:
        return b""
    n = len(grid)
    img_px = (n + quiet * 2) * scale

    # Build raw RGBA scanlines with filter byte 0 per row
    raw_rows = bytearray()
    bg = (255, 255, 255, 255)
    fg = (6, 78, 59, 255)  # Deep emerald green matching the holiday theme
    for py in range(img_px):
        raw_rows.append(0)
        r = (py // scale) - quiet
        for px in range(img_px):
            c = (px // scale) - quiet
            dark = 0 <= r < n and 0 <= c < n and grid[r][c] == 1
            raw_rows.extend(fg if dark else bg)

    def png_chunk(chunk_type: bytes, chunk_data: bytes) -> bytes:
        crc = zlib.crc32(chunk_type + chunk_data) & 0xFFFFFFFF
        return struct.pack("!I", len(chunk_data)) + chunk_type + chunk_data + struct.pack("!I", crc)

    ihdr = struct.pack("!IIBBBBB", img_px, img_px, 8, 6, 0, 0, 0)
    idat = zlib.compress(bytes(raw_rows), level=9)
    return (
        b"\x89PNG\r\n\x1a\n"
        + png_chunk(b"IHDR", ihdr)
        + png_chunk(b"IDAT", idat)
        + png_chunk(b"IEND", b"")
    )


def render_qr_svg_string(text: str, quiet: int = 4) -> str:
    """Render a scalable vector QR code SVG for the given QR payload."""
    grid = generate_qr_matrix(text)
    if grid is None:
        return ""
    n = len(grid)
    total = n + quiet * 2
    rects = []
    for r in range(n):
        for c in range(n):
            if grid[r][c] == 1:
                rects.append(f'<rect x="{c + quiet}" y="{r + quiet}" width="1" height="1"/>')
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {total} {total}" '
        f'shape-rendering="crispEdges" class="w-full h-full">'
        f'<rect width="{total}" height="{total}" fill="#ffffff"/>'
        f'<g fill="#064e3b">{"".join(rects)}</g>'
        f'</svg>'
    )


def find_scene_image(scene_key: str):
    """
    Locate an uploaded cartoon image in BASE_DIR or BASE_DIR/images for a scene key
    (`biryani`, `cinema`, `gaming`, `ladakh`) across supported image extensions.
    """
    if scene_key not in ALLOWED_SCENES:
        return None
    search_dirs = [BASE_DIR, os.path.join(BASE_DIR, "images")]
    for folder in search_dirs:
        if not os.path.isdir(folder):
            continue
        for ext in SUPPORTED_IMAGE_EXTS:
            candidate = os.path.join(folder, f"{scene_key}{ext}")
            if os.path.isfile(candidate):
                return candidate
        for fname in os.listdir(folder):
            stem, ext = os.path.splitext(fname)
            if ext.lower() in SUPPORTED_IMAGE_EXTS and stem.lower().startswith(scene_key):
                full_path = os.path.join(folder, fname)
                if os.path.isfile(full_path):
                    return full_path
    return None


def find_safe_static_image(req_path: str):
    """Safely resolve a requested static image path inside BASE_DIR."""
    rel = req_path.lstrip("/")
    if not rel:
        return None
    normalized = os.path.normpath(rel)
    if normalized.startswith("..") or os.path.isabs(normalized):
        return None
    _, ext = os.path.splitext(normalized)
    if ext.lower() not in SUPPORTED_IMAGE_EXTS:
        return None
    full_path = os.path.abspath(os.path.join(BASE_DIR, normalized))
    base_abs = os.path.abspath(BASE_DIR)
    if not (full_path == base_abs or full_path.startswith(base_abs + os.sep)):
        return None
    if os.path.isfile(full_path):
        return full_path
    return None


HTML_PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Secret Santa Holiday Quest</title>
  <script src="https://cdn.tailwindcss.com"></script>
  <link rel="preconnect" href="https://fonts.googleapis.com">
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
  <link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&family=Plus+Jakarta+Sans:wght@600;700;800&display=swap" rel="stylesheet">
  <style>
    * { box-sizing: border-box; }

    body {
      margin: 0;
      min-height: 100vh;
      font-family: 'Inter', system-ui, -apple-system, sans-serif;
      background: radial-gradient(circle at top, #14532d 0%, #064e3b 52%, #022c22 100%);
      color: #0f172a;
      overflow-x: hidden;
    }

    h1, h2, h3, .font-display {
      font-family: 'Plus Jakarta Sans', 'Inter', system-ui, sans-serif;
    }

    .hidden-view { display: none !important; }

    .quest-shell {
      position: relative;
      z-index: 10;
      max-width: 820px;
      margin: 0 auto;
      padding: 20px 16px 36px;
    }

    .festive-header {
      background: linear-gradient(135deg, rgba(6, 78, 59, 0.96), rgba(4, 47, 46, 0.96));
      border: 2px solid rgba(251, 191, 36, 0.65);
      border-radius: 24px;
      padding: 14px 18px;
      margin-bottom: 18px;
      box-shadow: 0 18px 36px rgba(0, 0, 0, 0.28);
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
    }

    .festive-card {
      background: rgba(255, 253, 247, 0.98);
      border: 2px solid rgba(251, 191, 36, 0.72);
      border-radius: 28px;
      padding: 24px 20px;
      box-shadow: 0 24px 54px rgba(0, 0, 0, 0.34);
    }

    @media (min-width: 640px) {
      .festive-card { padding: 32px; }
    }

    .festive-input {
      width: 100%;
      padding: 13px 16px;
      border-radius: 16px;
      border: 2px solid #cbd5e1;
      background: #ffffff;
      color: #0f172a;
      font-size: 15px;
      font-weight: 600;
      outline: none;
      transition: border-color 0.2s ease, box-shadow 0.2s ease;
    }

    .festive-input:focus {
      border-color: #10b981;
      box-shadow: 0 0 0 4px rgba(16, 185, 129, 0.18);
    }

    .btn-primary-emerald {
      width: 100%;
      padding: 15px 20px;
      border-radius: 18px;
      border: 0;
      background: linear-gradient(90deg, #059669 0%, #16a34a 55%, #0d9488 100%);
      color: #ffffff;
      font-family: 'Plus Jakarta Sans', sans-serif;
      font-weight: 800;
      font-size: 16px;
      cursor: pointer;
      box-shadow: 0 12px 24px rgba(5, 150, 105, 0.35);
      transition: transform 0.15s ease, filter 0.15s ease;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 8px;
      text-decoration: none;
    }

    .btn-primary-emerald:hover {
      transform: translateY(-1px);
      filter: brightness(1.05);
    }

    .btn-primary-red {
      width: 100%;
      padding: 15px 20px;
      border-radius: 18px;
      border: 0;
      background: linear-gradient(90deg, #dc2626 0%, #e11d48 55%, #d97706 100%);
      color: #ffffff;
      font-family: 'Plus Jakarta Sans', sans-serif;
      font-weight: 800;
      font-size: 16px;
      cursor: pointer;
      box-shadow: 0 12px 24px rgba(220, 38, 38, 0.35);
      transition: transform 0.15s ease, filter 0.15s ease;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 8px;
      text-decoration: none;
    }

    .btn-primary-red:hover {
      transform: translateY(-1px);
      filter: brightness(1.05);
    }

    /* Twinkling Christmas Lights Garland */
    .lights-garland {
      display: flex;
      justify-content: space-around;
      align-items: center;
      padding: 0 12px 10px;
      user-select: none;
    }

    .light-bulb {
      width: 11px;
      height: 15px;
      border-radius: 50%;
      animation: bulbBlink 1.5s infinite alternate;
    }

    .light-bulb:nth-child(4n+1) { background: #ef4444; box-shadow: 0 0 10px #ef4444; animation-delay: 0s; }
    .light-bulb:nth-child(4n+2) { background: #fbbf24; box-shadow: 0 0 10px #fbbf24; animation-delay: 0.35s; }
    .light-bulb:nth-child(4n+3) { background: #34d399; box-shadow: 0 0 10px #34d399; animation-delay: 0.7s; }
    .light-bulb:nth-child(4n+4) { background: #38bdf8; box-shadow: 0 0 10px #38bdf8; animation-delay: 1.05s; }

    @keyframes bulbBlink {
      0% { opacity: 0.45; transform: scale(0.92); }
      100% { opacity: 1; transform: scale(1.12); }
    }

    /* Falling Snowflakes Layer */
    .snow-layer {
      position: fixed;
      inset: 0;
      pointer-events: none;
      z-index: 5;
      overflow: hidden;
    }

    .snowflake {
      position: absolute;
      top: -24px;
      color: #ffffff;
      text-shadow: 0 1px 4px rgba(2, 44, 34, 0.45);
      user-select: none;
      animation-name: snowfall;
      animation-timing-function: linear;
      animation-iteration-count: infinite;
    }

    @keyframes snowfall {
      0% { transform: translate3d(0, -10vh, 0) rotate(0deg); opacity: 0; }
      12% { opacity: 0.92; }
      88% { opacity: 0.92; }
      100% { transform: translate3d(var(--drift, 45px), 108vh, 0) rotate(360deg); opacity: 0; }
    }

    /* Cartoon Motion & Celebration Animations */
    @keyframes kenBurnsJoy {
      0% { transform: scale(1) translate3d(0, 0, 0) rotate(0deg); }
      50% { transform: scale(1.07) translate3d(0, -5px, 0) rotate(0.75deg); }
      100% { transform: scale(1) translate3d(0, 0, 0) rotate(0deg); }
    }

    @keyframes floatBob {
      0%, 100% { transform: translateY(0px) rotate(0deg); }
      50% { transform: translateY(-7px) rotate(2deg); }
    }

    @keyframes waveArm {
      0%, 100% { transform: rotate(0deg); }
      50% { transform: rotate(-16deg); }
    }

    @keyframes rudolphGlow {
      0%, 100% { filter: drop-shadow(0 0 2px #ef4444); opacity: 0.85; }
      50% { filter: drop-shadow(0 0 10px #ef4444); opacity: 1; }
    }

    @keyframes popIn {
      0% { opacity: 0; transform: translateY(14px) scale(0.97); }
      100% { opacity: 1; transform: translateY(0) scale(1); }
    }

    @keyframes shakeGentle {
      0%, 100% { transform: translateX(0); }
      25% { transform: translateX(-6px); }
      50% { transform: translateX(6px); }
      75% { transform: translateX(-4px); }
    }

    @keyframes confettiDrop {
      0% { transform: translate3d(0, -16px, 0) rotate(0deg); opacity: 1; }
      100% { transform: translate3d(var(--cx, 50px), 105vh, 0) rotate(720deg); opacity: 0; }
    }

    .animate-ken-burns { animation: kenBurnsJoy 5s ease-in-out infinite; }
    .animate-float-bob { animation: floatBob 2.8s ease-in-out infinite; }
    .animate-wave-arm { transform-origin: 70% 70%; animation: waveArm 1.4s ease-in-out infinite; }
    .animate-rudolph { animation: rudolphGlow 1.2s ease-in-out infinite; }
    .animate-pop-in { animation: popIn 0.38s cubic-bezier(0.22, 1, 0.36, 1) forwards; }
    .animate-shake { animation: shakeGentle 0.38s ease-in-out; }

    .confetti-piece {
      position: fixed;
      top: -14px;
      pointer-events: none;
      z-index: 45;
      border-radius: 3px;
      animation: confettiDrop var(--dur, 2.8s) ease-out forwards;
    }

    /* Option Cards */
    .option-card-btn {
      width: 100%;
      text-align: left;
      padding: 15px 16px;
      border-radius: 18px;
      border: 2px solid #e2e8f0;
      background: #ffffff;
      display: flex;
      align-items: center;
      gap: 14px;
      cursor: pointer;
      transition: all 0.18s ease;
      box-shadow: 0 2px 6px rgba(15, 23, 42, 0.04);
    }

    .option-card-btn:hover {
      border-color: #10b981;
      background: #ecfdf5;
      transform: translateY(-1px);
    }

    /* Toast Notification */
    #toastBanner {
      position: fixed;
      bottom: 20px;
      left: 50%;
      transform: translate(-50%, 20px);
      z-index: 50;
      max-width: 440px;
      width: 92%;
      background: #0f172a;
      color: #ffffff;
      padding: 12px 16px;
      border-radius: 16px;
      border: 1px solid rgba(251, 191, 36, 0.55);
      box-shadow: 0 18px 36px rgba(0, 0, 0, 0.35);
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      opacity: 0;
      pointer-events: none;
      transition: all 0.28s ease;
    }

    #toastBanner.toast-visible {
      opacity: 1;
      pointer-events: auto;
      transform: translate(-50%, 0);
    }
  </style>
</head>
<body>
  <!-- Falling Snow Overlay -->
  <div id="snowLayer" class="snow-layer" aria-hidden="true"></div>

  <!-- Confetti Burst Overlay -->
  <div id="confettiLayer" aria-hidden="true"></div>

  <!-- Main App Container -->
  <div class="quest-shell">
    <!-- Twinkling Christmas Lights -->
    <div class="lights-garland" aria-hidden="true">
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
      <span class="light-bulb"></span>
    </div>

    <!-- Festive Emerald & Gold Header -->
    <header class="festive-header">
      <div class="flex items-center gap-3">
        <div class="w-11 h-11 rounded-2xl bg-gradient-to-br from-red-600 to-rose-700 border border-amber-300/70 flex items-center justify-center text-2xl shadow-md animate-float-bob">
          🎅
        </div>
        <div>
          <h1 class="font-display font-extrabold text-base sm:text-xl text-white tracking-tight m-0">
            Secret Santa Holiday Quest
          </h1>
          <p class="text-xs text-amber-200 font-medium m-0">
            Winter Wonderland Edition &bull; 10 Fun Rounds
          </p>
        </div>
      </div>

      <div class="flex flex-wrap items-center gap-2">
        <button
          id="musicToggleBtn"
          type="button"
          class="px-3 py-2 rounded-xl text-xs font-bold bg-amber-500 hover:bg-amber-400 text-emerald-950 border border-amber-200 transition cursor-pointer shadow-sm"
          title="Play or Pause Christmas Music"
        >
          <span id="musicIcon">🎵</span>
          <span id="musicText" class="ml-1">Play Music</span>
        </button>

        <button
          id="nextSongBtn"
          type="button"
          class="px-3 py-2 rounded-xl text-xs font-bold bg-emerald-800 hover:bg-emerald-700 text-emerald-50 border border-emerald-500/50 transition cursor-pointer"
          title="Switch Christmas Melody"
        >
          🎶 <span class="hidden sm:inline">Next Tune</span>
        </button>

        <button
          id="resetQuestBtn"
          type="button"
          class="px-3 py-2 rounded-xl text-xs font-bold bg-red-600 hover:bg-red-500 text-white border border-red-300/40 transition cursor-pointer"
          title="Restart Quest"
        >
          🔄 <span class="hidden sm:inline">Restart</span>
        </button>
      </div>
    </header>

    <!-- Progress Bar -->
    <div id="progressBarBox" class="hidden-view mb-4 bg-emerald-950/85 border border-emerald-400/40 rounded-2xl px-4 py-3 shadow-md">
      <div class="flex items-center justify-between text-xs font-bold text-emerald-100 mb-1.5">
        <span id="progressLabel">Round 1 of 10</span>
        <span id="progressScore" class="text-amber-300">Gifts Unlocked: 0 / 10</span>
      </div>
      <div class="w-full h-3 bg-emerald-950 rounded-full overflow-hidden border border-emerald-500/40 p-0.5">
        <div
          id="progressFill"
          class="h-full w-0 rounded-full bg-gradient-to-r from-amber-400 via-yellow-300 to-emerald-400 transition-all duration-500"
        ></div>
      </div>
    </div>

    <!-- =====================================================================
         VIEW 1: VIP CHECK-IN GATE (NO <form> ELEMENT — ZERO RELOAD RISK)
         ===================================================================== -->
    <section id="gateView" class="festive-card animate-pop-in">
      <div class="w-full max-w-md mx-auto mb-5 rounded-2xl bg-gradient-to-r from-emerald-900 via-teal-900 to-emerald-950 border-2 border-amber-300/70 p-3.5 shadow-inner">
        <svg viewBox="0 0 360 115" class="w-full h-24 sm:h-28 overflow-visible" aria-label="Animated Secret Santa Cartoon Crew">
          <ellipse cx="180" cy="112" rx="185" ry="22" fill="#f8fafc" />
          <ellipse cx="70" cy="114" rx="95" ry="16" fill="#e2e8f0" />

          <polygon points="34,35 16,88 52,88" fill="#10b981" />
          <polygon points="34,52 12,96 56,96" fill="#059669" />
          <polygon points="326,38 308,90 344,90" fill="#10b981" />

          <!-- Waving Santa -->
          <g class="animate-float-bob">
            <ellipse cx="115" cy="84" rx="22" ry="20" fill="#dc2626" />
            <rect x="94" y="81" width="42" height="6" rx="2" fill="#1e293b" />
            <rect x="110" y="79" width="10" height="10" rx="2" fill="#fbbf24" />
            <g class="animate-wave-arm">
              <path d="M134 74 Q152 58 156 46" stroke="#dc2626" stroke-width="9" stroke-linecap="round" fill="none" />
              <circle cx="156" cy="45" r="5" fill="#ffffff" />
            </g>
            <circle cx="115" cy="54" r="14" fill="#fed7aa" />
            <path d="M101 55 Q115 78 129 55 Q122 61 115 61 Q108 61 101 55 Z" fill="#ffffff" />
            <circle cx="110" cy="51" r="1.8" fill="#1e293b" />
            <circle cx="120" cy="51" r="1.8" fill="#1e293b" />
            <path d="M101 46 Q115 24 131 46 Z" fill="#dc2626" />
            <rect x="99" y="43" width="32" height="6" rx="3" fill="#ffffff" />
            <circle cx="133" cy="39" r="4.5" fill="#ffffff" />
          </g>

          <!-- Rudolph Reindeer -->
          <g class="animate-float-bob" style="animation-delay: 0.5s;">
            <ellipse cx="185" cy="86" rx="18" ry="13" fill="#92400e" />
            <rect x="173" y="94" width="5" height="14" rx="2" fill="#78350f" />
            <rect x="192" y="94" width="5" height="14" rx="2" fill="#78350f" />
            <circle cx="199" cy="67" r="11" fill="#b45309" />
            <path d="M194 57 L190 43 M190 49 L185 46 M203 57 L208 43 M207 49 L212 46" stroke="#fde68a" stroke-width="2.5" stroke-linecap="round" />
            <circle cx="202" cy="64" r="1.8" fill="#1e293b" />
            <circle cx="210" cy="69" r="4.2" fill="#ef4444" class="animate-rudolph" />
          </g>

          <!-- Bouncing Gift Box -->
          <g class="animate-float-bob" style="animation-delay: 0.9s;">
            <rect x="242" y="64" width="38" height="34" rx="6" fill="#f59e0b" stroke="#fef3c7" stroke-width="2" />
            <rect x="258" y="64" width="6" height="34" fill="#dc2626" />
            <rect x="242" y="78" width="38" height="6" fill="#dc2626" />
            <path d="M261 64 C250 51, 245 62, 261 64 C277 62, 272 51, 261 64 Z" fill="#ef4444" />
            <text x="261" y="45" text-anchor="middle" font-size="13" fill="#fde047">✨🎁✨</text>
          </g>
        </svg>
      </div>

      <div class="text-center mb-6">
        <div class="inline-flex items-center gap-2 px-4 py-1 rounded-full bg-emerald-100 text-emerald-900 text-xs font-extrabold uppercase tracking-wider mb-3">
          <span>🎄</span>
          <span>North Pole VIP Verification</span>
          <span>🎅</span>
        </div>
        <h2 class="font-display font-extrabold text-2xl sm:text-3xl text-slate-900 mb-2">
          Unlock Your Secret Santa Adventure!
        </h2>
        <p class="text-sm sm:text-base text-slate-600 max-w-lg mx-auto">
          Enter your first name and date of birth below so Santa's elves know they are handing the sleigh keys to the right VIP!
        </p>
      </div>

      <div id="vipGateContainer" class="max-w-md mx-auto space-y-4">
        <div>
          <label for="vipNameInput" class="block text-xs font-extrabold uppercase tracking-wider text-slate-700 mb-1.5">
            Your First Name
          </label>
          <input
            id="vipNameInput"
            type="text"
            autocomplete="off"
            placeholder="Enter your first name..."
            class="festive-input"
          />
        </div>

        <div>
          <label for="vipDobInput" class="block text-xs font-extrabold uppercase tracking-wider text-slate-700 mb-1.5">
            Date of Birth
          </label>
          <input
            id="vipDobInput"
            type="date"
            class="festive-input"
          />
        </div>

        <div id="gateErrorBox" class="hidden-view p-3.5 rounded-2xl bg-red-50 border border-red-200 text-red-700 text-xs sm:text-sm font-semibold text-center"></div>

        <button id="startQuestBtn" type="button" class="btn-primary-emerald">
          🚀 Start Secret Santa Quest &amp; Music
        </button>

        <!-- Shareable QR Code for https://secretsanta-4jf4.onrender.com/ -->
        <div class="mt-5 p-4 rounded-2xl bg-emerald-50 border-2 border-emerald-200 text-center">
          <div class="text-xs font-extrabold uppercase tracking-wider text-emerald-900 mb-2">
            📲 Scan QR Code to Open on Your Phone
          </div>
          <div class="w-40 h-40 mx-auto bg-white p-2 rounded-2xl border border-emerald-300 shadow-sm flex items-center justify-center">
            <img
              src="/qr.png"
              alt="QR code for https://secretsanta-4jf4.onrender.com/"
              class="w-full h-full object-contain rounded-lg"
            />
          </div>
          <p class="text-xs font-semibold text-slate-600 mt-2.5 mb-1 break-all">
            https://secretsanta-4jf4.onrender.com/
          </p>
          <div class="flex items-center justify-center gap-3 text-xs font-bold">
            <a href="/qr.png" download="secret-santa-quest-qr.png" class="text-emerald-700 hover:underline">
              ⬇️ Download QR PNG
            </a>
            <span class="text-slate-300">|</span>
            <a href="/qr.svg" download="secret-santa-quest-qr.svg" class="text-emerald-700 hover:underline">
              📐 Download QR SVG
            </a>
          </div>
        </div>
      </div>
    </section>

    <!-- =====================================================================
         VIEW 2: DYNAMIC QUEST, ANIMATED CELEBRATIONS & FINALE STAGE
         ===================================================================== -->
    <main id="dynamicStage" class="hidden-view w-full"></main>

    <!-- Footer -->
    <footer class="w-full mt-6 text-center text-xs text-emerald-100/90">
      ✨ Crafted with holiday cheer, festive music &amp; snow-capped adventure ✨
    </footer>
  </div>

  <!-- Non-blocking Toast Banner -->
  <div id="toastBanner" role="status" aria-live="polite">
    <span id="toastMsg" class="text-xs sm:text-sm font-semibold">🎄 Ho Ho Ho!</span>
    <button
      id="toastDismissBtn"
      type="button"
      class="text-xs font-bold text-amber-300 hover:text-white px-2 py-1 rounded-lg cursor-pointer bg-transparent border-0"
    >
      OK
    </button>
  </div>

  <script>
    // =========================================================================
    // 1. GIFT REVEAL & WHATSAPP CONFIGURATION
    // =========================================================================
    const GIFT_CONFIG = {
      giftLink: 'https://www.amazon.in/g/7JQ2DUJ72GCHHKUF?ref=gc_yo',
      whatsappNumber: '918138992247',
      fullGreeting:
        'Merry Christmas! 🎄🎅 I completed the Secret Santa Holiday Quest! Here is my gift link: https://www.amazon.in/g/7JQ2DUJ72GCHHKUF?ref=gc_yo',
      qrGreeting:
        'Merry Christmas! Gift: https://www.amazon.in/g/7JQ2DUJ72GCHHKUF'
    };

    function getWhatsappGreetingUrl(shortForQr) {
      const msg = shortForQr ? GIFT_CONFIG.qrGreeting : GIFT_CONFIG.fullGreeting;
      return 'https://wa.me/' + GIFT_CONFIG.whatsappNumber + '?text=' + encodeURIComponent(msg);
    }

    // =========================================================================
    // 2. GITHUB REPOSITORY CARTOON SCENES (SERVED VIA PYTHON `/scene/<key>`)
    // =========================================================================
    const SHARED_SCENE_IMAGES = {
      biryani: {
        src: '/scene/biryani',
        alt: "Secret Santa's Biryani Stop Cartoon Scene",
        badge: "🍲 SECRET SANTA'S BIRYANI STOP!",
        caption: "Hot Mutton Biryani beats North Pole cookies every single time!"
      },
      cinema: {
        src: '/scene/cinema',
        alt: 'Secret Santa Blockbuster Cinema Cartoon Scene',
        badge: '🎬 TAKE 10/10 • BLOCKBUSTER!',
        caption: 'Lights, Camera, Snowfall — Superhit Hero Entry!'
      },
      gaming: {
        src: '/scene/gaming',
        alt: 'Secret Santa Champion Gaming & Sports Cartoon Scene',
        badge: '🏆 SECRET SANTA CHAMPION!',
        caption: 'Undefeated Champion of the Winter Wonderland Arena!'
      },
      ladakh: {
        src: '/scene/ladakh',
        alt: 'Secret Santa Ladakh Motorcycle Adventure Cartoon Scene',
        badge: '🏍️ LADAKH EXPEDITION!',
        caption: 'High-altitude thump & Christmas lights across snowy passes!'
      }
    };

    /**
     * Built-in animated cartoon SVG fallback if a scene image file has not
     * been uploaded to the GitHub repository yet.
     */
    function buildAnimatedCartoonFallbackSvg(sceneKey) {
      const propByScene = {
        biryani: {
          title: "SECRET SANTA'S BIRYANI STOP!",
          propSvg: `
            <ellipse cx="265" cy="148" rx="34" ry="18" fill="#b45309" />
            <ellipse cx="265" cy="136" rx="30" ry="9" fill="#fbbf24" />
            <path d="M252 122 Q247 108 255 96 M266 120 Q262 104 270 92 M278 122 Q274 108 282 96" stroke="#ffffff" stroke-width="2.5" stroke-linecap="round" fill="none" opacity="0.85" />
            <text x="265" y="176" text-anchor="middle" font-size="11" font-weight="800" fill="#fde047">MUTTON BIRYANI</text>
          `
        },
        cinema: {
          title: 'TAKE 10/10 • BLOCKBUSTER!',
          propSvg: `
            <rect x="236" y="106" width="54" height="42" rx="5" fill="#1e293b" stroke="#f8fafc" stroke-width="2" />
            <polygon points="236,106 290,94 292,103 238,115" fill="#f59e0b" />
            <text x="263" y="131" text-anchor="middle" font-size="9" font-weight="800" fill="#ffffff">TAKE 10/10</text>
            <text x="263" y="142" text-anchor="middle" font-size="8" font-weight="700" fill="#fde047">SUPERHIT!</text>
          `
        },
        gaming: {
          title: 'SECRET SANTA CHAMPION!',
          propSvg: `
            <path d="M248 104 L282 104 L276 130 L254 130 Z" fill="#fbbf24" />
            <rect x="261" y="130" width="8" height="14" fill="#f59e0b" />
            <rect x="251" y="144" width="28" height="7" rx="3" fill="#b45309" />
            <text x="265" y="121" text-anchor="middle" font-size="12">🏆</text>
          `
        },
        ladakh: {
          title: 'LADAKH SNOW EXPEDITION!',
          propSvg: `
            <circle cx="238" cy="148" r="14" fill="#1e293b" stroke="#94a3b8" stroke-width="3" />
            <circle cx="292" cy="148" r="14" fill="#1e293b" stroke="#94a3b8" stroke-width="3" />
            <path d="M238 148 L258 126 L282 126 L292 148" stroke="#dc2626" stroke-width="6" stroke-linecap="round" fill="none" />
            <circle cx="294" cy="124" r="6" fill="#fef08a" />
          `
        }
      };

      const item = propByScene[sceneKey] || propByScene.ladakh;
      return `
        <svg viewBox="0 0 360 200" class="w-full h-full">
          <defs>
            <linearGradient id="skyGrad" x1="0" y1="0" x2="0" y2="1">
              <stop offset="0%" stop-color="#065f46" />
              <stop offset="100%" stop-color="#022c22" />
            </linearGradient>
          </defs>
          <rect width="360" height="200" fill="url(#skyGrad)" />
          <polygon points="0,165 75,65 155,165" fill="#0f766e" />
          <polygon points="75,65 55,92 72,88 85,95 95,90" fill="#f8fafc" />
          <polygon points="185,165 275,55 360,165" fill="#115e59" />
          <polygon points="275,55 253,84 272,80 286,87 298,82" fill="#f8fafc" />
          <path d="M10 22 Q180 42 350 20" stroke="#e2e8f0" stroke-width="1.5" fill="none" />
          <rect x="45" y="25" width="14" height="10" fill="#3b82f6" />
          <rect x="70" y="28" width="14" height="10" fill="#f8fafc" />
          <rect x="95" y="30" width="14" height="10" fill="#ef4444" />
          <rect x="120" y="31" width="14" height="10" fill="#10b981" />
          <rect x="145" y="32" width="14" height="10" fill="#f59e0b" />
          <ellipse cx="180" cy="195" rx="210" ry="38" fill="#f8fafc" />

          <g class="animate-float-bob">
            <rect x="115" y="114" width="54" height="52" rx="16" fill="#dc2626" />
            <path d="M120 132 L164 132 M120 146 L164 146" stroke="#fde047" stroke-width="2.5" stroke-dasharray="5 4" />
            <g class="animate-wave-arm">
              <path d="M166 124 Q188 106 194 92" stroke="#dc2626" stroke-width="12" stroke-linecap="round" fill="none" />
              <circle cx="195" cy="90" r="6.5" fill="#f1c27d" />
            </g>
            <circle cx="142" cy="84" r="22" fill="#e0ac69" />
            <path d="M120 78 Q124 52 146 54 Q165 55 164 78 Q156 66 142 66 Q128 66 120 78 Z" fill="#1e1b18" />
            <path d="M123 86 Q126 105 142 106 Q158 105 161 86 Q155 96 142 96 Q129 96 123 86 Z" fill="#292524" />
            <path d="M134 91 Q142 98 150 91 Z" fill="#ffffff" />
            <circle cx="135" cy="80" r="2.3" fill="#1e1b18" />
            <circle cx="149" cy="80" r="2.3" fill="#1e293b" />
            <rect x="119" y="82" width="4" height="10" rx="2" fill="#ffffff" />
            <path d="M121 67 Q142 36 166 66 Z" fill="#dc2626" />
            <rect x="119" y="63" width="46" height="8" rx="4" fill="#ffffff" />
            <circle cx="169" cy="56" r="6" fill="#ffffff" />
          </g>

          <g class="animate-float-bob" style="animation-delay: 0.4s;">
            ${item.propSvg}
          </g>

          <rect x="75" y="6" width="210" height="20" rx="10" fill="rgba(2,44,34,0.85)" stroke="#fbbf24" stroke-width="1" />
          <text x="180" y="19" text-anchor="middle" font-size="10" font-weight="800" fill="#fde047">${item.title}</text>
        </svg>
      `;
    }

    // =========================================================================
    // 3. BUILT-IN WEB AUDIO HOLIDAY MUSIC JUKEBOX & CELEBRATION SOUNDS
    // =========================================================================
    const HolidayAudio = (function () {
      let ctx = null;
      let isPlaying = false;
      let loopTimer = null;
      let noteIndex = 0;
      let songIndex = 0;

      const N = {
        C4: 261.63, D4: 293.66, E4: 329.63, F4: 349.23, G4: 392.00, A4: 440.00, B4: 493.88,
        C5: 523.25, D5: 587.33, E5: 659.25, F5: 698.46, G5: 783.99, A5: 880.00, C6: 1046.50, R: 0
      };

      const SONGS = [
        {
          name: 'Jingle Bells',
          tempoMs: 250,
          notes: [
            [N.E5, 1], [N.E5, 1], [N.E5, 2],
            [N.E5, 1], [N.E5, 1], [N.E5, 2],
            [N.E5, 1], [N.G5, 1], [N.C5, 1.5], [N.D5, 0.5], [N.E5, 3], [N.R, 1],
            [N.F5, 1], [N.F5, 1], [N.F5, 1.5], [N.F5, 0.5],
            [N.F5, 1], [N.E5, 1], [N.E5, 1], [N.E5, 0.5], [N.E5, 0.5],
            [N.E5, 1], [N.D5, 1], [N.D5, 1], [N.E5, 1], [N.D5, 2], [N.G5, 2]
          ]
        },
        {
          name: 'We Wish You a Merry Christmas',
          tempoMs: 280,
          notes: [
            [N.D4, 1], [N.G4, 1], [N.G4, 0.5], [N.A4, 0.5], [N.G4, 0.5], [N.F4, 0.5],
            [N.E4, 1], [N.E4, 1], [N.E4, 1],
            [N.A4, 1], [N.A4, 0.5], [N.B4, 0.5], [N.A4, 0.5], [N.G4, 0.5],
            [N.F4, 1], [N.D4, 1], [N.D4, 1],
            [N.B4, 1], [N.B4, 0.5], [N.C5, 0.5], [N.B4, 0.5], [N.A4, 0.5],
            [N.G4, 1], [N.E4, 1], [N.D4, 0.5], [N.D4, 0.5],
            [N.E4, 1], [N.A4, 1], [N.F4, 1], [N.G4, 2.5], [N.R, 0.5]
          ]
        },
        {
          name: 'Deck the Halls',
          tempoMs: 240,
          notes: [
            [N.G5, 1.5], [N.F5, 0.5], [N.E5, 1], [N.D5, 1],
            [N.C5, 1], [N.D5, 1], [N.E5, 1], [N.C5, 1],
            [N.D5, 0.5], [N.E5, 0.5], [N.F5, 0.5], [N.D5, 0.5], [N.E5, 1.5], [N.D5, 0.5],
            [N.C5, 1], [N.B4, 1], [N.C5, 2]
          ]
        }
      ];

      function ensureContext() {
        if (!ctx) {
          const AudioCtx = window.AudioContext || window.webkitAudioContext;
          if (AudioCtx) ctx = new AudioCtx();
        }
        return ctx;
      }

      function resumeContextAsync() {
        const audio = ensureContext();
        if (!audio) return Promise.resolve(null);
        if (audio.state === 'suspended' || audio.state === 'interrupted') {
          return audio.resume().then(function () { return audio; }).catch(function () { return audio; });
        }
        return Promise.resolve(audio);
      }

      function playBellTone(freq, durationSec, volume, waveType) {
        const audio = ensureContext();
        if (!audio || !freq) return;
        if (audio.state === 'suspended') {
          audio.resume().catch(function () {});
        }
        const now = audio.currentTime + 0.01;
        const osc = audio.createOscillator();
        const overtone = audio.createOscillator();
        const gain = audio.createGain();
        const overGain = audio.createGain();

        osc.type = waveType || 'triangle';
        osc.frequency.setValueAtTime(freq, now);

        // Soft bell harmonic shimmer
        overtone.type = 'sine';
        overtone.frequency.setValueAtTime(freq * 2, now);

        gain.gain.setValueAtTime(0.001, now);
        gain.gain.linearRampToValueAtTime(volume, now + 0.025);
        gain.gain.exponentialRampToValueAtTime(0.0008, now + durationSec);

        overGain.gain.setValueAtTime(0.0005, now);
        overGain.gain.linearRampToValueAtTime(volume * 0.28, now + 0.015);
        overGain.gain.exponentialRampToValueAtTime(0.0005, now + Math.min(durationSec * 0.65, 0.25));

        osc.connect(gain);
        overtone.connect(overGain);
        gain.connect(audio.destination);
        overGain.connect(audio.destination);

        osc.start(now);
        overtone.start(now);
        osc.stop(now + durationSec + 0.04);
        overtone.stop(now + Math.min(durationSec * 0.65, 0.25) + 0.04);
      }

      function scheduleNextNote() {
        if (!isPlaying) return;
        const song = SONGS[songIndex];
        const entry = song.notes[noteIndex % song.notes.length];
        const freq = entry[0];
        const beats = entry[1];
        const stepMs = Math.max(120, song.tempoMs * beats);

        if (freq > 0) {
          playBellTone(freq, (stepMs / 1000) * 1.15, 0.11, 'triangle');
          playBellTone(freq * 0.5, (stepMs / 1000) * 1.1, 0.045, 'sine');
        }

        noteIndex++;
        loopTimer = setTimeout(scheduleNextNote, stepMs);
      }

      function startMusic() {
        if (isPlaying) {
          resumeContextAsync();
          updateMusicButtons();
          return;
        }
        isPlaying = true;
        noteIndex = 0;
        updateMusicButtons();
        resumeContextAsync().then(function (audio) {
          if (!isPlaying) return;
          if (!audio) {
            isPlaying = false;
            updateMusicButtons();
            showToast('⚠️ Web Audio is not supported on this browser.');
            return;
          }
          // Play an immediate welcoming chime note so the user hears feedback right away
          playBellTone(N.C5, 0.22, 0.11, 'triangle');
          if (loopTimer) clearTimeout(loopTimer);
          scheduleNextNote();
        });
      }

      function stopMusic() {
        isPlaying = false;
        if (loopTimer) {
          clearTimeout(loopTimer);
          loopTimer = null;
        }
        updateMusicButtons();
      }

      function toggleMusic() {
        if (isPlaying) {
          stopMusic();
        } else {
          startMusic();
        }
        return isPlaying;
      }

      function nextSong() {
        songIndex = (songIndex + 1) % SONGS.length;
        noteIndex = 0;
        if (!isPlaying) {
          startMusic();
        } else {
          if (loopTimer) clearTimeout(loopTimer);
          resumeContextAsync().then(function () {
            if (isPlaying) scheduleNextNote();
          });
        }
        return SONGS[songIndex].name;
      }

      function playCelebrationFanfare(isGrandFinale) {
        resumeContextAsync().then(function (audio) {
          if (!audio) return;
          const melody = isGrandFinale
            ? [
                [N.C5, 0.00, 0.20], [N.E5, 0.12, 0.20], [N.G5, 0.24, 0.20],
                [N.C6, 0.36, 0.38], [N.G5, 0.64, 0.20],
                [N.A5, 0.80, 0.22], [N.C6, 0.98, 0.70]
              ]
            : [
                [N.C5, 0.00, 0.18], [N.E5, 0.10, 0.18], [N.G5, 0.20, 0.20],
                [N.C6, 0.32, 0.45], [N.E5, 0.56, 0.18], [N.G5, 0.68, 0.52]
              ];

          melody.forEach(function (step) {
            const freq = step[0];
            const delay = step[1];
            const dur = step[2];
            const now = audio.currentTime + delay;

            const osc = audio.createOscillator();
            const gain = audio.createGain();
            osc.type = 'triangle';
            osc.frequency.setValueAtTime(freq, now);
            gain.gain.setValueAtTime(0.001, now);
            gain.gain.linearRampToValueAtTime(0.18, now + 0.025);
            gain.gain.exponentialRampToValueAtTime(0.001, now + dur);
            osc.connect(gain);
            gain.connect(audio.destination);
            osc.start(now);
            osc.stop(now + dur + 0.04);
          });
        });
      }

      function playFunnyOops() {
        resumeContextAsync().then(function (audio) {
          if (!audio) return;
          const now = audio.currentTime;
          const osc = audio.createOscillator();
          const gain = audio.createGain();
          osc.type = 'sawtooth';
          osc.frequency.setValueAtTime(320, now);
          osc.frequency.exponentialRampToValueAtTime(165, now + 0.28);
          gain.gain.setValueAtTime(0.09, now);
          gain.gain.exponentialRampToValueAtTime(0.001, now + 0.3);
          osc.connect(gain);
          gain.connect(audio.destination);
          osc.start(now);
          osc.stop(now + 0.32);
        });
      }

      function getCurrentSongName() {
        return SONGS[songIndex].name;
      }

      return {
        startMusic: startMusic,
        stopMusic: stopMusic,
        toggleMusic: toggleMusic,
        nextSong: nextSong,
        playCelebrationFanfare: playCelebrationFanfare,
        playFunnyOops: playFunnyOops,
        getCurrentSongName: getCurrentSongName,
        isPlaying: function () { return isPlaying; }
      };
    })();

    function updateMusicButtons() {
      const icon = document.getElementById('musicIcon');
      const text = document.getElementById('musicText');
      if (!icon || !text) return;
      if (HolidayAudio.isPlaying()) {
        icon.textContent = '🎶';
        text.textContent = 'Music: ON';
      } else {
        icon.textContent = '🎵';
        text.textContent = 'Play Music';
      }
    }

    // =========================================================================
    // 4. 10 HUMOROUS SECRET SANTA QUESTIONS (TAILORED TO HIS FAVORITES)
    // =========================================================================
    const QUEST_QUESTIONS = [
      {
        id: 1,
        category: '🏍️ Ladakh Highway Vibes',
        sceneKey: 'ladakh',
        question: 'Santa traded his sleigh for a Royal Enfield in Ladakh! What is his #1 rule at Khardung La pass?',
        options: [
          'Rev the thump & pack emergency hot Maggi + gifts',
          'Ask Rudolph to push the bike uphill in flip-flops',
          'Park on a glacier to argue with a grumpy yak'
        ],
        correctAnswer: 'Rev the thump & pack emergency hot Maggi + gifts',
        funnyWrongReaction: 'Haha! Even Rudolph refuses to push a bike at 18,000 feet—try the true biker wisdom!',
        joke: 'Why did Santa take a motorcycle to Ladakh? Because reindeer kept complaining about zero oxygen and demanded heated seats!'
      },
      {
        id: 2,
        category: '🍲 Culinary Emergency',
        sceneKey: 'biryani',
        question: 'You find a steaming clay handi of royal Mutton Biryani in the snow. What is the legally required first move?',
        options: [
          'Guard the aromatic handi & claim the best tender piece first',
          'Politely feed the entire handi to a passing penguin',
          'Wait 3 hours until the biryani turns into an ice cube'
        ],
        correctAnswer: 'Guard the aromatic handi & claim the best tender piece first',
        funnyWrongReaction: 'Sacrilege! Letting Mutton Biryani get cold in the snow is a North Pole felony—pick the real foodie answer!',
        joke: 'Santa tried putting salad in his stocking once, but the elves threatened to go on strike until he brought back Mutton Biryani!'
      },
      {
        id: 3,
        category: '🎬 Blockbuster Cinema',
        sceneKey: 'cinema',
        question: 'When a movie hits that epic mass-hero entry scene with thunderous background music, what happens?',
        options: [
          'Instant goosebumps, whistles & spilled popcorn everywhere',
          'Quietly pause the movie to reorganize spreadsheets',
          'Fall asleep right before the interval cliffhanger'
        ],
        correctAnswer: 'Instant goosebumps, whistles & spilled popcorn everywhere',
        funnyWrongReaction: 'No way! Nobody checks spreadsheets during a blockbuster hero entry—try again!',
        joke: 'Why did the elf bring a clapperboard to Christmas dinner? Because every time the Biryani arrived, he yelled "TAKE 10/10 — SUPERHIT!"'
      },
      {
        id: 4,
        category: '🎮 Pro Gamer Logic',
        sceneKey: 'gaming',
        question: 'It is 1:30 AM and you say "Just one last match before sleep." What actually happens?',
        options: [
          'You play 5 more matches until you win on a victory streak',
          'You immediately turn off the console mid-final-boss',
          'You politely let the opponent win out of holiday charity'
        ],
        correctAnswer: 'You play 5 more matches until you win on a victory streak',
        funnyWrongReaction: 'Nice try! Everybody knows "one last match" translates to "see you at sunrise"—pick the gamer truth!',
        joke: 'Santa asked for a PS5 controller for Christmas—not to play games, he just wanted to steer his sleigh with drift-free analog sticks!'
      },
      {
        id: 5,
        category: '🏍️ Mountain Navigator',
        sceneKey: 'ladakh',
        question: 'GPS says "No signal" in the middle of snowy prayer-flag mountains. How does a true rider navigate?',
        options: [
          'Follow the scenic winding road, prayer flags & chai stalls',
          'Ask a snowman for turn-by-turn satellite directions',
          'Turn around and ride straight back into Monday morning traffic'
        ],
        correctAnswer: 'Follow the scenic winding road, prayer flags & chai stalls',
        funnyWrongReaction: 'Snowmen have terrible Wi-Fi reception! Go with the true mountain explorer instinct!',
        joke: 'My motorcycle asked for a winter jacket in Ladakh, so I wrapped it in Christmas fairy lights—now it has +50 festive horsepower!'
      },
      {
        id: 6,
        category: '🍲 Spice & Aroma Science',
        sceneKey: 'biryani',
        question: 'What is the scientifically proven difference between regular rice and authentic Mutton Biryani?',
        options: [
          'Saffron, slow-cooked spices & pure happiness in every bite',
          'They are literally identical if you close your eyes',
          'Biryani is only meant to be admired from across the room'
        ],
        correctAnswer: 'Saffron, slow-cooked spices & pure happiness in every bite',
        funnyWrongReaction: 'Careful! Saying biryani is "regular rice" summons angry foodies worldwide—choose wisely!',
        joke: 'What do you call a snowman standing next to a hot pot of Mutton Biryani? A puddle with a huge smile!'
      },
      {
        id: 7,
        category: '🎬 Director Cut Trivia',
        sceneKey: 'cinema',
        question: 'If Secret Santa directed a movie starring you on a snowy gift mission, what would the genre be?',
        options: [
          'Action-Comedy Blockbuster with epic stunts & non-stop laughs',
          'A 4-hour silent documentary about watching paint dry',
          'A horror movie where Wi-Fi drops to 1 bar forever'
        ],
        correctAnswer: 'Action-Comedy Blockbuster with epic stunts & non-stop laughs',
        funnyWrongReaction: 'A silent paint-drying documentary?! The box office deserves an action-comedy smash hit!',
        joke: 'Even Rudolph refused to audition for the villain role—he said he only plays characters with shiny red noses and free popcorn!'
      },
      {
        id: 8,
        category: '🏆 Sports & Trophy Mode',
        sceneKey: 'gaming',
        question: 'When the match is tied in the final seconds and the trophy is on the line, what is your signature move?',
        options: [
          'Clutch play under pressure & celebrating like a champion',
          'Accidentally pressing the pause button and dropping the snack',
          'Blaming the snow for having high ping'
        ],
        correctAnswer: 'Clutch play under pressure & celebrating like a champion',
        funnyWrongReaction: 'Blaming the snow for high ping is classic, but we know you go full clutch champion mode!',
        joke: 'Why did the penguin wear earmuffs to the gaming tournament? Because your victory celebrations shook the whole igloo!'
      },
      {
        id: 9,
        category: '🍲 Secret Santa Pitstop',
        sceneKey: 'biryani',
        question: 'Two elves are sneaking forks toward your Secret Santa Biryani pot. How do you handle the situation?',
        options: [
          'Share a warm plate with the elves—Christmas spirit rules!',
          'Challenge them to a snowball duel at high noon',
          'Hide the entire handi inside Santa’s beard'
        ],
        correctAnswer: 'Share a warm plate with the elves—Christmas spirit rules!',
        funnyWrongReaction: 'Hiding hot biryani in Santa’s beard might cause a North Pole fire alarm—try the festive move!',
        joke: 'Elves work 364 days making toys, so one spoonful of Mutton Biryani gives them enough energy to wrap 10,000 gifts!'
      },
      {
        id: 10,
        category: '🎁 Final Gift Unlock',
        sceneKey: 'gaming',
        question: 'Final boss question! What happens right after you crush this 10th round of Secret Santa Quest?',
        options: [
          'You unlock your Christmas greeting, gift link & QR code!',
          'You have to shovel all the snow off the website manually',
          'Santa taxes 90% of your biryani for sleigh fuel'
        ],
        correctAnswer: 'You unlock your Christmas greeting, gift link & QR code!',
        funnyWrongReaction: 'Put the snow shovel down! You are one click away from your real Christmas gift!',
        joke: 'Congratulations! You officially beat Santa’s high score—even the reindeer are applauding with their hooves!'
      }
    ];

    // =========================================================================
    // 5. STATE, VALIDATION & SNOW / CONFETTI EFFECTS
    // =========================================================================
    const state = {
      screen: 'gate',
      currentIndex: 0,
      score: 0,
      currentShuffledOptions: [],
      wrongMessage: ''
    };

    const gateView = document.getElementById('gateView');
    const dynamicStage = document.getElementById('dynamicStage');
    const progressBarBox = document.getElementById('progressBarBox');
    const progressLabel = document.getElementById('progressLabel');
    const progressScore = document.getElementById('progressScore');
    const progressFill = document.getElementById('progressFill');
    const snowLayer = document.getElementById('snowLayer');
    const confettiLayer = document.getElementById('confettiLayer');
    const toastBanner = document.getElementById('toastBanner');
    const toastMsg = document.getElementById('toastMsg');
    let toastTimer = null;

    function shuffleArray(items) {
      const copy = items.slice();
      for (let i = copy.length - 1; i > 0; i--) {
        const j = Math.floor(Math.random() * (i + 1));
        const temp = copy[i];
        copy[i] = copy[j];
        copy[j] = temp;
      }
      return copy;
    }

    function isValidName(raw) {
      const cleaned = (raw || '').toLowerCase().replace(/[^a-z]/g, '');
      if (!cleaned) return false;
      const accepted = ['rajah', 'raja', 'rajaah', 'rajaahpk', 'rajahpk'];
      return accepted.some(function (token) {
        return cleaned === token || cleaned.indexOf('raja') === 0;
      });
    }

    function isValidBirthday(raw) {
      const val = (raw || '').trim().toLowerCase();
      if (!val) return false;
      if (val === '1990-07-10') return true;
      const normalized = val.replace(/[,./-]/g, ' ').replace(/\s+/g, ' ').trim();
      const validPatterns = [
        '24 09 1999', '24 9 1999', '09 24 1999', '9 24 1999',
        '1999 09 24', '1999 9 24', '24 september 1999', '24 sep 1999',
        'september 24 1999', 'sep 24 1999', '24th september 1999', 'september 24th 1999'
      ];
      return validPatterns.indexOf(normalized) !== -1;
    }

    function showToast(message) {
      toastMsg.textContent = message;
      toastBanner.classList.add('toast-visible');
      if (toastTimer) clearTimeout(toastTimer);
      toastTimer = setTimeout(function () {
        toastBanner.classList.remove('toast-visible');
      }, 3200);
    }

    function initSnow() {
      const flakes = ['❄', '❅', '✦', '•'];
      const total = window.innerWidth < 640 ? 22 : 36;
      snowLayer.innerHTML = '';
      for (let i = 0; i < total; i++) {
        const span = document.createElement('span');
        span.className = 'snowflake';
        span.textContent = flakes[i % flakes.length];
        span.style.left = ((i * 100) / total + (Math.random() * 3 - 1.5)) + '%';
        span.style.fontSize = (12 + Math.random() * 12) + 'px';
        span.style.animationDuration = (8 + Math.random() * 9) + 's';
        span.style.animationDelay = (-(Math.random() * 12)) + 's';
        span.style.setProperty('--drift', ((Math.random() > 0.5 ? 1 : -1) * (25 + Math.random() * 45)) + 'px');
        snowLayer.appendChild(span);
      }
    }

    function burstConfetti() {
      confettiLayer.innerHTML = '';
      const colors = ['#F59E0B', '#EF4444', '#10B981', '#FBBF24', '#38BDF8', '#F43F5E'];
      for (let i = 0; i < 65; i++) {
        const piece = document.createElement('div');
        piece.className = 'confetti-piece';
        piece.style.left = (Math.random() * 100) + '%';
        piece.style.width = (7 + Math.random() * 7) + 'px';
        piece.style.height = (9 + Math.random() * 9) + 'px';
        piece.style.backgroundColor = colors[i % colors.length];
        piece.style.setProperty('--dur', (2.2 + Math.random() * 1.8) + 's');
        piece.style.setProperty('--cx', ((Math.random() - 0.5) * 220) + 'px');
        piece.style.animationDelay = (Math.random() * 0.4) + 's';
        confettiLayer.appendChild(piece);
      }
      setTimeout(function () {
        confettiLayer.innerHTML = '';
      }, 4500);
    }

    // =========================================================================
    // 6. PURE-JS QR MATRIX GENERATOR (SINGLE <canvas>, ZERO EXTERNAL APIS)
    // =========================================================================
    function drawQrToCanvas(canvas, text) {
      if (!canvas || !text) return false;
      try {
        const dataBytes = Array.from(new TextEncoder().encode(text));
        const VERSIONS = [
          { v: 1, size: 21, data: 19, blocks: 1, ec: 7, align: [] },
          { v: 2, size: 25, data: 34, blocks: 1, ec: 10, align: [6, 18] },
          { v: 3, size: 29, data: 55, blocks: 1, ec: 15, align: [6, 22] },
          { v: 4, size: 33, data: 80, blocks: 1, ec: 20, align: [6, 26] },
          { v: 5, size: 37, data: 108, blocks: 1, ec: 26, align: [6, 30] },
          { v: 6, size: 41, data: 136, blocks: 2, ec: 18, align: [6, 34] }
        ];
        const ver = VERSIONS.find(function (item) {
          return dataBytes.length + 2 <= item.data;
        });
        if (!ver) return false;

        const EXP = new Uint8Array(512);
        const LOG = new Uint8Array(256);
        let x = 1;
        for (let i = 0; i < 255; i++) {
          EXP[i] = x;
          LOG[x] = i;
          x <<= 1;
          if (x & 256) x ^= 285;
        }
        for (let i = 255; i < 512; i++) {
          EXP[i] = EXP[i - 255];
        }

        const gfMul = function (a, b) {
          return a === 0 || b === 0 ? 0 : EXP[LOG[a] + LOG[b]];
        };
        let gen = [1];
        for (let i = 0; i < ver.ec; i++) {
          const next = new Array(gen.length + 1).fill(0);
          for (let j = 0; j < gen.length; j++) {
            next[j] ^= gen[j];
            next[j + 1] ^= gfMul(gen[j], EXP[i]);
          }
          gen = next;
        }

        const bits = [];
        const pushBits = function (val, len) {
          for (let i = len - 1; i >= 0; i--) {
            bits.push((val >> i) & 1);
          }
        };
        pushBits(4, 4);
        pushBits(dataBytes.length, 8);
        dataBytes.forEach(function (b) { pushBits(b, 8); });
        pushBits(0, Math.min(4, ver.data * 8 - bits.length));
        while (bits.length % 8 !== 0) bits.push(0);

        const codewords = [];
        for (let i = 0; i < bits.length; i += 8) {
          let byte = 0;
          for (let b = 0; b < 8; b++) {
            byte = (byte << 1) | bits[i + b];
          }
          codewords.push(byte);
        }

        const pads = [236, 17];
        let pIdx = 0;
        while (codewords.length < ver.data) {
          codewords.push(pads[pIdx % 2]);
          pIdx++;
        }

        const numBlocks = ver.blocks;
        const blockDataLen = ver.data / numBlocks;
        const dataBlocks = [];
        const ecBlocks = [];
        for (let bIdx = 0; bIdx < numBlocks; bIdx++) {
          const block = codewords.slice(bIdx * blockDataLen, (bIdx + 1) * blockDataLen);
          dataBlocks.push(block);
          const rem = new Array(ver.ec).fill(0);
          for (let i = 0; i < block.length; i++) {
            const factor = block[i] ^ rem[0];
            rem.shift();
            rem.push(0);
            for (let j = 0; j < ver.ec; j++) {
              rem[j] ^= gfMul(gen[j + 1], factor);
            }
          }
          ecBlocks.push(rem);
        }

        const fullCodewords = [];
        for (let i = 0; i < blockDataLen; i++) {
          for (let bIdx = 0; bIdx < numBlocks; bIdx++) {
            fullCodewords.push(dataBlocks[bIdx][i]);
          }
        }
        for (let i = 0; i < ver.ec; i++) {
          for (let bIdx = 0; bIdx < numBlocks; bIdx++) {
            fullCodewords.push(ecBlocks[bIdx][i]);
          }
        }

        const N = ver.size;
        const grid = Array.from({ length: N }, function () { return new Int8Array(N).fill(-1); });
        const isFunc = Array.from({ length: N }, function () { return new Uint8Array(N); });

        const setMod = function (r, c, val, func) {
          if (r >= 0 && r < N && c >= 0 && c < N) {
            grid[r][c] = val ? 1 : 0;
            if (func) isFunc[r][c] = 1;
          }
        };

        const placeFinder = function (r0, c0) {
          for (let r = -1; r <= 7; r++) {
            for (let c = -1; c <= 7; c++) {
              const inBox = r >= 0 && r <= 6 && c >= 0 && c <= 6;
              const dark =
                inBox &&
                (r === 0 || r === 6 || c === 0 || c === 6 || (r >= 2 && r <= 4 && c >= 2 && c <= 4));
              setMod(r0 + r, c0 + c, dark, true);
            }
          }
        };
        placeFinder(0, 0);
        placeFinder(0, N - 7);
        placeFinder(N - 7, 0);

        if (ver.align.length >= 2) {
          const a1 = ver.align[1];
          for (let r = -2; r <= 2; r++) {
            for (let c = -2; c <= 2; c++) {
              const dark = Math.max(Math.abs(r), Math.abs(c)) !== 1;
              setMod(a1 + r, a1 + c, dark, true);
            }
          }
        }

        for (let i = 8; i < N - 8; i++) {
          setMod(6, i, i % 2 === 0, true);
          setMod(i, 6, i % 2 === 0, true);
        }
        setMod(N - 8, 8, 1, true);

        for (let i = 0; i < 9; i++) {
          if (i !== 6) {
            isFunc[8][i] = 1;
            isFunc[i][8] = 1;
          }
        }
        for (let i = 0; i < 8; i++) {
          isFunc[8][N - 1 - i] = 1;
          isFunc[N - 1 - i][8] = 1;
        }

        const allBits = [];
        fullCodewords.forEach(function (cw) {
          for (let b = 7; b >= 0; b--) {
            allBits.push((cw >> b) & 1);
          }
        });

        let bitIdx = 0;
        let dirUp = true;
        for (let col = N - 1; col > 0; col -= 2) {
          if (col === 6) col--;
          for (let step = 0; step < N; step++) {
            const r = dirUp ? N - 1 - step : step;
            for (let dx = 0; dx < 2; dx++) {
              const c = col - dx;
              if (!isFunc[r][c]) {
                const rawBit = bitIdx < allBits.length ? allBits[bitIdx++] : 0;
                const masked = rawBit ^ ((r + c) % 2 === 0 ? 1 : 0);
                grid[r][c] = masked;
              }
            }
          }
          dirUp = !dirUp;
        }

        const fmt = 30660;
        const fmtCoords1 = [
          [8, 0], [8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 7], [8, 8],
          [7, 8], [5, 8], [4, 8], [3, 8], [2, 8], [1, 8], [0, 8]
        ];
        const fmtCoords2 = [
          [N - 1, 8], [N - 2, 8], [N - 3, 8], [N - 4, 8], [N - 5, 8], [N - 6, 8], [N - 7, 8],
          [8, N - 8], [8, N - 7], [8, N - 6], [8, N - 5], [8, N - 4], [8, N - 3], [8, N - 2], [8, N - 1]
        ];
        for (let i = 0; i < 15; i++) {
          const bit = (fmt >> (14 - i)) & 1;
          const r1 = fmtCoords1[i][0], c1 = fmtCoords1[i][1];
          const r2 = fmtCoords2[i][0], c2 = fmtCoords2[i][1];
          grid[r1][c1] = bit;
          grid[r2][c2] = bit;
        }

        const quiet = 3;
        const scale = 6;
        const pxSize = (N + quiet * 2) * scale;
        canvas.width = pxSize;
        canvas.height = pxSize;
        const ctx = canvas.getContext('2d');
        ctx.fillStyle = '#ffffff';
        ctx.fillRect(0, 0, pxSize, pxSize);
        ctx.fillStyle = '#064e3b';
        for (let r = 0; r < N; r++) {
          for (let c = 0; c < N; c++) {
            if (grid[r][c] === 1) {
              ctx.fillRect((c + quiet) * scale, (r + quiet) * scale, scale, scale);
            }
          }
        }
        return true;
      } catch (err) {
        return false;
      }
    }

    // =========================================================================
    // 7. VIEW RENDERING CONTROLLERS
    // =========================================================================
    function updateProgressUI() {
      if (state.screen === 'gate') {
        progressBarBox.classList.add('hidden-view');
        return;
      }
      progressBarBox.classList.remove('hidden-view');
      const total = QUEST_QUESTIONS.length;
      const pct = Math.round((state.score / total) * 100);
      progressLabel.textContent =
        state.screen === 'finale'
          ? 'All 10 Rounds Complete!'
          : 'Round ' + (state.currentIndex + 1) + ' of ' + total;
      progressScore.textContent = 'Gifts Unlocked: ' + state.score + ' / ' + total;
      progressFill.style.width = pct + '%';
    }

    function render() {
      updateProgressUI();
      if (state.screen === 'gate') {
        gateView.classList.remove('hidden-view');
        dynamicStage.classList.add('hidden-view');
        dynamicStage.innerHTML = '';
        return;
      }

      gateView.classList.add('hidden-view');
      dynamicStage.classList.remove('hidden-view');

      if (state.screen === 'question') {
        renderQuestionScreen();
      } else if (state.screen === 'celebration') {
        renderCelebrationScreen();
      } else if (state.screen === 'finale') {
        renderFinaleScreen();
      }
    }

    function renderQuestionScreen() {
      const q = QUEST_QUESTIONS[state.currentIndex];
      const letters = ['A', 'B', 'C'];

      dynamicStage.innerHTML = `
        <div class="festive-card animate-pop-in">
          <div class="flex flex-wrap items-center justify-between gap-2 mb-4">
            <span class="inline-flex items-center px-3.5 py-1 rounded-full text-xs font-extrabold bg-emerald-100 text-emerald-900 border border-emerald-200">
              ${q.category}
            </span>
            <span class="text-xs font-bold text-slate-500">
              No negative points &bull; Pure holiday fun!
            </span>
          </div>

          <h2 class="font-display font-extrabold text-xl sm:text-2xl text-slate-900 leading-snug mb-5">
            ${q.question}
          </h2>

          <div class="space-y-3">
            ${state.currentShuffledOptions
              .map(function (optText, idx) {
                return `
                  <button
                    type="button"
                    data-option-index="${idx}"
                    class="option-card-btn"
                  >
                    <span class="w-9 h-9 rounded-xl bg-emerald-100 text-emerald-900 font-display font-extrabold text-sm flex items-center justify-center shrink-0">
                      ${letters[idx]}
                    </span>
                    <span class="font-semibold text-sm sm:text-base text-slate-800">
                      ${optText}
                    </span>
                  </button>
                `;
              })
              .join('')}
          </div>

          <div class="${state.wrongMessage ? '' : 'hidden-view'} mt-5 p-4 rounded-2xl bg-amber-50 border-2 border-amber-300 text-amber-950 text-xs sm:text-sm font-semibold animate-shake">
            😄 ${state.wrongMessage}
          </div>
        </div>
      `;

      document.querySelectorAll('.option-card-btn').forEach(function (btn) {
        btn.addEventListener('click', function () {
          HolidayAudio.startMusic();
          const idx = Number(btn.getAttribute('data-option-index'));
          const chosen = state.currentShuffledOptions[idx];

          if (chosen === q.correctAnswer) {
            state.wrongMessage = '';
            state.score = Math.max(state.score, state.currentIndex + 1);
            HolidayAudio.playCelebrationFanfare(false);
            burstConfetti();
            state.screen = 'celebration';
            render();
          } else {
            HolidayAudio.playFunnyOops();
            state.wrongMessage = q.funnyWrongReaction;
            renderQuestionScreen();
          }
        });
      });
    }

    function renderCelebrationScreen() {
      const q = QUEST_QUESTIONS[state.currentIndex];
      const scene = SHARED_SCENE_IMAGES[q.sceneKey] || SHARED_SCENE_IMAGES.ladakh;
      const isLast = state.currentIndex === QUEST_QUESTIONS.length - 1;

      dynamicStage.innerHTML = `
        <div class="festive-card animate-pop-in text-center">
          <div class="inline-flex items-center gap-2 px-4 py-1 rounded-full bg-emerald-600 text-white text-xs font-extrabold uppercase tracking-wider mb-3 shadow-sm">
            <span>🎉</span>
            <span>Woohoo! Round ${state.currentIndex + 1} Cleared!</span>
            <span>🎶</span>
          </div>

          <h2 class="font-display font-extrabold text-xl sm:text-2xl text-slate-900 mb-3">
            ${scene.badge}
          </h2>

          <!-- Animated Cartoon Showcase Stage (Loads directly from your GitHub repo!) -->
          <div class="relative w-full max-w-xl mx-auto rounded-3xl overflow-hidden border-4 border-amber-300 shadow-xl bg-emerald-950 mb-4 aspect-video flex items-center justify-center">
            <img
              id="celebrationCartoonImg"
              src="${scene.src}"
              alt="${scene.alt}"
              class="w-full h-full object-cover animate-ken-burns"
            />
            <div id="cartoonFallbackCard" class="hidden-view w-full h-full">
              ${buildAnimatedCartoonFallbackSvg(q.sceneKey)}
            </div>
            <div class="absolute bottom-3 right-3 px-3 py-1 rounded-full bg-emerald-950/90 text-amber-300 text-xs font-extrabold border border-amber-300/60">
              🎄 ${scene.caption}
            </div>
          </div>

          <!-- Funny Joke Box -->
          <div class="max-w-xl mx-auto p-4 sm:p-5 rounded-2xl bg-gradient-to-r from-amber-50 via-yellow-50 to-emerald-50 border-2 border-amber-200 text-left mb-6">
            <div class="text-xs font-extrabold uppercase tracking-wider text-amber-800 mb-1">
              😂 Santa's Comedy Corner
            </div>
            <p class="text-sm sm:text-base font-semibold text-slate-800 leading-relaxed m-0">
              ${q.joke}
            </p>
          </div>

          <button id="nextRoundBtn" type="button" class="btn-primary-red">
            ${isLast ? '🎁 Unwrap My Final Secret Santa Gift!' : '➡️ Next Round (' + (state.currentIndex + 2) + ' of ' + QUEST_QUESTIONS.length + ')'}
          </button>
        </div>
      `;

      const imgEl = document.getElementById('celebrationCartoonImg');
      const fallbackEl = document.getElementById('cartoonFallbackCard');
      if (imgEl) {
        imgEl.addEventListener('error', function () {
          imgEl.classList.add('hidden-view');
          if (fallbackEl) fallbackEl.classList.remove('hidden-view');
        });
      }

      document.getElementById('nextRoundBtn').addEventListener('click', function () {
        HolidayAudio.startMusic();
        if (isLast) {
          HolidayAudio.playCelebrationFanfare(true);
          burstConfetti();
          state.screen = 'finale';
        } else {
          state.currentIndex += 1;
          state.wrongMessage = '';
          state.currentShuffledOptions = shuffleArray(QUEST_QUESTIONS[state.currentIndex].options);
          state.screen = 'question';
        }
        render();
      });
    }

    function renderFinaleScreen() {
      const fullWhatsappUrl = getWhatsappGreetingUrl(false);
      const qrWhatsappUrl = getWhatsappGreetingUrl(true);

      dynamicStage.innerHTML = `
        <div class="festive-card animate-pop-in text-center">
          <div class="inline-flex items-center gap-2 px-4 py-1 rounded-full bg-emerald-100 text-emerald-900 text-xs font-extrabold uppercase tracking-wider mb-3">
            <span>🎄</span>
            <span>Merry Christmas, Rajah!</span>
            <span>❤️</span>
          </div>

          <h2 class="font-display font-extrabold text-2xl sm:text-4xl text-slate-900 mb-3">
            You Unlocked Your Secret Santa Gift!
          </h2>

          <p class="text-sm sm:text-base text-slate-600 max-w-xl mx-auto mb-6">
            Wishing you a joyful Christmas filled with endless Ladakh rides, blockbuster movies, victorious games, and legendary Mutton Biryani feasts!
          </p>

          <!-- Direct Amazon Gift Hyperlink -->
          <div class="max-w-lg mx-auto p-5 rounded-2xl bg-gradient-to-r from-amber-50 via-yellow-50 to-amber-50 border-2 border-amber-300 mb-6">
            <div class="text-xs font-extrabold uppercase tracking-wider text-amber-800 mb-2">
              🎁 Your Christmas Gift Link
            </div>
            <a
              href="${GIFT_CONFIG.giftLink}"
              target="_blank"
              rel="noopener noreferrer"
              class="btn-primary-red"
            >
              <span>🛍️ Open Your Gift on Amazon</span>
            </a>
          </div>

          <!-- Single Scannable WhatsApp QR Code -->
          <div class="max-w-md mx-auto p-5 rounded-3xl bg-emerald-50 border-2 border-emerald-300 mb-6">
            <div class="text-xs font-extrabold uppercase tracking-wider text-emerald-900 mb-2">
              📱 Scan QR Code to Send Christmas Greeting on WhatsApp
            </div>
            <div class="w-52 h-52 mx-auto bg-white p-3 rounded-2xl border border-emerald-200 shadow-sm flex items-center justify-center">
              <canvas id="whatsappQrCanvas" class="w-full h-full object-contain rounded-lg"></canvas>
              <img
                id="whatsappQrFallbackImg"
                src="/wa-qr.png"
                alt="WhatsApp Christmas Greeting QR Code for +91-8138992247"
                class="hidden-view w-full h-full object-contain rounded-lg"
              />
            </div>
            <p class="text-xs text-slate-600 mt-3">
              Scanning opens WhatsApp to <span class="font-bold text-slate-800">+91-8138992247</span> with your Christmas greeting &amp; gift link pre-filled.
            </p>
            <a
              href="${fullWhatsappUrl}"
              target="_blank"
              rel="noopener noreferrer"
              class="inline-flex items-center justify-center gap-2 mt-3 px-5 py-2.5 rounded-xl bg-emerald-600 hover:bg-emerald-700 text-white font-bold text-xs sm:text-sm shadow-sm no-underline"
            >
              <span>💬 Open WhatsApp Message Directly</span>
            </a>
          </div>

          <button
            id="replayQuestBtn"
            type="button"
            class="px-5 py-2.5 rounded-xl text-xs sm:text-sm font-bold bg-slate-100 hover:bg-slate-200 text-slate-700 border-0 cursor-pointer"
          >
            🔄 Play Quest Again
          </button>
        </div>
      `;

      const qrCanvas = document.getElementById('whatsappQrCanvas');
      const fallbackImg = document.getElementById('whatsappQrFallbackImg');
      const qrOk = drawQrToCanvas(qrCanvas, qrWhatsappUrl);
      if (!qrOk) {
        if (qrCanvas) qrCanvas.classList.add('hidden-view');
        if (fallbackImg) {
          fallbackImg.src = '/wa-qr.png?t=' + Date.now();
          fallbackImg.classList.remove('hidden-view');
        }
      }

      document.getElementById('replayQuestBtn').addEventListener('click', function () {
        state.screen = 'gate';
        state.currentIndex = 0;
        state.score = 0;
        state.wrongMessage = '';
        render();
      });
    }

    // =========================================================================
    // 8. VIP GATE & GLOBAL EVENT LISTENERS
    // =========================================================================
    const vipNameInput = document.getElementById('vipNameInput');
    const vipDobInput = document.getElementById('vipDobInput');
    const gateErrorBox = document.getElementById('gateErrorBox');
    const startQuestBtn = document.getElementById('startQuestBtn');

    function handleGateUnlock() {
      HolidayAudio.startMusic();

      const nameOk = isValidName(vipNameInput.value);
      const dobOk = isValidBirthday(vipDobInput.value);

      if (!nameOk || !dobOk) {
        HolidayAudio.playFunnyOops();
        gateErrorBox.textContent =
          '🎅 Ho Ho Hold on! Santa’s VIP list says that name or birth date doesn’t match our Secret Santa recipient. Double-check and try again!';
        gateErrorBox.classList.remove('hidden-view');
        gateErrorBox.classList.remove('animate-shake');
        void gateErrorBox.offsetWidth;
        gateErrorBox.classList.add('animate-shake');
        return;
      }

      gateErrorBox.classList.add('hidden-view');
      HolidayAudio.playCelebrationFanfare(false);
      burstConfetti();
      state.currentIndex = 0;
      state.score = 0;
      state.wrongMessage = '';
      state.currentShuffledOptions = shuffleArray(QUEST_QUESTIONS[0].options);
      state.screen = 'question';
      render();
      showToast('🎶 Now playing: ' + HolidayAudio.getCurrentSongName() + '!');
    }

    startQuestBtn.addEventListener('click', handleGateUnlock);

    [vipNameInput, vipDobInput].forEach(function (inp) {
      inp.addEventListener('keydown', function (e) {
        if (e.key === 'Enter') {
          e.preventDefault();
          handleGateUnlock();
        }
      });
    });

    document.getElementById('musicToggleBtn').addEventListener('click', function () {
      const playing = HolidayAudio.toggleMusic();
      showToast(
        playing
          ? '🎶 Playing: ' + HolidayAudio.getCurrentSongName()
          : '🔇 Christmas music paused.'
      );
    });

    document.getElementById('nextSongBtn').addEventListener('click', function () {
      const songName = HolidayAudio.nextSong();
      showToast('🎄 Switched melody to: ' + songName);
    });

    document.getElementById('resetQuestBtn').addEventListener('click', function () {
      state.screen = 'gate';
      state.currentIndex = 0;
      state.score = 0;
      state.wrongMessage = '';
      render();
      showToast('🔄 Quest reset to North Pole VIP check-in!');
    });

    document.getElementById('toastDismissBtn').addEventListener('click', function () {
      toastBanner.classList.remove('toast-visible');
    });

    function unlockAudioOnFirstGesture() {
      HolidayAudio.startMusic();
      document.removeEventListener('pointerdown', unlockAudioOnFirstGesture);
      document.removeEventListener('keydown', unlockAudioOnFirstGesture);
    }
    document.addEventListener('pointerdown', unlockAudioOnFirstGesture);
    document.addEventListener('keydown', unlockAudioOnFirstGesture);

    window.addEventListener('resize', initSnow);

    // Initialize snow on load
    initSnow();
  </script>
</body>
</html>
"""


class SecretSantaRequestHandler(BaseHTTPRequestHandler):
    """HTTP request handler serving the Secret Santa web app and repo images."""

    def log_message(self, format_str, *args):
        # Clean concise server logs for Render.com console
        print(f"[SecretSanta] {self.address_string()} - {format_str % args}")

    def _send_bytes(self, status_code: int, content_type: str, body: bytes, cache_seconds: int = 0):
        self.send_response(status_code)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        if cache_seconds > 0:
            self.send_header("Cache-Control", f"public, max-age={cache_seconds}")
        else:
            self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        parsed = urlparse(self.path)
        req_path = unquote(parsed.path)

        # 1. Main interactive Secret Santa Holiday Quest page
        if req_path in ("/", "/index.html"):
            self._send_bytes(200, "text/html; charset=utf-8", HTML_PAGE.encode("utf-8"))
            return

        # 2. Health check endpoint for Render.com
        if req_path == "/health":
            payload = json.dumps({"status": "ok", "app": "Secret Santa Holiday Quest"}).encode("utf-8")
            self._send_bytes(200, "application/json; charset=utf-8", payload)
            return

        # 2b. Scannable QR code endpoints for https://secretsanta-4jf4.onrender.com/ and WhatsApp greeting
        if req_path == "/qr.png":
            png_bytes = render_qr_png_bytes(RENDER_QUEST_URL, scale=8, quiet=4)
            if png_bytes:
                self._send_bytes(200, "image/png", png_bytes, cache_seconds=86400)
                return

        if req_path == "/qr.svg":
            svg_text = render_qr_svg_string(RENDER_QUEST_URL, quiet=4)
            if svg_text:
                self._send_bytes(200, "image/svg+xml; charset=utf-8", svg_text.encode("utf-8"), cache_seconds=86400)
                return

        if req_path == "/wa-qr.png":
            from urllib.parse import quote
            wa_url = (
                "https://wa.me/918138992247?text="
                + quote("Merry Christmas! Gift: https://www.amazon.in/g/7JQ2DUJ72GCHHKUF")
            )
            png_bytes = render_qr_png_bytes(wa_url, scale=8, quiet=4)
            if png_bytes:
                self._send_bytes(200, "image/png", png_bytes, cache_seconds=3600)
                return

        # 3. Cartoon scene image route (`/scene/biryani`, `/scene/cinema`, `/scene/gaming`, `/scene/ladakh`)
        if req_path.startswith("/scene/"):
            scene_key = req_path[len("/scene/"):].strip().lower()
            img_path = find_scene_image(scene_key)
            if img_path:
                mime_type, _ = mimetypes.guess_type(img_path)
                try:
                    with open(img_path, "rb") as f:
                        data = f.read()
                    self._send_bytes(200, mime_type or "image/png", data, cache_seconds=3600)
                    return
                except OSError:
                    pass
            self._send_bytes(404, "text/plain; charset=utf-8", b"Scene image not uploaded yet")
            return

        # 4. Direct image file route (e.g., `/biryani.png` or `/images/ladakh.png`)
        static_img = find_safe_static_image(req_path)
        if static_img:
            mime_type, _ = mimetypes.guess_type(static_img)
            try:
                with open(static_img, "rb") as f:
                    data = f.read()
                self._send_bytes(200, mime_type or "image/png", data, cache_seconds=3600)
                return
            except OSError:
                pass

        self._send_bytes(404, "text/plain; charset=utf-8", b"Not Found")


def run_server():
    """Start the multi-threaded Python HTTP server on Render's assigned PORT."""
    port = int(os.environ.get("PORT", "10000"))
    server = ThreadingHTTPServer(("0.0.0.0", port), SecretSantaRequestHandler)
    print(f"🎄 Secret Santa Holiday Quest running on http://0.0.0.0:{port}")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down Secret Santa server...")
        server.server_close()


if __name__ == "__main__":
    run_server()
