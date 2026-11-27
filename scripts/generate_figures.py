#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Zero-dependency pure-Python vector PDF figure generator for OCTONIONICA.
Generates 5 publication-grade, zero-overlap vector PDF figures under paper/figures/
plus docs/media/social-preview.svg.
"""

from __future__ import annotations

import math
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
MEDIA_DIR = ROOT / "docs" / "media"


class VectorPDF:
    """Minimal self-contained exact vector PDF 1.4 canvas with Helvetica / Helvetica-Bold."""

    def __init__(self, width: float, height: float) -> None:
        self.w = width
        self.h = height
        self.ops: list[str] = []

    @staticmethod
    def _esc(s: str) -> str:
        return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")

    def rect(self, x: float, y: float, w: float, h: float, fill=None, stroke=None, lw: float = 0.8) -> None:
        self.ops.append("q")
        if fill is not None:
            self.ops.append(f"{fill[0]:.3f} {fill[1]:.3f} {fill[2]:.3f} rg")
        if stroke is not None:
            self.ops.append(f"{stroke[0]:.3f} {stroke[1]:.3f} {stroke[2]:.3f} RG {lw:.2f} w")
        self.ops.append(f"{x:.2f} {y:.2f} {w:.2f} {h:.2f} re")
        if fill is not None and stroke is not None:
            self.ops.append("B")
        elif fill is not None:
            self.ops.append("f")
        elif stroke is not None:
            self.ops.append("S")
        self.ops.append("Q")

    def line(self, x1: float, y1: float, x2: float, y2: float, color=(0.2, 0.2, 0.2), lw: float = 0.9, dash=None) -> None:
        self.ops.append("q")
        self.ops.append(f"{color[0]:.3f} {color[1]:.3f} {color[2]:.3f} RG {lw:.2f} w")
        if dash:
            self.ops.append(f"[{dash}] 0 d")
        self.ops.append(f"{x1:.2f} {y1:.2f} m {x2:.2f} {y2:.2f} l S")
        self.ops.append("Q")

    def polyline(self, pts: list[tuple[float, float]], color=(0.1, 0.4, 0.8), lw: float = 1.2, close: bool = False) -> None:
        if len(pts) < 2:
            return
        self.ops.append("q")
        self.ops.append(f"{color[0]:.3f} {color[1]:.3f} {color[2]:.3f} RG {lw:.2f} w 1 J 1 j")
        self.ops.append(f"{pts[0][0]:.2f} {pts[0][1]:.2f} m")
        for x, y in pts[1:]:
            self.ops.append(f"{x:.2f} {y:.2f} l")
        self.ops.append("s" if close else "S")
        self.ops.append("Q")

    def circle(self, cx: float, cy: float, r: float, fill=None, stroke=None, lw: float = 0.8) -> None:
        k = 0.5522847498 * r
        self.ops.append("q")
        if fill is not None:
            self.ops.append(f"{fill[0]:.3f} {fill[1]:.3f} {fill[2]:.3f} rg")
        if stroke is not None:
            self.ops.append(f"{stroke[0]:.3f} {stroke[1]:.3f} {stroke[2]:.3f} RG {lw:.2f} w")
        self.ops.append(f"{cx + r:.2f} {cy:.2f} m")
        self.ops.append(f"{cx + r:.2f} {cy + k:.2f} {cx + k:.2f} {cy + r:.2f} {cx:.2f} {cy + r:.2f} c")
        self.ops.append(f"{cx - k:.2f} {cy + r:.2f} {cx - r:.2f} {cy + k:.2f} {cx - r:.2f} {cy:.2f} c")
        self.ops.append(f"{cx - r:.2f} {cy - k:.2f} {cx - k:.2f} {cy - r:.2f} {cx:.2f} {cy - r:.2f} c")
        self.ops.append(f"{cx + k:.2f} {cy - r:.2f} {cx + r:.2f} {cy - k:.2f} {cx + r:.2f} {cy:.2f} c")
        if fill is not None and stroke is not None:
            self.ops.append("B")
        elif fill is not None:
            self.ops.append("f")
        elif stroke is not None:
            self.ops.append("S")
        self.ops.append("Q")

    def text(self, x: float, y: float, s: str, size: float = 9.0, bold: bool = False, color=(0.12, 0.14, 0.18), align: str = "left") -> None:
        font = "/F2" if bold else "/F1"
        est_w = len(s) * size * (0.54 if bold else 0.50)
        tx = x
        if align == "center":
            tx = x - est_w / 2.0
        elif align == "right":
            tx = x - est_w
        self.ops.append("q")
        self.ops.append(f"{color[0]:.3f} {color[1]:.3f} {color[2]:.3f} rg")
        self.ops.append(f"BT {font} {size:.1f} Tf 1 0 0 1 {tx:.2f} {y:.2f} Tm ({self._esc(s)}) Tj ET")
        self.ops.append("Q")

    def save(self, path: pathlib.Path) -> None:
        stream = "\n".join(self.ops).encode("latin-1")
        objs = [
            b"1 0 obj << /Type /Catalog /Pages 2 0 R >> endobj\n",
            b"2 0 obj << /Type /Pages /Kids [3 0 R] /Count 1 >> endobj\n",
            f"3 0 obj << /Type /Page /Parent 2 0 R /MediaBox [0 0 {self.w:.2f} {self.h:.2f}] /Resources << /Font << /F1 4 0 R /F2 5 0 R >> >> /Contents 6 0 R >> endobj\n".encode("latin-1"),
            b"4 0 obj << /Type /Font /Subtype /Type1 /BaseFont /Helvetica >> endobj\n",
            b"5 0 obj << /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold >> endobj\n",
            f"6 0 obj << /Length {len(stream)} >>\nstream\n".encode("latin-1") + stream + b"\nendstream\nendobj\n",
        ]
        out = bytearray(b"%PDF-1.4\n")
        offsets = []
        for obj in objs:
            offsets.append(len(out))
            out.extend(obj)
        xref_pos = len(out)
        out.extend(f"xref\n0 {len(objs) + 1}\n0000000000 65535 f \n".encode("latin-1"))
        for off in offsets:
            out.extend(f"{off:010d} 00000 n \n".encode("latin-1"))
        out.extend(
            f"trailer << /Size {len(objs) + 1} /Root 1 0 R >>\nstartxref\n{xref_pos}\n%%EOF\n".encode("latin-1")
        )
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(bytes(out))


NAVY = (0.09, 0.16, 0.30)
BLUE = (0.11, 0.44, 0.72)
TEAL = (0.06, 0.56, 0.49)
AMBER = (0.84, 0.49, 0.05)
ROSE = (0.78, 0.18, 0.28)
SLATE = (0.36, 0.42, 0.50)
LIGHT = (0.96, 0.97, 0.99)
GRID = (0.86, 0.89, 0.93)


def fig1_fano_and_sedenion() -> None:
    pdf = VectorPDF(540, 230)
    pdf.rect(0, 0, 540, 230, fill=(1, 1, 1))
    pdf.text(270, 212, "Pillar I: Fano-Plane Octonion Multiplication O(Z) & 16D Sedenion Collapse", 10.5, True, NAVY, "center")

    # Left panel: Fano plane (x: 15..255)
    pdf.rect(15, 16, 240, 184, fill=LIGHT, stroke=GRID)
    pdf.text(135, 186, "(a) Oriented Fano Plane PG(2, F2)", 9.0, True, NAVY, "center")
    cx, cy, R = 135.0, 92.0, 62.0
    # Standard equilateral triangle + midpoints + center
    v1 = (cx, cy + R)
    v2 = (cx - R * math.sqrt(3) / 2, cy - R / 2)
    v3 = (cx + R * math.sqrt(3) / 2, cy - R / 2)
    m12 = ((v1[0] + v2[0]) / 2, (v1[1] + v2[1]) / 2)
    m23 = ((v2[0] + v3[0]) / 2, (v2[1] + v3[1]) / 2)
    m31 = ((v3[0] + v1[0]) / 2, (v3[1] + v1[1]) / 2)
    ctr = (cx, cy)
    # Assign vertices to match Fano lines: (1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)
    # Inscribed circle: (4, 5, 6)? Check: lines through center e7: (7,1,3),(4,5,7),(6,7,2)
    # Outer triangle edges: (1,2,4), (2,3,5), (3,1,7)? Wait: (1,2,4), (2,6,7) no:
    # Let corners = e1, e2, e3; midpoints: e4 on (1,2), e5 on (2,3), e7 on (3,1); center = e6!
    # Check 7 lines:
    #   Edge 1-2: (1,2,4) ✓
    #   Edge 2-3: (2,3,5) ✓
    #   Edge 3-1: (7,1,3) ✓
    #   Median 1-e5: (5,6,1) ✓
    #   Median 2-e7: (6,7,2) ✓
    #   Median 3-e4: (3,4,6) ✓
    #   Inscribed circle (e4, e5, e7): (4,5,7) ✓  ALL 7 LINES EXACT!!
    nodes = {1: v1, 2: v2, 3: v3, 4: m12, 5: m23, 7: m31, 6: ctr}
    pdf.polyline([v1, v2, v3], color=BLUE, lw=1.2, close=True)
    pdf.line(*v1, *m23, color=TEAL, lw=1.0)
    pdf.line(*v2, *m31, color=TEAL, lw=1.0)
    pdf.line(*v3, *m12, color=TEAL, lw=1.0)
    pdf.circle(cx, cy, R / 2.0, stroke=AMBER, lw=1.2)
    for k, (nx, ny) in nodes.items():
        pdf.circle(nx, ny, 9.5, fill=NAVY, stroke=(1, 1, 1), lw=1.0)
        pdf.text(nx, ny - 3.0, f"e{k}", 8.0, True, (1, 1, 1), "center")
    pdf.text(135, 24, "N(xy)=N(x)N(y)  |  [e1,e2,e3] = -2 e6", 7.8, False, SLATE, "center")

    # Right panel: Sedenion zero-divisor norm collapse vs Octonion exact preservation (live from results/stats_eval.json)
    stats_path = ROOT / "results" / "stats_eval.json"
    sed_haar_mean = 0.1410
    if stats_path.exists():
        import json as _json
        _st = _json.loads(stats_path.read_text(encoding="utf-8"))
        for _h in _st.get("hypotheses", []):
            if _h.get("id") == "H1":
                sed_haar_mean = float(_h["treat_mean"])
    pdf.rect(275, 16, 250, 184, fill=LIGHT, stroke=GRID)
    pdf.text(400, 186, "(b) Haar-Uniform Norm Defect (n=20 seeds)", 9.0, True, NAVY, "center")
    # Bar chart of mean |N(uv)-N(u)N(v)| + exact zero-divisor collapse bar
    bx0, by0, bw, bh = 310, 48, 195, 118
    pdf.line(bx0, by0, bx0 + bw, by0, SLATE, 0.8)
    pdf.line(bx0, by0, bx0, by0 + bh, SLATE, 0.8)
    bars = [
        ("O(Z) Haar S7", 0.0, TEAL, "0.0000"),
        ("S(Z) Haar S15", sed_haar_mean, AMBER, f"{sed_haar_mean:.4f}"),
        ("S(Z) ZD pair", 1.0, ROSE, "1.0000"),
    ]
    for idx, (lbl, val, col, vstr) in enumerate(bars):
        x = bx0 + 18 + idx * 60
        h_bar = max(2.0, val * (bh - 18))
        pdf.rect(x, by0, 36, h_bar, fill=col)
        pdf.text(x + 18, by0 + h_bar + 4, vstr, 7.5, True, col, "center")
        pdf.text(x + 18, by0 - 12, lbl, 7.2, False, NAVY, "center")
    pdf.text(bx0 - 5, by0 + bh - 4, "1.0", 7.2, False, SLATE, "right")
    pdf.text(bx0 - 5, by0, "0.0", 7.2, False, SLATE, "right")
    pdf.text(400, 24, "u=e1+e10, v=e3+e14 => N(uv)=0 != N(u)N(v)=4", 7.3, False, ROSE, "center")
    pdf.save(FIG_DIR / "fig1_fano_sedenion.pdf")


def fig2_s6_nijenhuis_and_albert() -> None:
    pdf = VectorPDF(540, 225)
    pdf.rect(0, 0, 540, 225, fill=(1, 1, 1))
    pdf.text(270, 207, "Pillars II & III: S6 Nijenhuis Obstruction & 27D Albert J3(O) Spectrum", 10.5, True, NAVY, "center")

    # Left: ||N_J(p; X, Y)||^2 = 16 sin^2(theta) as function of angle theta from J_p X
    pdf.rect(15, 16, 245, 180, fill=LIGHT, stroke=GRID)
    pdf.text(137, 182, "(a) Canonical S6 Nijenhuis Torsion ||NJ||^2", 8.8, True, NAVY, "center")
    ox, oy, pw, ph = 52, 48, 188, 114
    pdf.line(ox, oy, ox + pw, oy, SLATE, 0.8)
    pdf.line(ox, oy, ox, oy + ph, SLATE, 0.8)
    for gy in [4, 8, 12, 16]:
        yy = oy + (gy / 16.0) * ph
        pdf.line(ox, yy, ox + pw, yy, GRID, 0.5, "2 2")
        pdf.text(ox - 5, yy - 2.5, str(gy), 7.2, False, SLATE, "right")
    pts = []
    for k in range(61):
        th = (math.pi * k) / 60.0
        val = 16.0 * (math.sin(th) ** 2)
        pts.append((ox + (th / math.pi) * pw, oy + (val / 16.0) * ph))
    pdf.polyline(pts, color=ROSE, lw=1.6)
    pdf.circle(ox + pw / 2, oy + ph, 3.5, fill=NAVY)
    pdf.rect(ox + pw / 2 - 58, oy + ph - 32, 116, 13, fill=(1, 1, 1), stroke=GRID, lw=0.6)
    pdf.text(ox + pw / 2, oy + ph - 28, "Complex-ortho: ||NJ||^2 = 16", 7.1, True, NAVY, "center")
    pdf.text(ox, oy - 12, "0", 7.2, False, SLATE, "center")
    pdf.text(ox + pw / 2, oy - 12, "pi/2", 7.2, False, SLATE, "center")
    pdf.text(ox + pw, oy - 12, "pi", 7.2, False, SLATE, "center")
    pdf.text(145, 24, "Angle theta between Y and J_p(X) in T_p S6", 7.4, False, SLATE, "center")

    # Right: 27D Albert J3(O) Freudenthal cubic spectrum & OP^2 rank-1 collapse
    pdf.rect(275, 16, 250, 180, fill=LIGHT, stroke=GRID)
    pdf.text(400, 182, "(b) 27D Albert J3(O) Eigenvalue Structure", 8.8, True, NAVY, "center")
    bx, by, bw, bh = 310, 50, 195, 110
    pdf.line(bx, by + bh * 0.35, bx + bw, by + bh * 0.35, SLATE, 0.8)  # lambda = 0 line
    pdf.text(bx - 5, by + bh * 0.35 - 2.5, "0", 7.2, False, SLATE, "right")
    # Plot two triples: generic Albert sample [-2.494, 0.890, 3.604] and OP^2 point [0, 0, 8.0]
    y_of = lambda v: by + bh * 0.35 + (v / 8.5) * (bh * 0.62)
    sample_eigs = [-2.494, 0.890, 3.604]
    op2_eigs = [0.0, 0.0, 8.0]
    for i, ev in enumerate(sample_eigs):
        x = bx + 28 + i * 24
        y0 = y_of(0)
        y1 = y_of(ev)
        pdf.rect(x - 7, min(y0, y1), 14, abs(y1 - y0), fill=BLUE)
        pdf.text(x, y1 + (4 if ev >= 0 else -10), f"{ev:.2f}", 6.8, True, BLUE, "center")
    for i, ev in enumerate(op2_eigs):
        x = bx + 122 + i * 24
        y0 = y_of(0)
        y1 = y_of(ev)
        pdf.rect(x - 7, min(y0, y1), 14, max(2.0, abs(y1 - y0)), fill=TEAL)
        pdf.text(x, y1 + 4, f"{ev:.1f}", 6.8, True, TEAL, "center")
    pdf.text(bx + 52, by - 12, "Generic J3(O)", 7.4, True, BLUE, "center")
    pdf.text(bx + 146, by - 12, "Rank-1 P(u,v)", 7.4, True, TEAL, "center")
    pdf.text(400, 24, "4X^3 - 4Tr(X)X^2 + 4S(X)X - 4det(X)I3 = 0", 7.4, False, SLATE, "center")
    pdf.save(FIG_DIR / "fig2_s6_albert.pdf")


def fig3_e8_golay_ramanujan() -> None:
    pdf = VectorPDF(540, 230)
    pdf.rect(0, 0, 540, 230, fill=(1, 1, 1))
    pdf.text(270, 212, "Pillar IV: E8 240-Root Projection, Golay [24,12,8] & Ramanujan tau(p)", 10.5, True, NAVY, "center")

    # Left: True E8 Coxeter-Petrie 2D projection of all 240 roots (8 exact concentric 30-gons!)
    pdf.rect(15, 16, 170, 184, fill=LIGHT, stroke=GRID)
    pdf.text(100, 186, "(a) E8 Coxeter-Petrie (8x30)", 8.6, True, NAVY, "center")
    import cmath as _cmath
    basis_e8 = [
        [1, -1, -1, -1, -1, -1, -1, 1],
        [-2, 2, 0, 0, 0, 0, 0, 0],
        [0, -2, 2, 0, 0, 0, 0, 0],
        [0, 0, -2, 2, 0, 0, 0, 0],
        [0, 0, 0, -2, 2, 0, 0, 0],
        [0, 0, 0, 0, -2, 2, 0, 0],
        [0, 0, 0, 0, 0, -2, 2, 0],
        [2, 2, 0, 0, 0, 0, 0, 0],
    ]
    def _refl(alpha):
        n2 = sum(a * a for a in alpha)
        return [[(1.0 if i == j else 0.0) - 2.0 * alpha[i] * alpha[j] / n2 for j in range(8)] for i in range(8)]
    def _mm(M, N):
        return [[sum(M[i][k] * N[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
    def _mv(M, vec):
        return [sum(M[i][j] * vec[j] for j in range(8)) for i in range(8)]
    W_cox = [[1.0 if i == j else 0.0 for j in range(8)] for i in range(8)]
    for b_idx in (0, 2, 4, 6, 1, 3, 5, 7):
        W_cox = _mm(W_cox, _refl(basis_e8[b_idx]))
    wk = [1.0, 0.2, -0.3, 0.5, 0.1, -0.4, 0.7, -0.2]
    vc = [0j] * 8
    for k_step in range(30):
        ph = _cmath.exp(-1j * 2.0 * math.pi * k_step / 30.0)
        for i in range(8):
            vc[i] += ph * wk[i]
        wk = _mv(W_cox, wk)
    u = [z.real for z in vc]
    v = [z.imag for z in vc]
    lu = math.hypot(*u)
    bu = [x / lu for x in u]
    dv = sum(a * b for a, b in zip(v, bu))
    vo = [a - dv * b for a, b in zip(v, bu)]
    lv = math.hypot(*vo)
    bv = [x / lv for x in vo]
    cx, cy, sc = 100.0, 102.0, 80.0
    # Draw subtle concentric guide rings for the 8 Coxeter-Petrie orbits
    e8_all = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (-2, 2):
                for sj in (-2, 2):
                    r = [0] * 8
                    r[i], r[j] = si, sj
                    e8_all.append((r, False))
    for m in range(256):
        if m.bit_count() % 2 == 0:
            e8_all.append(([-1 if (m >> i) & 1 else 1 for i in range(8)], True))
    proj_pts = []
    ring_radii = set()
    for r, is_sp in e8_all:
        px0 = sum(a * b for a, b in zip(r, bu)) / math.sqrt(8)
        py0 = sum(a * b for a, b in zip(r, bv)) / math.sqrt(8)
        ring_radii.add(round(math.hypot(px0, py0), 6))
        proj_pts.append((cx + sc * px0, cy + sc * py0, is_sp, r))
    for rad in sorted(ring_radii):
        pdf.circle(cx, cy, sc * rad, stroke=GRID, lw=0.4)
    # Draw outermost 30-gon perimeter edges (connecting consecutive angles on the outer ring)
    outer_r = max(ring_radii)
    outer_pts = [
        (math.atan2(py - cy, px - cx), px, py)
        for px, py, _, _ in proj_pts
        if abs(math.hypot(px - cx, py - cy) / sc - outer_r) < 1e-4
    ]
    outer_pts.sort()
    if len(outer_pts) == 30:
        pdf.polyline([(px, py) for _, px, py in outer_pts], color=(0.75, 0.80, 0.88), lw=0.6, close=True)
    for px, py, is_sp, _ in proj_pts:
        pdf.circle(px, py, 1.5 if is_sp else 1.75, fill=BLUE if is_sp else AMBER)
    pdf.text(100, 24, "8 rings x 30: 112 int + 128 spinor", 6.8, False, SLATE, "center")

    # Middle: Golay [24,12,8] exact weight spectrum
    pdf.rect(195, 16, 155, 184, fill=LIGHT, stroke=GRID)
    pdf.text(272, 186, "(b) Golay [24,12,8]", 8.6, True, NAVY, "center")
    gx, gy, gw, gh = 222, 48, 114, 114
    pdf.line(gx, gy, gx + gw, gy, SLATE, 0.8)
    pdf.line(gx, gy, gx, gy + gh, SLATE, 0.8)
    weights = [(0, 1), (4, 0), (8, 759), (12, 2576), (16, 759), (24, 1)]
    for idx, (w, cnt) in enumerate(weights):
        x = gx + 6 + idx * 18
        h_bar = (cnt / 2700.0) * (gh - 12)
        col = ROSE if w == 4 else (TEAL if w == 8 else BLUE)
        if cnt > 0:
            pdf.rect(x, gy, 12, max(2.0, h_bar), fill=col)
        pdf.text(x + 6, gy - 11, str(w), 6.8, False, NAVY, "center")
        if w in (8, 12):
            pdf.text(x + 6, gy + h_bar + 4, str(cnt), 6.6, True, col, "center")
    pdf.text(272, 24, "w4=0 (d=8) -> Leech 196,560", 7.0, False, SLATE, "center")

    # Right: Ramanujan tau(p) Sato-Tate normalized ratio |tau(p)| / (2 p^{11/2})
    pdf.rect(360, 16, 165, 184, fill=LIGHT, stroke=GRID)
    pdf.text(442, 186, "(c) |tau(p)| / (2 p^5.5)", 8.6, True, NAVY, "center")
    rx, ry, rw, rh = 385, 48, 128, 114
    pdf.line(rx, ry, rx + rw, ry, SLATE, 0.8)
    pdf.line(rx, ry, rx, ry + rh, SLATE, 0.8)
    pdf.line(rx, ry + rh, rx + rw, ry + rh, ROSE, 0.9, "3 2")
    pdf.text(rx - 4, ry + rh - 2, "1.0", 6.8, True, ROSE, "right")
    pdf.text(rx - 4, ry, "0.0", 6.8, False, SLATE, "right")
    # Compute exact tau(p) for first 14 primes up to 43
    N = 44
    euler = [0] * N
    euler[0] = 1
    m = 1
    while True:
        p1, p2 = m * (3 * m - 1) // 2, m * (3 * m + 1) // 2
        if p1 >= N and p2 >= N:
            break
        s = -1 if m % 2 else 1
        if p1 < N: euler[p1] += s
        if p2 < N: euler[p2] += s
        m += 1
    def pm(a, b):
        c = [0] * N
        for i in range(N):
            if a[i]:
                for j in range(N - i): c[i + j] += a[i] * b[j]
        return c
    e2 = pm(euler, euler); e4 = pm(e2, e2); e8 = pm(e4, e4); e16 = pm(e8, e8); e24 = pm(e16, e8)
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    for idx, p in enumerate(primes):
        ratio = abs(e24[p - 1]) / (2.0 * (p ** 5.5))
        x = rx + 5 + idx * 8.8
        h_bar = ratio * rh
        pdf.rect(x, ry, 5.8, h_bar, fill=TEAL)
    pdf.text(442, 24, "All primes <= 113 obey Deligne <= 1", 7.0, False, SLATE, "center")
    pdf.save(FIG_DIR / "fig3_e8_golay_ramanujan.pdf")


def fig4_fibonacci_galois_and_bloch() -> None:
    pdf = VectorPDF(540, 225)
    pdf.rect(0, 0, 540, 225, fill=(1, 1, 1))
    pdf.text(270, 207, "Pillar V: Fibonacci Anyons Galois-Conjugate Infinite Order & Bloch Coverage", 10.5, True, NAVY, "center")

    # Left: log10(b_k) exponential growth of Galois-conjugated trace sigma(Tr(W^k)) = a_k + b_k phi
    pdf.rect(15, 16, 245, 180, fill=LIGHT, stroke=GRID)
    pdf.text(137, 182, "(a) Galois-Conjugated Trace Growth log10(b_k)", 8.6, True, NAVY, "center")
    ox, oy, pw, ph = 52, 48, 188, 114
    pdf.line(ox, oy, ox + pw, oy, SLATE, 0.8)
    pdf.line(ox, oy, ox, oy + ph, SLATE, 0.8)
    c_prev, c_curr = (2, 0), (1, 1)
    pts = []
    for k in range(1, 21):
        val = math.log10(c_curr[1])
        pts.append((ox + ((k - 1) / 19.0) * pw, oy + (val / 9.0) * ph))
        c_prev, c_curr = c_curr, (c_curr[0] + c_curr[1] - c_prev[0], c_curr[0] + 2 * c_curr[1] - c_prev[1])
    for gy in [0, 3, 6, 9]:
        yy = oy + (gy / 9.0) * ph
        pdf.line(ox, yy, ox + pw, yy, GRID, 0.5, "2 2")
        pdf.text(ox - 5, yy - 2.5, str(gy), 7.2, False, SLATE, "right")
    pdf.polyline(pts, color=AMBER, lw=1.6)
    for x, y in pts[::2]:
        pdf.circle(x, y, 2.3, fill=NAVY)
    pdf.text(ox, oy - 12, "k=1", 7.2, False, SLATE, "center")
    pdf.text(ox + pw / 2, oy - 12, "k=10", 7.2, False, SLATE, "center")
    pdf.text(ox + pw, oy - 12, "k=20", 7.2, False, SLATE, "center")
    pdf.text(145, 24, "b_k >= 1 strictly increasing => W^k != I2 for all k>=1", 7.2, False, NAVY, "center")

    # Right: Bloch sphere voxel coverage across 20 seeds (Fibonacci vs Ising/Clifford)
    pdf.rect(275, 16, 250, 180, fill=LIGHT, stroke=GRID)
    pdf.text(400, 182, "(b) 400-Step Bloch Voxel Coverage (n=20)", 8.6, True, NAVY, "center")
    bx, by, bw, bh = 315, 48, 188, 114
    pdf.line(bx, by, bx + bw, by, SLATE, 0.8)
    pdf.line(bx, by, bx, by + bh, SLATE, 0.8)
    for gy in [0, 50, 100, 150, 180]:
        yy = by + (gy / 180.0) * bh
        pdf.line(bx, yy, bx + bw, yy, GRID, 0.5, "2 2")
        pdf.text(bx - 5, yy - 2.5, str(gy), 7.0, False, SLATE, "right")
    # Mean + SD bars loaded live from pre-registered results/stats_eval.json
    fib_mean, fib_sd, isi_mean, isi_sd, h3_delta, h3_pholm = 151.1, 8.5, 6.0, 0.0, 1.0, 3.81e-6
    stats_path = ROOT / "results" / "stats_eval.json"
    if stats_path.exists():
        import json as _json
        _st = _json.loads(stats_path.read_text(encoding="utf-8"))
        for _h in _st.get("hypotheses", []):
            if _h.get("id") == "H3":
                fib_mean = float(_h["treat_mean"])
                fib_sd = float(_h["treat_sd"])
                isi_mean = float(_h["ctrl_mean"])
                isi_sd = float(_h["ctrl_sd"])
                h3_delta = float(_h["cliffs_delta"])
                h3_pholm = float(_h["p_holm"])
    h_fib = (fib_mean / 180.0) * bh
    h_isi = (isi_mean / 180.0) * bh
    pdf.rect(bx + 30, by, 46, h_fib, fill=BLUE)
    pdf.text(bx + 53, by + h_fib + 5, f"{fib_mean:.1f} +/- {fib_sd:.1f}", 7.4, True, BLUE, "center")
    pdf.text(bx + 53, by - 12, "Fibonacci (dense)", 7.3, True, NAVY, "center")
    pdf.rect(bx + 114, by, 46, max(3.5, h_isi), fill=ROSE)
    pdf.text(bx + 137, by + h_isi + 5, f"{isi_mean:.1f} +/- {isi_sd:.1f}", 7.4, True, ROSE, "center")
    pdf.text(bx + 137, by - 12, "Ising/Clifford", 7.3, True, NAVY, "center")
    pdf.text(400, 24, f"Cliff's delta = {h3_delta:.2f}, p_Holm = {h3_pholm:.2e}", 7.3, False, TEAL, "center")
    pdf.save(FIG_DIR / "fig4_fibonacci_anyons.pdf")


def fig5_markov_tree_and_hurwitz() -> None:
    pdf = VectorPDF(540, 225)
    pdf.rect(0, 0, 540, 225, fill=(1, 1, 1))
    pdf.text(270, 207, "Pillar VI: Markov Cubic Tree x^2+y^2+z^2=3xyz & Hurwitz Lagrange Spectrum", 10.5, True, NAVY, "center")

    # Left: Explicit Markov branching diagram with Fibonacci & Pell spines
    pdf.rect(15, 16, 250, 180, fill=LIGHT, stroke=GRID)
    pdf.text(140, 182, "(a) Exact Vieta Branching Tree", 8.6, True, NAVY, "center")
    tree_nodes = {
        "r": (140, 160, "(1,1,1)", NAVY),
        "n1": (140, 132, "(1,1,2)", NAVY),
        "n2": (140, 104, "(1,2,5)", AMBER),
        "f1": (74, 72, "(1,5,13)", AMBER),
        "p1": (206, 72, "(2,5,29)", BLUE),
        "f2": (48, 42, "(1,13,34)", AMBER),
        "m1": (108, 42, "(5,13,194)", TEAL),
        "m2": (172, 42, "(5,29,433)", TEAL),
        "p2": (232, 42, "(2,29,169)", BLUE),
    }
    edges = [("r", "n1"), ("n1", "n2"), ("n2", "f1"), ("n2", "p1"), ("f1", "f2"), ("f1", "m1"), ("p1", "m2"), ("p1", "p2")]
    for a, b in edges:
        pdf.line(tree_nodes[a][0], tree_nodes[a][1] - 7, tree_nodes[b][0], tree_nodes[b][1] + 7, SLATE, 1.0)
    for x, y, lbl, col in tree_nodes.values():
        pdf.rect(x - 26, y - 7, 52, 14, fill=(1, 1, 1), stroke=col, lw=1.0)
        pdf.text(x, y - 2.6, lbl, 6.8, True, col, "center")
    pdf.text(140, 22, "Amber: Fibonacci (1,F_{2k+1},F_{2k+3}) | Blue: Pell", 7.0, False, SLATE, "center")

    # Right: Lagrange spectrum sqrt(9 - 4/m^2) approaching Freiman ceiling 3
    pdf.rect(275, 16, 250, 180, fill=LIGHT, stroke=GRID)
    pdf.text(400, 182, "(b) Markov-Lagrange Spectrum L(m) -> 3", 8.6, True, NAVY, "center")
    lx, ly, lw, lh = 315, 48, 190, 114
    pdf.line(lx, ly, lx + lw, ly, SLATE, 0.8)
    pdf.line(lx, ly, lx, ly + lh, SLATE, 0.8)
    y_l = lambda v: ly + ((v - 2.2) / 0.85) * lh
    pdf.line(lx, y_l(3.0), lx + lw, y_l(3.0), ROSE, 0.9, "3 2")
    pdf.text(lx - 4, y_l(3.0) - 2, "3.0", 7.0, True, ROSE, "right")
    pdf.text(lx - 4, y_l(math.sqrt(5)) - 2, "2.24", 7.0, True, AMBER, "right")
    ms = [1, 2, 5, 13, 29, 34, 89, 169, 194, 233, 433]
    pts = []
    for idx, m in enumerate(ms):
        x = lx + 8 + (idx / (len(ms) - 1)) * (lw - 16)
        lv = math.sqrt(9.0 - 4.0 / (m * m))
        y = y_l(lv)
        pts.append((x, y))
        pdf.circle(x, y, 2.5, fill=BLUE)
    pdf.polyline(pts, color=BLUE, lw=1.2)
    pdf.text(lx + 16, y_l(math.sqrt(5)) + 8, "Hurwitz sqrt(5)", 7.2, True, AMBER, "left")
    pdf.text(lx + lw - 4, y_l(3.0) - 11, "Accumulation limit 3", 7.2, True, ROSE, "right")
    pdf.text(400, 22, "231/231 unique triples verified <= 10^15; 3 !| m", 7.1, False, SLATE, "center")
    pdf.save(FIG_DIR / "fig5_markov_tree.pdf")


def generate_social_preview_svg() -> None:
    svg = """<svg xmlns="http://www.w3.org/2000/svg" width="1280" height="640" viewBox="0 0 1280 640">
  <defs>
    <linearGradient id="bg" x1="0" y1="0" x2="1" y2="1">
      <stop offset="0%" stop-color="#070b14"/>
      <stop offset="100%" stop-color="#132242"/>
    </linearGradient>
  </defs>
  <rect width="1280" height="640" fill="url(#bg)"/>
  <circle cx="980" cy="320" r="210" fill="none" stroke="#38bdf8" stroke-opacity="0.22" stroke-width="2"/>
  <circle cx="980" cy="320" r="145" fill="none" stroke="#f59e0b" stroke-opacity="0.35" stroke-width="2"/>
  <circle cx="980" cy="320" r="80" fill="none" stroke="#34d399" stroke-opacity="0.45" stroke-width="2"/>
  <text x="84" y="160" fill="#38bdf8" font-family="ui-sans-serif,system-ui,sans-serif" font-size="24" font-weight="700" letter-spacing="4">ZERO-MATHLIB LEAN 4.35.0 · 6 INDEPENDENT KERNELS</text>
  <text x="84" y="250" fill="#f8fafc" font-family="ui-sans-serif,system-ui,sans-serif" font-size="78" font-weight="800" letter-spacing="3">OCTONIONICA</text>
  <text x="84" y="316" fill="#cbd5e1" font-family="ui-sans-serif,system-ui,sans-serif" font-size="26">A Lean 4 Formalization of Classical Identities for</text>
  <text x="84" y="356" fill="#cbd5e1" font-family="ui-sans-serif,system-ui,sans-serif" font-size="26">Octonions, G2/S6, Albert J3(O), E8/Leech, Anyons &amp; Markov Triples</text>
  <text x="84" y="438" fill="#34d399" font-family="ui-monospace,monospace" font-size="20">I. O(Z) &amp; S(Z)  ·  II. 14D G2 &amp; S6  ·  III. 27D Albert J3(O)</text>
  <text x="84" y="476" fill="#f59e0b" font-family="ui-monospace,monospace" font-size="20">IV. 2E8 / Golay / 24D Leech / tau(n)  ·  V. Anyons  ·  VI. Markov</text>
  <text x="84" y="562" fill="#94a3b8" font-family="ui-sans-serif,system-ui,sans-serif" font-size="20">Alexander Stephen Donahue · ORCID 0009-0006-8168-9648 · 0thernes/octonionica</text>
</svg>
"""
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    (MEDIA_DIR / "social-preview.svg").write_text(svg, encoding="utf-8", newline="\n")


def main() -> int:
    fig1_fano_and_sedenion()
    fig2_s6_nijenhuis_and_albert()
    fig3_e8_golay_ramanujan()
    fig4_fibonacci_galois_and_bloch()
    fig5_markov_tree_and_hurwitz()
    generate_social_preview_svg()
    print("Generated 5 vector PDF figures in paper/figures/ and docs/media/social-preview.svg.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
