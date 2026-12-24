#!/usr/bin/env python3
"""
Generate 4 publication-grade vector SVG figures for:
Childhood Vaccine-Preventable Disease Eradication Theory (Lean 4 Formalization
and 1980-2024 WHO/UNICEF Global Measles & MCV1/MCV2 Open-Data Validation).
"""

from __future__ import annotations
import json
import math
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "data" / "validation_results.json"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def svg_header(w: int, h: int, title: str) -> list[str]:
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        f"  <title>{escape(title)}</title>",
        "  <style>",
        "    .bg { fill: #ffffff; }",
        "    .panel { fill: #f8fafc; stroke: #cbd5e1; stroke-width: 1; }",
        "    .grid { stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 3,3; }",
        "    .axis { stroke: #334155; stroke-width: 1.4; }",
        "    .title { font-family: 'Segoe UI', Arial, sans-serif; font-size: 15.5px; font-weight: 700; fill: #0f172a; }",
        "    .subtitle { font-family: 'Segoe UI', Arial, sans-serif; font-size: 11.6px; fill: #475569; }",
        "    .ptitle { font-family: 'Segoe UI', Arial, sans-serif; font-size: 13px; font-weight: 700; fill: #1e293b; }",
        "    .label { font-family: 'Segoe UI', Arial, sans-serif; font-size: 11px; fill: #334155; }",
        "    .tick { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10px; fill: #475569; }",
        "    .annot { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10.2px; font-weight: 600; fill: #0f172a; }",
        "    .legend { font-family: 'Segoe UI', Arial, sans-serif; font-size: 10px; fill: #1e293b; }",
        "  </style>",
        f'  <rect class="bg" x="0" y="0" width="{w}" height="{h}" rx="6"/>',
    ]


def polyline(points: list[tuple[float, float]], stroke: str, width: float = 2.4, dash: str = "") -> str:
    pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    d = f' stroke-dasharray="{dash}"' if dash else ""
    return f'  <polyline fill="none" stroke="{stroke}" stroke-width="{width}"{d} points="{pts}"/>'


def build_fig1() -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 1: Single-Dose Infeasibility, Two-Dose Rescue, and Anderson-May Age Shift")
    out.append('  <text class="title" x="24" y="28">Figure 1. Two-Dose Measles Rescue (Part II) &amp; Anderson–May Age Shift (Part I)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Single-dose MCV1 (85%) cannot eliminate measles (R₀=15) even at 100% coverage; two-dose MCV2 (98.5%) crosses R_eff &lt; 1 at 94.8%</text>')

    # Panel A: R_eff(v) for 1-dose (e1=0.85) vs 2-dose (e12=0.985) at R0=15
    ax0, ay0, aw, ah = 70, 82, 400, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Measles R_eff(v) at R₀ = 15: 1-Dose vs. 2-Dose</text>')

    def mx(v: float) -> float:
        return ax0 + ((v - 0.5) / 0.5) * aw

    def my(r: float) -> float:
        return ay0 + ah - (r / 9.0) * ah

    for rv in [0, 1, 2, 4, 6, 8]:
        y = my(rv)
        cls = "axis" if rv == 1 else "grid"
        if rv == 1:
            out.append(f'  <line x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}" stroke="#0f766e" stroke-width="1.6" stroke-dasharray="4,3"/>')
        else:
            out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{rv}</text>')
    for vv in [0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
        x = mx(vv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{ay0}" x2="{x:.1f}" y2="{ay0+ah}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{ay0+ah+16}" text-anchor="middle">{int(vv*100)}%</text>')

    pts_1 = [(mx(0.5 + 0.5 * i / 50.0), my(15.0 * (1.0 - (0.5 + 0.5 * i / 50.0) * 0.85))) for i in range(51)]
    pts_2 = [(mx(0.5 + 0.5 * i / 50.0), my(15.0 * (1.0 - (0.5 + 0.5 * i / 50.0) * 0.985))) for i in range(51)]
    out.append(polyline(pts_1, "#dc2626", 2.8, "6,3"))
    out.append(polyline(pts_2, "#0f766e", 2.8))

    # Witness 1 endpoints at v=1.0
    out.append(f'  <circle cx="{mx(1.0):.1f}" cy="{my(2.25):.1f}" r="4.8" fill="#dc2626"/>')
    out.append(f'  <text class="annot" x="{mx(0.98):.1f}" y="{my(2.25)-10:.1f}" text-anchor="end" fill="#b91c1c">1-dose (100%): R_eff = 2.25 &gt; 1</text>')
    out.append(f'  <circle cx="{mx(1.0):.1f}" cy="{my(0.225):.1f}" r="4.8" fill="#0f766e"/>')
    out.append(f'  <text class="annot" x="{mx(0.98):.1f}" y="{my(0.225)-10:.1f}" text-anchor="end" fill="#0f766e">2-dose (100%): R_eff = 0.225 &lt; 1</text>')
    out.append(f'  <text class="tick" x="{ax0+8}" y="{my(1.0)-5:.1f}" fill="#0f766e" font-weight="600">Elimination threshold R_eff = 1</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" x="{ax0+aw/2}" y="{ay0+ah+36}" text-anchor="middle">Vaccination Coverage v (%)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Effective Reproduction Number R_eff</text>')

    # Panel B: Anderson-May Age Shift A(p_eff) = 70 / (15*(1 - p_eff) - 1)
    bx0, by0, bw, bh = 545, 82, 405, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Anderson–May Mean Age at Infection (L=70 yr, R₀=15)</text>')

    def bx(p: float) -> float:
        return bx0 + (p / 0.90) * bw

    def by(age: float) -> float:
        return by0 + bh - (min(70.0, age) / 70.0) * bh

    for av in [0, 10, 20, 35, 50, 70]:
        y = by(av)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{av} yr</text>')
    for pv in [0.0, 0.2, 0.4, 0.6, 0.8]:
        x = bx(pv)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">{int(pv*100)}%</text>')

    pts_a = [(bx(i * 0.01), by(70.0 / (15.0 * (1.0 - i * 0.01) - 1.0))) for i in range(87)]
    out.append(polyline(pts_a, "#7c3aed", 2.8))

    # Witness 3 points: p=0 (5 yr) -> p=0.80 (35 yr)
    out.append(f'  <circle cx="{bx(0.0):.1f}" cy="{by(5.0):.1f}" r="4.6" fill="#7c3aed" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{bx(0.03):.1f}" y="{by(5.0)-8:.1f}" fill="#6d28d9">Pre-vaccine: 5 yr</text>')
    out.append(f'  <circle cx="{bx(0.80):.1f}" cy="{by(35.0):.1f}" r="4.8" fill="#7c3aed" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{bx(0.76):.1f}" y="{by(35.0)-8:.1f}" text-anchor="end" fill="#6d28d9">W3 (p_eff=80%): 35 yr</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" x="{bx0+bw/2}" y="{by0+bh+36}" text-anchor="middle">Sub-Threshold Effective Immunity p_eff (%)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 498 {by0+bh/2})" x="498" y="{by0+bh/2}" text-anchor="middle">Equilibrium Mean Age at Infection A(p_eff)</text>')

    out.append("</svg>")
    (FIG_DIR / "fig1_two_dose_rescue_and_age_shift.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig2(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 2: Global Measles 1980-2024 Collapse & High-R0 Backsliding Fragility")
    out.append('  <text class="title" x="24" y="28">Figure 2. Global Measles Collapse &amp; Resurgence (1980–2024) and High-R₀ Backsliding Fragility (Part IV)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Global cases fell 96.6% (3.85M → 132k) then surged 5.1× to 675k after 2020–21 MCV1 backsliding; measles ΔR_eff is 2.5× rubella</text>')

    # Panel A: 1980-2024 World Measles Cases (millions) & MCV1 (%)
    ax0, ay0, aw, ah = 72, 82, 410, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. WHO Global Reported Measles Cases (1980–2024)</text>')

    ser = data["test1_global_measles_1980_2024"]["series_1980_2024"]

    def mx(yr: int) -> float:
        return ax0 + ((yr - 1980.0) / 44.0) * aw

    def my(cases_m: float) -> float:
        return ay0 + ah - (min(4.2, cases_m) / 4.2) * ah

    for cv in [0, 1, 2, 3, 4]:
        y = my(cv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{cv}M</text>')
    for yr in [1980, 1990, 2000, 2010, 2016, 2024]:
        x = mx(yr)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{ay0}" x2="{x:.1f}" y2="{ay0+ah}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{ay0+ah+16}" text-anchor="middle">{yr}</text>')

    pts_c = [(mx(r["year"]), my(r["world_measles_cases"] / 1e6)) for r in ser]
    out.append(polyline(pts_c, "#dc2626", 2.6))

    # Highlight 2016 trough and 2024 surge
    out.append(f'  <circle cx="{mx(2016):.1f}" cy="{my(0.1325):.1f}" r="4.5" fill="#0f766e" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{mx(2016)-6:.1f}" y="{my(0.1325)-12:.1f}" text-anchor="end" fill="#0f766e">2016 trough: 132k</text>')
    out.append(f'  <circle cx="{mx(2024):.1f}" cy="{my(0.6755):.1f}" r="4.8" fill="#dc2626" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{mx(2024)-6:.1f}" y="{my(0.6755)-10:.1f}" text-anchor="end" fill="#b91c1c">2024 surge: 676k</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" x="{ax0+aw/2}" y="{ay0+ah+36}" text-anchor="middle">Year (Global MCV1 rose 16% → 86% → 81% → 84%)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Reported Measles Cases (Millions)</text>')

    # Panel B: High-R0 Backsliding Fragility Jump ΔR_eff = R0 * e * dv (5 pp drop, e=95%)
    bx0, by0, bw, bh = 550, 82, 400, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. ΔR_eff Jump from Equal 5 pp Coverage Drop (e = 95%)</text>')

    bench = data["test4_theoretical_benchmarks"]["backsliding_slope_5pp_drop"]
    cols = ["#dc2626", "#d97706", "#2563eb", "#0f766e"]

    def by(j: float) -> float:
        return by0 + bh - (j / 0.85) * bh

    for jv in [0.0, 0.2, 0.4, 0.6, 0.8]:
        y = by(jv)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">+{jv:.1f}</text>')

    gw = bw / len(bench)
    bw_bar = 58
    for i, (item, col) in enumerate(zip(bench, cols)):
        cx = bx0 + (i + 0.5) * gw
        yt = by(item["delta_Reff_at_5pp"])
        out.append(f'  <rect x="{cx-bw_bar/2:.1f}" y="{yt:.1f}" width="{bw_bar}" height="{by0+bh-yt:.1f}" fill="{col}" fill-opacity="0.88" rx="3"/>')
        out.append(f'  <text class="annot" x="{cx:.1f}" y="{yt-15:.1f}" text-anchor="middle" fill="{col}">+{item["delta_Reff_at_5pp"]:.3f}</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{yt-4:.1f}" text-anchor="middle">(R₀={item["R0"]})</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{by0+bh+16}" text-anchor="middle">{escape(item["pathogen"])}</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 500 {by0+bh/2})" x="500" y="{by0+bh/2}" text-anchor="middle">Reproduction Number Jump ΔR_eff = R₀·e·Δv</text>')

    out.append("</svg>")
    (FIG_DIR / "fig2_global_measles_1980_2024_backsliding.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig3(data: dict) -> None:
    w, h = 980, 450
    out = svg_header(w, h, "Figure 3: 2024 Two-Dose MCV1/MCV2 Elimination Cliff and Outbreak Exceptions")
    out.append('  <text class="title" x="24" y="28">Figure 3. 2024 Global Measles Incidence Across Two-Dose MCV1/MCV2 Regimes (n = 178 Countries)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Median incidence drops 21.5× from MCV1 &lt; 80% (35.2/1M) to MCV1≥95% &amp; MCV2≥90% (1.64/1M); 12 dual-high exceptions reflect sub-national pockets</text>')

    t2 = data["test2_2024_two_dose_elimination_cliff"]
    st = t2["strata"]

    # Panel A: Stratified Median Incidence & % Large Outbreak (>=20/1M)
    ax0, ay0, aw, ah = 72, 82, 395, 305
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Median Incidence / 1M &amp; Outbreak Rate by Regime</text>')

    bars = [
        ("MCV1\n<80%", st["mcv1_lt_80"], "#dc2626"),
        ("MCV1\n80–95%", st["mcv1_80_to_95"], "#d97706"),
        ("MCV1≥95%\nMCV2<90%", st["mcv1_ge_95_mcv2_lt_90"], "#2563eb"),
        ("MCV1≥95%\nMCV2≥90%", st["mcv1_ge_95_mcv2_ge_90"], "#0f766e"),
    ]

    def my(pct: float) -> float:
        return ay0 + ah - (pct / 70.0) * ah

    for pv in [0, 15, 30, 45, 60]:
        y = my(pv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{pv}%</text>')

    gw = aw / 4.0
    bw_bar = 54
    for i, (lbl, s, col) in enumerate(bars):
        cx = ax0 + (i + 0.5) * gw
        yt = my(s["pct_outbreak_ge_20_per_1m"])
        out.append(f'  <rect x="{cx-bw_bar/2:.1f}" y="{yt:.1f}" width="{bw_bar}" height="{ay0+ah-yt:.1f}" fill="{col}" fill-opacity="0.88" rx="3"/>')
        out.append(f'  <text class="annot" x="{cx:.1f}" y="{yt-15:.1f}" text-anchor="middle" fill="{col}">{s["pct_outbreak_ge_20_per_1m"]:.1f}%</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{yt-4:.1f}" text-anchor="middle">med {s["median_inc_per_1m"]:.1f}/1M</text>')
        l1, l2 = lbl.split("\n")
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+15}" text-anchor="middle">{escape(l1)}</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{ay0+ah+27}" text-anchor="middle">{escape(l2)} (n={s["n"]})</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Share of Countries with Outbreak (≥20 / 1M)</text>')

    # Panel B: Scatter Effective Two-Dose Immunity p_eff (%) vs Log10(Incidence + 0.1)
    bx0, by0, bw, bh = 545, 82, 405, 305
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. Effective 2-Dose Immunity p_eff vs. Log Incidence (n = 178)</text>')

    def bx(pe: float) -> float:
        return bx0 + ((max(30.0, pe) - 30.0) / 70.0) * bw

    def by(inc: float) -> float:
        lv = math.log10(max(0.1, inc))
        return by0 + bh - ((lv + 1.0) / 4.8) * bh

    for iv, lbl in [(0.1, "0"), (1, "1"), (5, "5"), (20, "20"), (100, "100"), (1000, "1,000")]:
        y = by(iv)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{lbl}</text>')
    for pv in [40, 60, 80, 93.3]:
        x = bx(pv)
        if pv == 93.3:
            out.append(f'  <line x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}" stroke="#0f766e" stroke-width="1.5" stroke-dasharray="4,3"/>')
            out.append(f'  <text class="tick" x="{x-4:.1f}" y="{by0+14}" text-anchor="end" fill="#0f766e" font-weight="600">93.3% herd</text>')
        else:
            out.append(f'  <line class="grid" x1="{x:.1f}" y1="{by0}" x2="{x:.1f}" y2="{by0+bh}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{by0+bh+16}" text-anchor="middle">{pv:.0f}%</text>')

    out.append(f'  <line x1="{bx0}" y1="{by(20):.1f}" x2="{bx0+bw}" y2="{by(20):.1f}" stroke="#dc2626" stroke-width="1.3" stroke-dasharray="3,3"/>')

    exc_set = {x["country"] for x in t2["dual_high_outbreak_exceptions_ge20"]}
    for c in t2["countries"]:
        is_exc = c["country"] in exc_set
        col = "#d97706" if is_exc else ("#0f766e" if c["inc_per_1m"] < 5.0 else "#dc2626")
        r = 4.4 if is_exc else 3.1
        out.append(f'  <circle cx="{bx(c["p_eff_pct"]):.1f}" cy="{by(c["inc_per_1m"]):.1f}" r="{r}" fill="{col}" fill-opacity="0.80" stroke="#ffffff" stroke-width="0.6"/>')
        if c["country"] in {"Kyrgyzstan", "Armenia", "Russia", "Saudi Arabia"}:
            out.append(f'  <text class="tick" x="{bx(c["p_eff_pct"])-6:.1f}" y="{by(c["inc_per_1m"])-4:.1f}" text-anchor="end" fill="#b45309" font-weight="600">{escape(c["country"])}</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" x="{bx0+bw/2}" y="{by0+bh+36}" text-anchor="middle">Effective 2-Dose Immunity Proxy p_eff (%)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 498 {by0+bh/2})" x="498" y="{by0+bh/2}" text-anchor="middle">2024 Measles Incidence / 1M (Log)</text>')

    out.append("</svg>")
    (FIG_DIR / "fig3_2024_mcv1_mcv2_elimination_cliff.svg").write_text("\n".join(out), encoding="utf-8")


def build_fig4(data: dict) -> None:
    w, h = 980, 440
    out = svg_header(w, h, "Figure 4: McLean-Blower Waning Impossibility & Post-Pandemic Backsliding Outbreaks")
    out.append('  <text class="title" x="24" y="28">Figure 4. McLean–Blower Waning Barrier (Part III) &amp; Post-Pandemic Backsliding Resurgence (Test 3)</text>')
    out.append('  <text class="subtitle" x="24" y="46">Waning above ω_crit makes eradication impossible even at 100% coverage (Panel A); backsliding countries had 5.0× higher median incidence (Panel B)</text>')

    # Panel A: McLean-Blower v_crit(omega) for R0=2, e=0.90, mu=1/70 (omega_crit = 2/175 = 0.01143 / yr)
    ax0, ay0, aw, ah = 70, 82, 400, 295
    out.append(f'  <rect class="panel" x="{ax0}" y="{ay0}" width="{aw}" height="{ah}"/>')
    out.append(f'  <text class="ptitle" x="{ax0}" y="{ay0 - 10}">A. Waning-Inflated v_crit(ω) (R₀=2, e=90%, L=70 yr)</text>')

    def mx(om: float) -> float:
        return ax0 + (om / 0.025) * aw

    def my(vc: float) -> float:
        return ay0 + ah - ((vc - 0.5) / 1.1) * ah

    out.append(f'  <rect x="{ax0}" y="{ay0}" width="{aw}" height="{my(1.0)-ay0:.1f}" fill="#fecaca" fill-opacity="0.40"/>')
    for vv in [0.5, 0.75, 1.0, 1.25, 1.5]:
        y = my(vv)
        out.append(f'  <line class="grid" x1="{ax0}" y1="{y:.1f}" x2="{ax0+aw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{ax0-8}" y="{y+4:.1f}" text-anchor="end">{int(vv*100)}%</text>')
    for ov in [0.0, 0.005, 0.01, 0.015, 0.02, 0.025]:
        x = mx(ov)
        out.append(f'  <line class="grid" x1="{x:.1f}" y1="{ay0}" x2="{x:.1f}" y2="{ay0+ah}"/>')
        out.append(f'  <text class="tick" x="{x:.1f}" y="{ay0+ah+16}" text-anchor="middle">{ov:.3f}</text>')

    out.append(f'  <line x1="{ax0}" y1="{my(1.0):.1f}" x2="{ax0+aw}" y2="{my(1.0):.1f}" stroke="#dc2626" stroke-width="1.6" stroke-dasharray="4,3"/>')
    pts_w = [(mx(i * 0.0005), my((0.5 / 0.9) * (1.0 + (i * 0.0005) * 70.0))) for i in range(51)]
    out.append(polyline(pts_w, "#2563eb", 2.8))

    om_c = 2.0 / 175.0
    out.append(f'  <circle cx="{mx(om_c):.1f}" cy="{my(1.0):.1f}" r="5" fill="#0f172a" stroke="#ffffff" stroke-width="1.2"/>')
    out.append(f'  <text class="annot" x="{mx(om_c)+8:.1f}" y="{my(1.0)+16:.1f}">W4: ω_crit = 2/175 (87.5 yr)</text>')
    out.append(f'  <text class="annot" x="{mx(0.013):.1f}" y="{my(1.42):.1f}" fill="#b91c1c">Eradication Impossible (v_crit &gt; 100%)</text>')

    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0+ah}" x2="{ax0+aw}" y2="{ay0+ah}"/>')
    out.append(f'  <line class="axis" x1="{ax0}" y1="{ay0}" x2="{ax0}" y2="{ay0+ah}"/>')
    out.append(f'  <text class="label" x="{ax0+aw/2}" y="{ay0+ah+36}" text-anchor="middle">Immunity Waning Rate ω (per year)</text>')
    out.append(f'  <text class="label" transform="rotate(-90 22 {ay0+ah/2})" x="22" y="{ay0+ah/2}" text-anchor="middle">Required Coverage v_crit(ω)</text>')

    # Panel B: Empirical 2019->2024 Backsliding vs Stable High Coverage
    bx0, by0, bw, bh = 550, 82, 400, 295
    out.append(f'  <rect class="panel" x="{bx0}" y="{by0}" width="{bw}" height="{bh}"/>')
    out.append(f'  <text class="ptitle" x="{bx0}" y="{by0 - 10}">B. 2019→2024 Backsliding (≥5 pp Drop) vs. Stable High</text>')

    t3 = data["test3_post_pandemic_backsliding"]
    bs = t3["backsliding_drop_ge_5pp"]
    sh = t3["stable_high_ge_90pct"]

    def by(pct: float) -> float:
        return by0 + bh - (pct / 45.0) * bh

    for pv in [0, 10, 20, 30, 40]:
        y = by(pv)
        out.append(f'  <line class="grid" x1="{bx0}" y1="{y:.1f}" x2="{bx0+bw}" y2="{y:.1f}"/>')
        out.append(f'  <text class="tick" x="{bx0-8}" y="{y+4:.1f}" text-anchor="end">{pv}%</text>')

    grps = [
        (f"MCV1 Backsliding\n(≥5 pp drop, n={bs['n']})", bs["pct_outbreak_ge_20_per_1m"], bs["median_inc_2023_2024_per_1m"], "#dc2626"),
        (f"Stable High MCV1\n(≥90% all yrs, n={sh['n']})", sh["pct_outbreak_ge_20_per_1m"], sh["median_inc_2023_2024_per_1m"], "#0f766e"),
    ]
    gw = bw / 2.0
    bw_bar = 84
    for i, (lbl, opct, med, col) in enumerate(grps):
        cx = bx0 + (i + 0.5) * gw
        yt = by(opct)
        out.append(f'  <rect x="{cx-bw_bar/2:.1f}" y="{yt:.1f}" width="{bw_bar}" height="{by0+bh-yt:.1f}" fill="{col}" fill-opacity="0.88" rx="3"/>')
        out.append(f'  <text class="annot" x="{cx:.1f}" y="{yt-16:.1f}" text-anchor="middle" fill="{col}">{opct:.1f}% Outbreak</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{yt-4:.1f}" text-anchor="middle">Median {med:.2f} / 1M</text>')
        l1, l2 = lbl.split("\n")
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{by0+bh+15}" text-anchor="middle">{escape(l1)}</text>')
        out.append(f'  <text class="tick" x="{cx:.1f}" y="{by0+bh+27}" text-anchor="middle">{escape(l2)}</text>')

    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0+bh}" x2="{bx0+bw}" y2="{by0+bh}"/>')
    out.append(f'  <line class="axis" x1="{bx0}" y1="{by0}" x2="{bx0}" y2="{by0+bh}"/>')
    out.append(f'  <text class="label" transform="rotate(-90 500 {by0+bh/2})" x="500" y="{by0+bh/2}" text-anchor="middle">Countries with 2023–24 Outbreak (≥20 / 1M)</text>')

    out.append("</svg>")
    (FIG_DIR / "fig4_waning_barrier_and_backsliding_empirical.svg").write_text("\n".join(out), encoding="utf-8")


def main() -> int:
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    build_fig1()
    build_fig2(data)
    build_fig3(data)
    build_fig4(data)
    for p in sorted(FIG_DIR.glob("*.svg")):
        print(f"WROTE {p.name} ({p.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
