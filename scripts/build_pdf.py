#!/usr/bin/env python3
"""
Build a self-contained print-ready HTML manuscript with embedded vector SVGs
for headless Chrome PDF export (paper/manuscript.pdf).
"""

from __future__ import annotations
from pathlib import Path
import base64

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
FIG_DIR = ROOT / "figures"


def embed_svg(name: str) -> str:
    raw = (FIG_DIR / name).read_bytes()
    b64 = base64.b64encode(raw).decode("ascii")
    return f"data:image/svg+xml;base64,{b64}"


def main() -> int:
    fig1 = embed_svg("fig1_two_dose_rescue_and_age_shift.svg")
    fig2 = embed_svg("fig2_global_measles_1980_2024_backsliding.svg")
    fig3 = embed_svg("fig3_2024_mcv1_mcv2_elimination_cliff.svg")
    fig4 = embed_svg("fig4_waning_barrier_and_backsliding_empirical.svg")

    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Childhood Vaccine-Preventable Disease Eradication Theory (Lean 4 Formalization and 1980-2024 WHO/UNICEF Measles Validation)</title>
<style>
  @page {{ size: A4; margin: 18mm 17mm 18mm 17mm; }}
  body {{ font-family: 'Georgia', 'Times New Roman', serif; color: #0f172a; line-height: 1.5; font-size: 10.4pt; margin: 0; }}
  h1 {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 16.3pt; line-height: 1.25; margin: 0 0 6pt 0; color: #0f172a; }}
  .subtitle {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 10.8pt; color: #334155; margin-bottom: 10pt; font-weight: 600; }}
  .meta {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.9pt; color: #475569; border-bottom: 1.5px solid #cbd5e1; padding-bottom: 8pt; margin-bottom: 12pt; }}
  h2 {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 12.2pt; color: #1e3a8a; border-bottom: 1px solid #e2e8f0; padding-bottom: 3pt; margin-top: 14pt; margin-bottom: 7pt; page-break-after: avoid; }}
  p {{ margin: 0 0 7pt 0; text-align: justify; }}
  .abstract {{ background: #f8fafc; border-left: 3.5px solid #1d4ed8; padding: 9pt 11pt; margin: 10pt 0 12pt 0; font-size: 9.7pt; }}
  table {{ width: 100%; border-collapse: collapse; margin: 8pt 0 10pt 0; font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.7pt; }}
  th, td {{ border: 1px solid #cbd5e1; padding: 4.5pt 6pt; text-align: left; }}
  th {{ background: #f1f5f9; font-weight: 700; color: #0f172a; }}
  figure {{ margin: 10pt 0 12pt 0; page-break-inside: avoid; text-align: center; }}
  figure img {{ width: 100%; height: auto; border: 1px solid #e2e8f0; border-radius: 4px; }}
  figcaption {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 8.4pt; color: #475569; margin-top: 4pt; text-align: left; }}
  code {{ font-family: 'Consolas', 'Courier New', monospace; font-size: 8.6pt; background: #f1f5f9; padding: 1pt 3pt; border-radius: 2px; }}
  ul {{ margin: 4pt 0 8pt 16pt; padding: 0; }}
  li {{ margin-bottom: 3.5pt; }}
  .callout {{ background: #fff7ed; border-left: 3.5px solid #ea580c; padding: 8pt 10pt; margin: 9pt 0; font-size: 9.5pt; }}
</style>
</head>
<body>
<h1>Childhood Vaccine-Preventable Disease Eradication Theory: Anderson–May Age Shift, Single-Dose Infeasibility, Two-Dose Primary-Failure Rescue, McLean–Blower Waning Thresholds, and Backsliding Fragility</h1>
<div class="subtitle">Lean 4 Formalization and 1980–2024 WHO/UNICEF Global Measles &amp; MCV1/MCV2 Open-Data Validation</div>
<div class="meta">
  <strong>Author:</strong> Keito Takeyama &nbsp;|&nbsp;
  <strong>Date:</strong> December 24, 2026 &nbsp;|&nbsp;
  <strong>Lean 4.36.0:</strong> 1,691 lines · 171 theorems/lemmas · 509 audited declarations · 0 non-standard axioms<br/>
  <strong>Repository:</strong> https://github.com/sntntHb/epi-vpd-two-dose-waning-backsliding-lean4 (Release v1.0.0)
</div>

<div class="abstract">
  <strong>Abstract.</strong> We present a standalone, machine-checked Lean 4.36.0 formalization (<code>VpdTwoDoseWaningTheory.lean</code>, 1,691 lines, 171 theorems and lemmas, zero external imports beyond <code>Init</code>, zero non-standard axioms across 509 audited declarations) of four structural pillars of childhood vaccine-preventable disease (VPD) eradication theory over a custom ordered-field class (<code>VpdEpidemicField</code>) instantiated on an exact rational quotient field (<code>RatQ</code>): (1) Anderson–May herd thresholds, single-dose infeasibility (R<sub>0</sub>(1&minus;e<sub>1</sub>) &ge; 1), and sub-threshold mean age shift; (2) two-dose primary-failure rescue (e<sub>12</sub> = e<sub>1</sub>+e<sub>2</sub>&minus;e<sub>1</sub>e<sub>2</sub>) and zero-dose marginal priority (e<sub>2</sub>/(1+e<sub>2</sub>) &lt; e<sub>1</sub>); (3) McLean–Blower waning-immunity impossibility boundary &omega;<sub>crit</sub> = &mu;((e R<sub>0</sub>)/(R<sub>0</sub>&minus;1)&minus;1); and (4) coverage-backsliding resurgence ignition and high-R<sub>0</sub> fragility (&Delta;R<sub>eff</sub> = R<sub>0</sub>e&Delta;v). Confronting these theorems with four live WHO/UNICEF/OWID datasets (1980–2024; n = 178 countries in 2024), global measles fell 96.6% (3.85M &rarr; 132k) before rebounding 5.1&times; to 676k in 2024, while countries with &ge;5 pp post-pandemic MCV1 backsliding (n = 85) suffered 5.0&times; higher median 2023–2024 incidence (4.62 vs. 0.93 per million) than stable high-coverage countries (n = 61).
</div>

<h2>1. Formal Verification Architecture (Lean 4.36.0)</h2>
<p><code>VpdTwoDoseWaningTheory.lean</code> is standalone (<code>Init</code>-only) with a verified polynomial normalizer (<code>poly_eq_of_norm</code>) and exact rational quotient field (<code>RatQ</code>) certifying five concrete measles/VPD witnesses. Independent verification in <code>verify_all.py</code> confirms all 5 witnesses and 10,000 exact <code>fractions.Fraction</code> randomized trials.</p>

<table>
  <thead><tr><th>Formalization Metric</th><th>Verified Result</th><th>Audit Status</th></tr></thead>
  <tbody>
    <tr><td>Toolchain &amp; Dependencies</td><td>Lean 4.36.0 (<code>Init</code>-only, 0 external imports)</td><td>Pass</td></tr>
    <tr><td>Source Size &amp; Declarations</td><td>1,691 lines · 171 theorems/lemmas · 42 defs/structures · 11 instances</td><td>Pass</td></tr>
    <tr><td>Axiom Hygiene (<code>Audit.lean</code>)</td><td>509 audited declarations · 0 non-standard axioms</td><td>Pass (<code>BAD_AXIOMS=0</code>)</td></tr>
    <tr><td>Forbidden Tokens</td><td>0 occurrences of <code>sorry</code>, <code>admit</code>, <code>axiom</code>, <code>unsafe</code>, <code>partial</code></td><td>Pass</td></tr>
  </tbody>
</table>

<h2>2. Machine-Checked Theorems (Parts I–IV)</h2>
<p><strong>Parts I–II:</strong> Theorems <code>imperfect_efficacy_eradication_impossible</code>, <code>anderson_may_age_shift_strict_mono</code>, <code>two_dose_rescues_single_dose_barrier</code>, and <code>first_dose_vs_second_dose_priority_iff</code> prove single-dose measles infeasibility (R<sub>eff</sub> = 2.25 &gt; 1 at 100% MCV1), two-dose rescue (R<sub>eff</sub> = 9/40 &lt; 1 at 98.5% efficacy), age shifting (5 yr &rarr; 35 yr), and zero-dose marginal immunity priority.</p>

<figure>
  <img src="{fig1}" alt="Figure 1: Two-Dose Rescue and Anderson-May Age Shift"/>
  <figcaption><strong>Figure 1.</strong> Single-dose MCV1 infeasibility vs. two-dose MCV2 rescue for measles R<sub>0</sub> = 15 (Panel A) and Anderson–May mean age at infection shift (Panel B).</figcaption>
</figure>

<p><strong>Parts III–IV:</strong> Theorems <code>waning_impossibility_iff</code>, <code>coverage_backsliding_ignites_resurgence_iff</code>, and <code>high_r0_amplifies_backsliding_impact</code> establish the exact waning impossibility rate &omega;<sub>crit</sub> and prove why high-R<sub>0</sub> measles experiences a 2.5&times; larger R<sub>eff</sub> jump than rubella under an identical 5 pp coverage drop.</p>

<figure>
  <img src="{fig2}" alt="Figure 2: Global Measles 1980-2024 and Backsliding Fragility"/>
  <figcaption><strong>Figure 2.</strong> 1980–2024 WHO global reported measles collapse and post-pandemic resurgence (Panel A) contrasted with high-R<sub>0</sub> backsliding fragility &Delta;R<sub>eff</sub> (Panel B).</figcaption>
</figure>

<h2>3. Empirical Open-Data Validation (1980–2024 WHO/UNICEF)</h2>
<p><code>scripts/validate_open_data.py</code> streamed four live public datasets in memory (SHA-256 prefixes: <code>fa4d68f6...</code>, <code>653e6d4b...</code>, <code>4779b411...</code>, <code>31c97de9...</code>).</p>

<table>
  <thead><tr><th>Empirical Stratum / Comparison (WHO/UNICEF)</th><th>Sample</th><th>Median / 1M</th><th>Outbreak (&ge;20/1M)</th></tr></thead>
  <tbody>
    <tr><td>2024 MCV1 &lt; 80%</td><td>n = 45</td><td><strong>35.18</strong></td><td><strong>57.8%</strong></td></tr>
    <tr><td>2024 MCV1 80–95% / MCV1&ge;95% &amp; MCV2&lt;90%</td><td>77 / 11</td><td>0.90 / 0.74</td><td>23.4% / 18.2%</td></tr>
    <tr><td>2024 MCV1 &ge; 95% &amp; MCV2 &ge; 90%</td><td>n = 45</td><td><strong>1.64</strong> (21.5&times; drop)</td><td>26.7% (12 exceptions)</td></tr>
    <tr><td>2019&rarr;2024 MCV1 Backsliding (&ge;5 pp drop)</td><td>n = 85</td><td><strong>4.62</strong></td><td><strong>36.5%</strong></td></tr>
    <tr><td>2019&rarr;2024 Stable High MCV1 (&ge;90% all yrs)</td><td>n = 61</td><td><strong>0.93</strong> (5.0&times; lower)</td><td>19.7%</td></tr>
  </tbody>
</table>

<figure>
  <img src="{fig3}" alt="Figure 3: 2024 Two-Dose Elimination Cliff"/>
  <figcaption><strong>Figure 3.</strong> 2024 global measles outbreak rates across four MCV1/MCV2 coverage regimes (Panel A) and effective two-dose immunity vs. log incidence per million across n = 178 countries (Panel B).</figcaption>
</figure>

<figure>
  <img src="{fig4}" alt="Figure 4: Waning Barrier and Post-Pandemic Backsliding"/>
  <figcaption><strong>Figure 4.</strong> McLean–Blower waning-immunity critical coverage curve (Panel A) and empirical 2019–2024 post-pandemic MCV1 backsliding vs. stable high-coverage outbreak rates (Panel B).</figcaption>
</figure>

<h2>4. Scope, Empirical Exceptions &amp; Limitations</h2>
<div class="callout">
  <strong>Scientific Scope Note:</strong> Machine-checked Lean 4 theorems verify deductive properties of the Anderson–May, two-dose, McLean–Blower waning, and backsliding models. They do <em>not</em> constitute a "Formal Resolution" of real-world measles eradication.
</div>
<ul>
  <li><strong>Twelve Dual-High Outbreak Exceptions:</strong> 12/45 countries with national MCV1 &ge; 95% and MCV2 &ge; 90% still experienced &ge;20/1M outbreaks in 2024 (including <strong>Kyrgyzstan</strong> 996/1M, <strong>Armenia</strong> 188/1M, <strong>Tonga</strong> 115/1M, <strong>Russia</strong> 90/1M, <strong>Saudi Arabia</strong> 68/1M, <strong>Turkey</strong> 58/1M, <strong>Malaysia</strong> 57/1M, <strong>UAE</strong> 45/1M), reflecting sub-national unvaccinated clusters, administrative coverage bias, mass-gathering importations, and historical age-shifted susceptible cohorts.</li>
  <li><strong>Surveillance &amp; Campaign Idealizations:</strong> Passive measles reporting under-ascertains low-income cases, while supplementary immunization activities (SIAs) partially buffer low routine MCV2 in several high-burden countries.</li>
</ul>

<h2>References</h2>
<p style="font-size: 8.9pt; line-height: 1.4;">
[1] Anderson, R. M., &amp; May, R. M. (1982). Directly transmitted infectious diseases: control by vaccination. <em>Science</em>, 215, 1053–1060.<br/>
[2] McLean, A. R., &amp; Blower, S. M. (1993). Imperfect vaccines and herd immunity to HIV. <em>Proc. R. Soc. Lond. B</em>, 253, 9–13.<br/>
[3] Moss, W. J. (2017). Measles. <em>The Lancet</em>, 390(10111), 2490–2502.<br/>
[4] WHO / UNICEF (2025). <em>WUENIC Immunization Coverage Estimates</em> &amp; WHO Global Health Observatory (<code>MCV2</code>).
</p>
</body>
</html>
"""
    out_html = PAPER_DIR / "manuscript_print.html"
    out_html.write_text(doc, encoding="utf-8")
    print(f"WROTE {out_html} ({out_html.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
