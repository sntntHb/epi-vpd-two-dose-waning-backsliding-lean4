# Childhood Vaccine-Preventable Disease Eradication Theory: Lean 4 Formalization & 1980–2024 WHO/UNICEF Measles Validation

[![Verify Lean 4](https://github.com/sntntHb/epi-vpd-two-dose-waning-backsliding-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/epi-vpd-two-dose-waning-backsliding-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25585777.svg)](https://doi.org/10.5281/zenodo.25585777)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

A standalone, zero-dependency **Lean 4.36.0** formalization of four foundational structural theorems in childhood vaccine-preventable disease (VPD) eradication theory, paired with live open-data validation against **1980–2024 WHO/UNICEF WUENIC**, **WHO GHO (`MCV2`)**, and **Our World in Data** global measles surveillance datasets.

> **Scientific Scope Note:** Lean 4 certifies that Parts I–IV follow deductively from the algebraic assumptions of the Anderson–May, two-dose seroconversion, McLean–Blower waning, and backsliding models. Formal verification does *not* constitute a "Formal Resolution" of real-world measles eradication; empirical agreement and all 12 dual-high outbreak exceptions are documented transparently.

## Highlights

- **Standalone Lean 4.36.0 Formalization** (`VpdTwoDoseWaningTheory.lean`):
  - **1,691 lines**, **171 theorems/lemmas**, **42 definitions/structures/classes/inductives**, **11 instances**
  - **Zero external imports** (`Init`-only), **509 audited declarations**, **0 non-standard axioms** (`[propext, Classical.choice, Quot.sound]` only), **0** `sorry`/`admit`/`axiom`/`unsafe`/`partial`
  - Custom ordered-field abstraction `VpdEpidemicField` + kernel-reflected polynomial normalizer (`poly_eq_of_norm`) + exact rational quotient field `RatQ`
- **Four Machine-Checked Theorem Families:**
  1. **Part I (`imperfect_efficacy_eradication_impossible`, `anderson_may_age_shift_strict_mono`):** Single-dose infeasibility whenever $R_0(1-e) \ge 1$ (measles $R_0=15, e_1=85\% \implies R_{\text{eff}}=2.25 > 1$) and strict upward shift of mean age at infection $A(p_{\text{eff}})=L/(R_0(1-p_{\text{eff}})-1)$.
  2. **Part II (`two_dose_rescues_single_dose_barrier`, `first_dose_vs_second_dose_priority_iff`):** Two-dose seroconversion $e_{12}=e_1+e_2-e_1e_2$ ($98.5\%$) rescues measles elimination ($R_{\text{eff}}=9/40<1$), while reaching a zero-dose child yields strictly more immunity per dose than a second dose iff $e_2/(1+e_2) < e_1$.
  3. **Part III (`waning_impossibility_iff`):** McLean–Blower waning inflation $v_{\text{crit}}(\omega) = v_{\text{crit}}(0)(1+\omega/\mu)$ and exact impossibility boundary $\omega_{\text{crit}} = \mu((e R_0)/(R_0 - 1) - 1)$.
  4. **Part IV (`coverage_backsliding_ignites_resurgence_iff`, `high_r0_amplifies_backsliding_impact`):** Backsliding $\Delta v$ re-ignites outbreaks iff $\Delta v > v_0 - v_{\text{crit}}$, with jump $\Delta R_{\text{eff}} = R_0 e \Delta v$ strictly larger for high-$R_0$ measles than rubella.
  5. **Part V:** Five kernel-decided `RatQ` witnesses cross-checked by `verify_all.py` across 10,000 exact `fractions.Fraction` randomized trials.
- **1980–2024 WHO/UNICEF Global Measles Validation (`data/validation_results.json`):**
  - **Global Collapse & Resurgence:** Cases fell `96.6%` (`3.85M` in 1980 → `132k` in 2016) then surged **5.1×** to `676k` in 2024 following pandemic MCV1 backsliding (`86% → 81%`).
  - **2024 Two-Dose Cliff ($n=178$):** Median incidence drops **21.5×** from `MCV1 < 80%` (`35.18/1M`, `57.8%` outbreaks) to `MCV1 ≥ 95% & MCV2 ≥ 90%` (`1.64/1M`, `12` dual-high exceptions).
  - **2019→2024 Backsliding vs. Stable High:** Backsliding countries (`≥5 pp` drop, $n=85$) suffered **5.0× higher** median 2023–2024 incidence (`4.62` vs. `0.93 / 1M`, `36.5%` vs. `19.7%` outbreaks).

## Quick Verification

```bash
lean VpdTwoDoseWaningTheory.lean
python verify_all.py
python scripts/generate_figures.py
```

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25585777`](https://doi.org/10.5281/zenodo.25585777)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25585776`](https://doi.org/10.5281/zenodo.25585776)
