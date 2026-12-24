#!/usr/bin/env python3
"""
Exact rational (fractions.Fraction) randomized and witness verification suite
for VpdTwoDoseWaningTheory.lean.
"""

from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import random
import re
import sys


def vpd_reff(R0: Fraction, v: Fraction, e: Fraction) -> Fraction:
    return R0 * (1 - v * e)


def vpd_crit_cov(R0: Fraction, e: Fraction) -> Fraction:
    return (R0 - 1) / (e * R0)


def mean_age(L: Fraction, R0: Fraction, peff: Fraction) -> Fraction:
    return L / (R0 * (1 - peff) - 1)


def two_dose_eff(e1: Fraction, e2: Fraction) -> Fraction:
    return e1 + e2 - e1 * e2


def waning_crit_cov(R0: Fraction, e: Fraction, mu: Fraction, omega: Fraction) -> Fraction:
    return vpd_crit_cov(R0, e) * (1 + omega / mu)


def crit_waning_rate(R0: Fraction, e: Fraction, mu: Fraction) -> Fraction:
    return mu * ((e * R0) / (R0 - 1) - 1)


def backsliding_reff(R0: Fraction, v0: Fraction, dv: Fraction, e: Fraction) -> Fraction:
    return vpd_reff(R0, v0 - dv, e)


def verify_witnesses() -> None:
    # Witness 1: Measles R0=15 1-dose impossible, 2-dose rescued
    R0, e1, e2 = Fraction(15), Fraction(17, 20), Fraction(9, 10)
    assert 1 < vpd_reff(R0, Fraction(1), e1)
    assert two_dose_eff(e1, e2) == Fraction(197, 200)
    assert vpd_reff(R0, Fraction(1), two_dose_eff(e1, e2)) == Fraction(9, 40) < 1

    # Witness 2: Zero-dose vs 2nd-dose priority
    assert e2 / (1 + e2) == Fraction(9, 19) < e1
    assert e2 * (1 - e1) == Fraction(27, 200) < e1

    # Witness 3: Anderson-May age shift
    assert mean_age(Fraction(70), Fraction(15), Fraction(0)) == Fraction(5)
    assert mean_age(Fraction(70), Fraction(15), Fraction(4, 5)) == Fraction(35)

    # Witness 4: McLean-Blower waning barrier
    R0w, ew, mu = Fraction(2), Fraction(9, 10), Fraction(1, 70)
    assert crit_waning_rate(R0w, ew, mu) == Fraction(2, 175)
    assert waning_crit_cov(R0w, ew, mu, Fraction(1, 100)) < 1
    assert 1 < waning_crit_cov(R0w, ew, mu, Fraction(1, 50))

    # Witness 5: Measles vs Rubella backsliding fragility
    v0, dv, eb = Fraction(95, 100), Fraction(1, 20), Fraction(19, 20)
    j_meas = backsliding_reff(Fraction(15), v0, dv, eb) - vpd_reff(Fraction(15), v0, eb)
    j_rub = backsliding_reff(Fraction(6), v0, dv, eb) - vpd_reff(Fraction(6), v0, eb)
    assert j_meas == Fraction(57, 80) and j_rub == Fraction(57, 200) and j_rub < j_meas


def verify_randomized(n_trials: int = 10_000) -> None:
    rng = random.Random(20261224)
    for _ in range(n_trials):
        R0 = Fraction(rng.randint(3, 20))
        e1 = Fraction(rng.randint(5, 9), 10)
        e2 = Fraction(rng.randint(5, 9), 10)
        e12 = two_dose_eff(e1, e2)
        assert e1 < e12 < 1
        assert vpd_crit_cov(R0, e12) < vpd_crit_cov(R0, e1)
        assert (e2 * (1 - e1) < e1) == (e2 / (1 + e2) < e1)

        # Anderson-May age shift
        L = Fraction(rng.randint(50, 85))
        p_max = 1 - Fraction(1) / R0
        p1 = p_max * Fraction(rng.randint(1, 4), 10)
        p2 = p_max * Fraction(rng.randint(5, 9), 10)
        assert mean_age(L, R0, p1) < mean_age(L, R0, p2)

        # McLean-Blower waning
        mu = Fraction(1, rng.randint(50, 80))
        R0s = Fraction(rng.randint(2, 5))
        es = Fraction(rng.randint(17, 19), 20)
        oc = crit_waning_rate(R0s, es, mu)
        if oc > 0:
            assert waning_crit_cov(R0s, es, mu, oc * Fraction(4, 5)) < 1
            assert 1 < waning_crit_cov(R0s, es, mu, oc * Fraction(6, 5))

        # Backsliding
        v0 = Fraction(95, 100)
        dv = Fraction(rng.randint(1, 10), 100)
        R0_hi = R0 + Fraction(rng.randint(1, 10))
        assert (backsliding_reff(R0, v0, dv, es) - vpd_reff(R0, v0, es)) < (
            backsliding_reff(R0_hi, v0, dv, es) - vpd_reff(R0_hi, v0, es)
        )


def verify_lean_hygiene() -> None:
    lean_path = Path(__file__).resolve().parent / "VpdTwoDoseWaningTheory.lean"
    text = lean_path.read_text(encoding="utf-8")
    forbidden = ["sorry", "admit", "axiom", "unsafe", "partial", "implemented_by", "extern", "OrderedFieldCore"]
    hits = [tok for tok in forbidden if re.search(rf"\b{re.escape(tok)}\b", text)]
    assert not hits, f"Forbidden tokens found in Lean file: {hits}"


def main() -> int:
    verify_lean_hygiene()
    verify_witnesses()
    verify_randomized(10_000)
    print("ALL CHECKS PASSED: 5 certified RatQ witnesses + 10,000 exact Fraction randomized trials + Lean hygiene clean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
