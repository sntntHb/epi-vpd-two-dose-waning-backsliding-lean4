#!/usr/bin/env python3
"""
Stream four live WHO / UNICEF WUENIC & Our World in Data public datasets directly in memory
(zero raw CSVs/JSONs saved to disk), compute empirical tests of Parts I-IV for measles &
MCV1/MCV2, and write data/validation_results.json with exact SHA-256 digests.
"""

from __future__ import annotations
import csv
import datetime as dt
import hashlib
import io
import json
import math
import statistics
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
DATA_DIR.mkdir(parents=True, exist_ok=True)

URLS = {
    "owid_measles_cases": {
        "name": "WHO / OWID Reported Cases of Measles (1974-2024)",
        "url": "https://ourworldindata.org/grapher/reported-cases-of-measles.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "World Health Organization (WHO) Immunization Data Portal via Our World in Data (1974-2024).",
    },
    "owid_vacc_cov": {
        "name": "WHO / UNICEF WUENIC Global Vaccination Coverage Including MCV1 (1980-2025)",
        "url": "https://ourworldindata.org/grapher/global-vaccination-coverage.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "WHO / UNICEF Estimates of National Immunization Coverage (WUENIC) via Our World in Data (1980-2025).",
    },
    "who_gho_mcv2": {
        "name": "WHO Global Health Observatory Official MCV2 Coverage (2000-2024)",
        "url": "https://ghoapi.azureedge.net/api/MCV2",
        "citation": "World Health Organization (WHO) Global Health Observatory OData API (Indicator MCV2).",
    },
    "owid_population": {
        "name": "Our World in Data / UN Historical & Current Population",
        "url": "https://ourworldindata.org/grapher/population.csv?v=1&csvType=full&useColumnShortNames=true",
        "citation": "UN World Population Prospects / HYDE via Our World in Data.",
    },
}


def fetch_raw(url: str) -> tuple[bytes, int, str]:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=35) as resp:
        raw = resp.read()
    return raw, len(raw), hashlib.sha256(raw).hexdigest()


def pf(v: str | None) -> float | None:
    if v is None or str(v).strip() == "":
        return None
    try:
        return float(v)
    except ValueError:
        return None


def spearman_rho(xs: list[float], ys: list[float]) -> float:
    def ranks(vals: list[float]) -> list[float]:
        indexed = sorted(enumerate(vals), key=lambda t: t[1])
        out = [0.0] * len(vals)
        i = 0
        while i < len(indexed):
            j = i
            while j + 1 < len(indexed) and indexed[j + 1][1] == indexed[i][1]:
                j += 1
            avg_r = 0.5 * (i + j) + 1.0
            for k in range(i, j + 1):
                out[indexed[k][0]] = avg_r
            i = j + 1
        return out

    rx, ry = ranks(xs), ranks(ys)
    mx, my = statistics.mean(rx), statistics.mean(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return round(num / den, 4) if den > 0 else 0.0


def main() -> int:
    mc_raw, mc_b, mc_sha = fetch_raw(URLS["owid_measles_cases"]["url"])
    vc_raw, vc_b, vc_sha = fetch_raw(URLS["owid_vacc_cov"]["url"])
    m2_raw, m2_b, m2_sha = fetch_raw(URLS["who_gho_mcv2"]["url"])
    pop_raw, pop_b, pop_sha = fetch_raw(URLS["owid_population"]["url"])

    mc_rows = list(csv.DictReader(io.StringIO(mc_raw.decode("utf-8-sig"))))
    vc_rows = list(csv.DictReader(io.StringIO(vc_raw.decode("utf-8-sig"))))
    m2_json = json.loads(m2_raw.decode("utf-8"))["value"]
    pop_rows = list(csv.DictReader(io.StringIO(pop_raw.decode("utf-8-sig"))))

    mc_map: dict[tuple[str, int], float] = {}
    world_mc: dict[int, float] = {}
    names: dict[str, str] = {}
    for r in mc_rows:
        yr = int(r["year"])
        val = pf(r.get("measles__number_of_reported_cases"))
        if val is None:
            continue
        if r["entity"] == "World":
            world_mc[yr] = val
        code = r.get("code", "")
        if len(code) == 3:
            mc_map[(code, yr)] = val
            names[code] = r["entity"]

    mcv1_map: dict[tuple[str, int], float] = {}
    world_mcv1: dict[int, float] = {}
    for r in vc_rows:
        yr = int(r["year"])
        val = pf(r.get("coverage__antigen_mcv1"))
        if val is None:
            continue
        if r["entity"] == "World":
            world_mcv1[yr] = val
        code = r.get("code", "")
        if len(code) == 3:
            mcv1_map[(code, yr)] = val
            names.setdefault(code, r["entity"])

    mcv2_map: dict[tuple[str, int], float] = {}
    mcv2_by_year: dict[int, list[float]] = {}
    for item in m2_json:
        if item.get("SpatialDimType") == "COUNTRY" and item.get("NumericValue") is not None:
            iso = item.get("SpatialDim", "")
            yr = int(item["TimeDim"])
            val = float(item["NumericValue"])
            if len(iso) == 3:
                mcv2_map[(iso, yr)] = val
                mcv2_by_year.setdefault(yr, []).append(val)

    pop_map: dict[tuple[str, int], float] = {}
    for r in pop_rows:
        code = r.get("code", "")
        yr = int(r["year"])
        if len(code) == 3 and yr >= 2015:
            val = pf(r.get("population_historical"))
            if val is not None and val > 0:
                pop_map[(code, yr)] = val

    # --- Test 1: 1980-2024 Global Measles Collapse & Post-2019 Backsliding Resurgence ---
    global_series = []
    for yr in range(1980, 2025):
        if yr in world_mc and yr in world_mcv1:
            m2_med = round(statistics.median(mcv2_by_year[yr]), 1) if yr in mcv2_by_year else None
            global_series.append({
                "year": yr,
                "world_mcv1_pct": world_mcv1[yr],
                "median_country_mcv2_pct": m2_med,
                "world_measles_cases": int(round(world_mc[yr])),
            })

    test1 = {
        "year_start": 1980,
        "year_end": 2024,
        "cases_1980": int(round(world_mc[1980])),
        "cases_2016_trough": int(round(world_mc[2016])),
        "cases_2024": int(round(world_mc[2024])),
        "mcv1_1980": world_mcv1[1980],
        "mcv1_2019": world_mcv1[2019],
        "mcv1_2021_trough": world_mcv1[2021],
        "mcv1_2024": world_mcv1[2024],
        "series_1980_2024": global_series,
    }

    # --- Test 2: 2024 Two-Dose MCV1 + MCV2 Elimination Cliff (Per-Million Incidence) ---
    paired24 = []
    for iso in sorted(names):
        for yr in [2024, 2023]:
            if (iso, yr) in mc_map and (iso, yr) in mcv1_map and (iso, yr) in mcv2_map and (iso, yr) in pop_map:
                cases = mc_map[(iso, yr)]
                m1 = mcv1_map[(iso, yr)]
                m2 = mcv2_map[(iso, yr)]
                pop = pop_map[(iso, yr)]
                inc_1m = cases * 1e6 / pop
                m2_eff = min(m2, m1)
                peff = (m1 / 100.0) * 0.85 + (m2_eff / 100.0) * 0.90 * 0.15
                paired24.append({
                    "country": names[iso],
                    "iso3": iso,
                    "year": yr,
                    "mcv1_pct": round(m1, 1),
                    "mcv2_pct": round(m2, 1),
                    "p_eff_pct": round(100.0 * peff, 2),
                    "cases": int(round(cases)),
                    "inc_per_1m": round(inc_1m, 2),
                })
                break

    def sum_vpd(sub: list[dict]) -> dict:
        if not sub:
            return {"n": 0}
        return {
            "n": len(sub),
            "median_inc_per_1m": round(statistics.median(x["inc_per_1m"] for x in sub), 2),
            "pct_near_elim_lt_5_per_1m": round(100.0 * sum(1 for x in sub if x["inc_per_1m"] < 5.0) / len(sub), 1),
            "pct_outbreak_ge_20_per_1m": round(100.0 * sum(1 for x in sub if x["inc_per_1m"] >= 20.0) / len(sub), 1),
        }

    s_lt80 = [x for x in paired24 if x["mcv1_pct"] < 80]
    s_80_95 = [x for x in paired24 if 80 <= x["mcv1_pct"] < 95]
    s_hi_lag = [x for x in paired24 if x["mcv1_pct"] >= 95 and x["mcv2_pct"] < 90]
    s_dual_hi = [x for x in paired24 if x["mcv1_pct"] >= 95 and x["mcv2_pct"] >= 90]

    test2 = {
        "n_countries": len(paired24),
        "spearman_peff_vs_inc": spearman_rho([x["p_eff_pct"] for x in paired24], [x["inc_per_1m"] for x in paired24]),
        "strata": {
            "mcv1_lt_80": sum_vpd(s_lt80),
            "mcv1_80_to_95": sum_vpd(s_80_95),
            "mcv1_ge_95_mcv2_lt_90": sum_vpd(s_hi_lag),
            "mcv1_ge_95_mcv2_ge_90": sum_vpd(s_dual_hi),
        },
        "dual_high_outbreak_exceptions_ge20": sorted(
            [x for x in s_dual_hi if x["inc_per_1m"] >= 20.0],
            key=lambda x: x["inc_per_1m"],
            reverse=True,
        ),
        "countries": paired24,
    }

    # --- Test 3: 2019 -> 2024 Post-Pandemic Coverage Backsliding vs. Resurgence ---
    backslide_grp = []
    stable_hi_grp = []
    for iso in sorted(names):
        if (iso, 2019) not in mcv1_map:
            continue
        post_covs = [mcv1_map[(iso, y)] for y in [2020, 2021, 2022, 2023] if (iso, y) in mcv1_map]
        post_incs = [
            mc_map[(iso, y)] * 1e6 / pop_map[(iso, y)]
            for y in [2023, 2024]
            if (iso, y) in mc_map and (iso, y) in pop_map
        ]
        if not post_covs or not post_incs:
            continue
        c19 = mcv1_map[(iso, 2019)]
        cmin = min(post_covs)
        drop = c19 - cmin
        mean_inc = statistics.mean(post_incs)
        rec = {
            "country": names[iso],
            "iso3": iso,
            "mcv1_2019": round(c19, 1),
            "mcv1_min_2020_2023": round(cmin, 1),
            "mcv1_drop_pp": round(drop, 1),
            "mean_inc_2023_2024_per_1m": round(mean_inc, 2),
        }
        if drop >= 5.0:
            backslide_grp.append(rec)
        elif c19 >= 90.0 and cmin >= 90.0:
            stable_hi_grp.append(rec)

    def sum_bs(sub: list[dict]) -> dict:
        return {
            "n": len(sub),
            "median_inc_2023_2024_per_1m": round(statistics.median(x["mean_inc_2023_2024_per_1m"] for x in sub), 2),
            "pct_outbreak_ge_20_per_1m": round(100.0 * sum(1 for x in sub if x["mean_inc_2023_2024_per_1m"] >= 20.0) / len(sub), 1),
        }

    test3 = {
        "backsliding_drop_ge_5pp": sum_bs(backslide_grp),
        "stable_high_ge_90pct": sum_bs(stable_hi_grp),
        "top_backsliding_outbreaks": sorted(backslide_grp, key=lambda x: x["mean_inc_2023_2024_per_1m"], reverse=True)[:8],
        "top_stable_high_exceptions": sorted(stable_hi_grp, key=lambda x: x["mean_inc_2023_2024_per_1m"], reverse=True)[:8],
    }

    # --- Test 4: Theoretical Benchmarks ---
    test4 = {
        "backsliding_slope_5pp_drop": [
            {"pathogen": "Measles", "R0": 15, "eff": 0.95, "delta_Reff_at_5pp": round(15 * 0.95 * 0.05, 4)},
            {"pathogen": "Pertussis", "R0": 12, "eff": 0.95, "delta_Reff_at_5pp": round(12 * 0.95 * 0.05, 4)},
            {"pathogen": "Rubella", "R0": 6, "eff": 0.95, "delta_Reff_at_5pp": round(6 * 0.95 * 0.05, 4)},
            {"pathogen": "Polio", "R0": 5, "eff": 0.95, "delta_Reff_at_5pp": round(5 * 0.95 * 0.05, 4)},
        ],
    }

    result = {
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "datasets": {
            "owid_measles_cases": {**URLS["owid_measles_cases"], "bytes": mc_b, "rows": len(mc_rows), "sha256": mc_sha},
            "owid_vacc_cov": {**URLS["owid_vacc_cov"], "bytes": vc_b, "rows": len(vc_rows), "sha256": vc_sha},
            "who_gho_mcv2": {**URLS["who_gho_mcv2"], "bytes": m2_b, "rows": len(m2_json), "sha256": m2_sha},
            "owid_population": {**URLS["owid_population"], "bytes": pop_b, "rows": len(pop_rows), "sha256": pop_sha},
        },
        "test1_global_measles_1980_2024": test1,
        "test2_2024_two_dose_elimination_cliff": test2,
        "test3_post_pandemic_backsliding": test3,
        "test4_theoretical_benchmarks": test4,
    }

    out_path = DATA_DIR / "validation_results.json"
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"WROTE {out_path} ({out_path.stat().st_size} bytes)")
    print("TEST2 TWO-DOSE:", test2["n_countries"], "rho=", test2["spearman_peff_vs_inc"], test2["strata"])
    print("TEST2 DUAL-HIGH EXCEPTIONS:", len(test2["dual_high_outbreak_exceptions_ge20"]))
    print("TEST3 BACKSLIDING:", test3["backsliding_drop_ge_5pp"], "vs STABLE_HIGH:", test3["stable_high_ge_90pct"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
