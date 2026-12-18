#!/usr/bin/env python3
"""
Negative Tamper Regression Suite (20/20 Python+C99, 30/30 with Julia) for NonconvexCyclicPEP v1.0.0.

Zero-float AST-clean Python (0 float literals, 0 bare '/', 0 float() calls).
Constructs 10 adversarial tampered certificates in a temporary directory and asserts
that EVERY verifier chain strictly rejects EVERY tampered input (non-zero exit code).
"""

import argparse
import copy
import json
import pathlib
import subprocess
import sys
import tempfile
from fractions import Fraction


def pjoin(base, *parts):
    return pathlib.Path(base).joinpath(*parts)


def load_json(path):
    return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))


def save_json(path, obj):
    pathlib.Path(path).write_text(json.dumps(obj, indent=2), encoding="utf-8")


def qstr(fr):
    if fr.denominator == 1:
        return str(fr.numerator)
    return f"{fr.numerator}/{fr.denominator}"


def build_tampered_cases(data_dir, tmp_dir):
    """Build 10 distinct adversarial tampered inputs (7 discrete + 3 continuum)."""
    cases = []

    hb3 = load_json(pjoin(data_dir, "periodic_hb_T3_q_m1.json"))
    gd2 = load_json(pjoin(data_dir, "cyclic_gd_T2_q_m1_20.json"))
    hb2 = load_json(pjoin(data_dir, "periodic_hb_T2_q_m1_4.json"))
    cont = load_json(pjoin(data_dir, "continuum_certificates.json"))

    # 1. Mutated negative effective weight slack (w0_eff < 0)
    c1 = copy.deepcopy(hb3)
    v0 = Fraction(c1["v"][0])
    cg0_bad = v0 + Fraction(1, 10)
    c1["c_g0"] = qstr(cg0_bad)
    c1["w0_eff"] = qstr(v0 - cg0_bad)
    p1 = pjoin(tmp_dir, "neg_01_weight_slack.json")
    save_json(p1, c1)
    cases.append(("neg_01_negative_weight_slack", "cert", p1))

    # 2. Negative diagonal pivot in Lyapunov matrix P
    c2 = copy.deepcopy(hb3)
    c2["P_upper"][0] = qstr(-Fraction(c2["P_upper"][0]))
    p2 = pjoin(tmp_dir, "neg_02_negative_P.json")
    save_json(p2, c2)
    cases.append(("neg_02_negative_pivot_P", "cert", p2))

    # 3. Broken f-flow balance
    c3 = copy.deepcopy(gd2)
    c3["lam"][0] = qstr(Fraction(c3["lam"][0]) + Fraction(1, 1000))
    p3 = pjoin(tmp_dir, "neg_03_f_balance.json")
    save_json(p3, c3)
    cases.append(("neg_03_broken_f_balance", "cert", p3))

    # 4. Inconsistent c1 != (2/T) * sum(v)
    c4 = copy.deepcopy(gd2)
    c4["c1_exact"] = qstr(Fraction(c4["c1_exact"]) + Fraction(1, 10000))
    p4 = pjoin(tmp_dir, "neg_04_wrong_c1.json")
    save_json(p4, c4)
    cases.append(("neg_04_wrong_c1_sum", "cert", p4))

    # 5. Non-PSD S matrix (inflating v[2] and c1 consistently breaks S >= 0)
    c5 = copy.deepcopy(gd2)
    c5["v"][2] = qstr(Fraction(c5["v"][2]) + Fraction(1, 2))
    c5["c1_exact"] = qstr(Fraction(c5["c1_exact"]) + Fraction(1, 2))
    p5 = pjoin(tmp_dir, "neg_05_non_psd_S.json")
    save_json(p5, c5)
    cases.append(("neg_05_non_psd_S_step", "cert", p5))

    # 6. Forged finite-horizon crossover threshold N0 = 1
    c6 = copy.deepcopy(hb3)
    c6["N0_crossover"] = 1
    p6 = pjoin(tmp_dir, "neg_06_wrong_N0.json")
    save_json(p6, c6)
    cases.append(("neg_06_wrong_crossover_N0", "cert", p6))

    # 7. Forged GD SOS dominance witness (negative tau)
    c7 = copy.deepcopy(hb2)
    c7["gd_sos"]["tau"] = qstr(-Fraction(c7["gd_sos"]["tau"]))
    p7 = pjoin(tmp_dir, "neg_07_tampered_gd_sos.json")
    save_json(p7, c7)
    cases.append(("neg_07_tampered_gd_sos", "cert", p7))

    # 8. Tampered Bernstein coefficient in continuum polynomial
    k8 = copy.deepcopy(cont)
    k8["t2_cyclic_gd_continuum"]["polynomials"]["D_pos"]["leaves"][0]["bernstein"][0] = qstr(
        Fraction(k8["t2_cyclic_gd_continuum"]["polynomials"]["D_pos"]["leaves"][0]["bernstein"][0]) - Fraction(1)
    )
    p8 = pjoin(tmp_dir, "neg_08_tampered_bernstein.json")
    save_json(p8, k8)
    cases.append(("neg_08_tampered_bernstein_coeff", "continuum", p8))

    # 9. Overstated Regime-1 asymptotic blow-up radius (breaks tail bound)
    k9 = copy.deepcopy(cont)
    vc9 = k9["t2_cyclic_gd_continuum"]["polynomials"]["gd_u_vanishing_ord2"]["vanishing_cert"]
    vc9["asym_radius"] = "28/125"
    vc9["leaves"] = []
    p9 = pjoin(tmp_dir, "neg_09_tampered_radius.json")
    save_json(p9, k9)
    cases.append(("neg_09_tampered_regime1_radius", "continuum", p9))

    # 10. Continuum zero-gap coverage hole between Patch 1 and Patch 2
    k10 = copy.deepcopy(cont)
    k10["hb_all_q_continuum"][1]["s_hi"] = qstr(Fraction(1, 3) - Fraction(1, 1000))
    p10 = pjoin(tmp_dir, "neg_10_patch_gap.json")
    save_json(p10, k10)
    cases.append(("neg_10_continuum_patch_gap", "continuum", p10))

    return cases


def run_chain_negative(chain, cases, repo_root, c99_bin):
    passed = 0
    for name, kind, fpath in cases:
        flag = "--single-cert" if kind == "cert" else "--single-continuum"
        if chain == "python":
            cmd = [sys.executable, str(pjoin(repo_root, "python", "verify_cyclic_pep.py")), flag, str(fpath)]
        elif chain == "c99":
            cmd = [str(c99_bin), flag, str(fpath)]
        elif chain == "julia":
            cmd = ["julia", "--startup-file=no", str(pjoin(repo_root, "julia", "verify_cyclic_pep.jl")), flag, str(fpath)]
        else:
            raise ValueError(f"Unknown chain: {chain}")
        res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if res.returncode == 0:
            raise AssertionError(f"[{chain}] FAILED to reject tampered case {name}!\nstdout: {res.stdout}")
        passed += 1
    return passed


def main():
    ap = argparse.ArgumentParser(description="Negative tamper regression suite for NonconvexCyclicPEP v1.0.0")
    ap.add_argument("--chains", default="python", help="Comma-separated chains: python,c99,julia")
    ap.add_argument("--c99-bin", default="/tmp/verify_cyclic_pep", help="Path to compiled C99 verifier binary")
    args = ap.parse_args()

    repo_root = pathlib.Path(__file__).resolve().parent.parent
    data_dir = pjoin(repo_root, "data")
    chains = [c.strip() for c in args.chains.split(",") if c.strip()]

    with tempfile.TemporaryDirectory(prefix="nc_cyclic_neg_") as tmp:
        cases = build_tampered_cases(data_dir, tmp)
        total_passed = 0
        summary = []
        for ch in chains:
            n_ok = run_chain_negative(ch, cases, repo_root, args.c99_bin)
            total_passed += n_ok
            summary.append(f"{ch}={n_ok}/{len(cases)}")
        print(f"PASS [Negative Tamper Suite]: {total_passed}/{len(cases) * len(chains)} rejected ({', '.join(summary)})")


if __name__ == "__main__":
    main()
