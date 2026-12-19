#!/usr/bin/env python3
"""
Negative Tamper Regression Suite (55/55 across Python + C99 + Julia + SHA256 + Lean sync)
for NonconvexCyclicPEP v1.2.0.

Zero-float AST-clean Python (0 float literals, 0 bare '/', 0 float() calls).
Constructs 17 adversarial tampered certificates (including the exact referee alpha = -100
attack with recomputed SHA-256 manifest, beta/h0/gd_pivot tampers, forged N0_all_crossover,
tampered phase-transition crossing polynomial & Bernstein derivative leaf, and Lean
coefficient tampers) in a temporary directory and asserts that EVERY verifier chain
strictly rejects EVERY tampered input (non-zero exit code).
"""

import argparse
import copy
import hashlib
import json
import pathlib
import shutil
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
    """Build 17 distinct adversarial tampered inputs (8 discrete + 7 continuum + 2 phase-transition)."""
    cases = []

    hb3 = load_json(pjoin(data_dir, "periodic_hb_T3_q_m1.json"))
    gd2 = load_json(pjoin(data_dir, "cyclic_gd_T2_q_m1_20.json"))
    hb2 = load_json(pjoin(data_dir, "periodic_hb_T2_q_m1_4.json"))
    cont = load_json(pjoin(data_dir, "continuum_certificates.json"))
    phase = load_json(pjoin(data_dir, "phase_transition_certificate.json"))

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

    # 11. EXACT REFEREE ATTACK: mutate Patch 0 alpha_u from ["19/10"] to ["-100"]
    k11 = copy.deepcopy(cont)
    k11["hb_all_q_continuum"][0]["alpha_u"] = ["-100"]
    p11 = pjoin(tmp_dir, "neg_11_referee_alpha_m100.json")
    save_json(p11, k11)
    cases.append(("neg_11_referee_alpha_m100", "continuum", p11))

    # 12. Mutate Patch 1 beta_u[0] (must fail 4x4 S_sc reconstruction!)
    k12 = copy.deepcopy(cont)
    k12["hb_all_q_continuum"][1]["beta_u"][0] = qstr(Fraction(k12["hb_all_q_continuum"][1]["beta_u"][0]) + Fraction(1, 100))
    p12 = pjoin(tmp_dir, "neg_12_tampered_hb_beta.json")
    save_json(p12, k12)
    cases.append(("neg_12_tampered_hb_beta", "continuum", p12))

    # 13. Mutate Period-2 GD h0_s[0] (must fail 13-poly symbolic reconstruction!)
    k13 = copy.deepcopy(cont)
    k13["t2_cyclic_gd_continuum"]["h0_s"][0] = qstr(Fraction(k13["t2_cyclic_gd_continuum"]["h0_s"][0]) + Fraction(1, 100))
    p13 = pjoin(tmp_dir, "neg_13_tampered_t2_h0.json")
    save_json(p13, k13)
    cases.append(("neg_13_tampered_t2_h0", "continuum", p13))

    # 14. Forged unconditional all-integer crossover threshold N0_all_crossover = 4
    c14 = copy.deepcopy(hb3)
    c14["N0_all_crossover"] = 4
    p14 = pjoin(tmp_dir, "neg_14_forged_N0_all.json")
    save_json(p14, c14)
    cases.append(("neg_14_forged_N0_all", "cert", p14))

    # 15. Mutate Patch 2 gd_pivot_u[0] (must fail GD polynomial reconstruction!)
    k15 = copy.deepcopy(cont)
    k15["hb_all_q_continuum"][2]["gd_pivot_u"][0] = qstr(Fraction(k15["hb_all_q_continuum"][2]["gd_pivot_u"][0]) + Fraction(1, 10))
    p15 = pjoin(tmp_dir, "neg_15_tampered_gd_pivot.json")
    save_json(p15, k15)
    cases.append(("neg_15_tampered_gd_pivot", "continuum", p15))

    # 16. Tamper phase-transition crossing polynomial P_cross_coeffs[0] (must fail Bezout factorization!)
    ph16 = copy.deepcopy(phase)
    ph16["P_cross_coeffs"][0] = str(int(ph16["P_cross_coeffs"][0]) + 1)
    p16 = pjoin(tmp_dir, "neg_16_tampered_phase_poly.json")
    save_json(p16, ph16)
    cases.append(("neg_16_tampered_phase_poly", "phase", p16))

    # 17. Tamper phase-transition derivative Bernstein leaf bs[0] (must fail 1-leaf Bernstein check!)
    ph17 = copy.deepcopy(phase)
    ph17["dP_bernstein_leaf"]["bs"][0] = str(int(ph17["dP_bernstein_leaf"]["bs"][0]) - 1)
    p17 = pjoin(tmp_dir, "neg_17_tampered_phase_bernstein.json")
    save_json(p17, ph17)
    cases.append(("neg_17_tampered_phase_bernstein", "phase", p17))

    # 18. Tamper converse common-root numerator N_c[0] (must fail converse homogeneous division identity!)
    ph18 = copy.deepcopy(phase)
    ph18["converse_Nc_coeffs"][0] = str(int(ph18["converse_Nc_coeffs"][0]) + 1)
    p18 = pjoin(tmp_dir, "neg_18_tampered_converse_Nc.json")
    save_json(p18, ph18)
    cases.append(("neg_18_tampered_converse_Nc", "phase", p18))

    # 19. Tamper converse denominator D_c Bernstein leaf bs[0] (must fail 1-leaf Bernstein positivity!)
    ph19 = copy.deepcopy(phase)
    ph19["converse_Dc_bernstein_leaf"]["bs"][0] = str(int(ph19["converse_Dc_bernstein_leaf"]["bs"][0]) - 1)
    p19 = pjoin(tmp_dir, "neg_19_tampered_converse_Dc_bern.json")
    save_json(p19, ph19)
    cases.append(("neg_19_tampered_converse_Dc_bern", "phase", p19))

    return cases


def run_recomputed_sha256_alpha_attack(data_dir, tmp_dir, chains, repo_root, c99_bin):
    """Exact referee full-manifest attack: mutate alpha_u = -100 AND recompute SHA256SUMS.txt."""
    atk_dir = pjoin(tmp_dir, "alpha_m100_manifest_attack")
    shutil.copytree(data_dir, atk_dir)
    cpath = pjoin(atk_dir, "continuum_certificates.json")
    cont = load_json(cpath)
    cont["hb_all_q_continuum"][0]["alpha_u"] = ["-100"]
    save_json(cpath, cont)
    # Recompute SHA256SUMS.txt so manifest integrity passes — symbolic reconstruction MUST reject!
    lines = []
    for p in sorted(atk_dir.glob("*.json")):
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        lines.append(f"{h}  {p.name}")
    pjoin(atk_dir, "SHA256SUMS.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")

    rejected = 0
    for ch in chains:
        if ch == "python":
            cmd = [sys.executable, str(pjoin(repo_root, "python", "verify_cyclic_pep.py")), "--data-dir", str(atk_dir)]
        elif ch == "c99":
            cmd = [str(c99_bin), str(atk_dir)]
        elif ch == "julia":
            cmd = ["julia", "--startup-file=no", str(pjoin(repo_root, "julia", "verify_cyclic_pep.jl")), str(atk_dir)]
        else:
            raise ValueError(f"Unknown chain: {ch}")
        res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if res.returncode == 0:
            raise AssertionError(f"[{ch}] FAILED to reject recomputed-SHA256 alpha=-100 attack!")
        rejected += 1
    return rejected


def run_lean_coeff_tamper_test(repo_root, tmp_dir):
    """Verify Python --check-lean rejects a 1-coefficient tamper inside ContinuumHeavyBall.lean."""
    fake_root = pjoin(tmp_dir, "lean_tamper_repo")
    shutil.copytree(pjoin(repo_root, "lean", "NonconvexCyclicPEP"), pjoin(fake_root, "lean", "NonconvexCyclicPEP"))
    shutil.copytree(pjoin(repo_root, "data"), pjoin(fake_root, "data"))
    hb_lean = pjoin(fake_root, "lean", "NonconvexCyclicPEP", "ContinuumHeavyBall.lean")
    txt = hb_lean.read_text(encoding="utf-8")
    if "def alphaPoly : List Int := [19]" not in txt:
        raise AssertionError("Expected Patch0 alphaPoly := [19] in ContinuumHeavyBall.lean")
    hb_lean.write_text(txt.replace("def alphaPoly : List Int := [19]", "def alphaPoly : List Int := [-100]", 1), encoding="utf-8")
    sys.path.insert(0, str(pjoin(repo_root, "python")))
    import verify_cyclic_pep as vcp
    cont = load_json(pjoin(fake_root, "data", "continuum_certificates.json"))
    phase = load_json(pjoin(fake_root, "data", "phase_transition_certificate.json"))
    disc = [
        load_json(p)
        for p in sorted(pjoin(fake_root, "data").glob("*.json"))
        if p.name not in ("continuum_certificates.json", "phase_transition_certificate.json")
    ]
    try:
        vcp.verify_lean_sync(fake_root, disc, cont, phase)
    except AssertionError:
        return 1
    raise AssertionError("verify_lean_sync FAILED to reject alphaPoly := [-100] tamper in ContinuumHeavyBall.lean!")


def run_chain_negative(chain, cases, repo_root, c99_bin):
    passed = 0
    for name, kind, fpath in cases:
        if kind == "cert":
            flag = "--single-cert"
        elif kind == "continuum":
            flag = "--single-continuum"
        else:
            flag = "--single-phase"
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
    ap = argparse.ArgumentParser(description="Negative tamper regression suite for NonconvexCyclicPEP v1.2.1")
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
        n_sha = run_recomputed_sha256_alpha_attack(data_dir, tmp, chains, repo_root, args.c99_bin)
        n_lean = run_lean_coeff_tamper_test(repo_root, tmp)
        print(
            f"PASS [Negative Tamper Suite]: {total_passed}/{len(cases) * len(chains)} single-file rejected "
            f"({', '.join(summary)}) | Recomputed-SHA256 alpha=-100 rejected ({n_sha}/{len(chains)}) | "
            f"Lean coeff tamper rejected ({n_lean}/1)"
        )


if __name__ == "__main__":
    main()
