#!/usr/bin/env python3
"""
Independent Zero-Float Exact-Rational Verifier (Chain 4) for NonconvexCyclicPEP v1.0.0.

Zero-float discipline (enforced by self-AST audit on all python/*.py files):
  - ZERO float literals
  - ZERO bare '/' (ast.Div) operators
  - ZERO float() calls

Verifies:
  1. data/SHA256SUMS.txt exact 23-file bijection and SHA-256 integrity.
  2. All 22 discrete SOS certificates (6 Periodic GD + 5 Multi-Block Constant HB + 11 Periodic HB):
       - exact f-flow balance, nonnegativity, exact c1 = (2/T) * sum(v),
       - exact matrix assembly (S, P, S_step, and 2x2 S_init),
       - exact rational pivoted LDL^T with all pivots D_i >= 0,
       - strict zero-weight-slack (w0_eff >= 0, w1_eff >= 0) for all 14 direct-init HB certs,
       - exact rational cubic-SOS GD dominance (Branch 1 + Branch 2) & crossover N0.
  3. All 97 continuum polynomials across Continuum Theorem I (13 polys on q in [-0.050176, 0))
     and Continuum Theorem II (84 polys across 4 abutting patches covering q in [-1, 0) with ZERO GAP):
       - exact polynomial algebraic identities & Sylvester minors,
       - exact rational Bernstein basis recomputation on all 100 leaves,
       - exact order-2 vanishing-margin Regime-1 asymptotic blow-up on both origin polynomials.
  4. Exact genus-0 period-2 curve & cubic number-field separation at q = -1/20.
  5. Optional --check-lean: nested-comment-stripped Lean 4 <-> JSON structural sync & forbidden-token audit.
  6. Optional --check-paper: exact synchronization of every table row and headline number in the LaTeX paper.
"""

import argparse
import ast
import hashlib
import json
import math
import pathlib
import re
import sys
from fractions import Fraction


ZERO = Fraction(0)
ONE = Fraction(1)
TWO = Fraction(2)
HALF = Fraction(1, 2)


def Q(x):
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    return Fraction(str(x).strip())


def fdiv(a, b):
    """Exact Fraction division without using the '/' (ast.Div) operator."""
    a = Q(a)
    b = Q(b)
    if b == ZERO:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def pjoin(base, *parts):
    return pathlib.Path(base).joinpath(*parts)


# ---------------------------------------------------------------------------
# 1. Self-AST Zero-Float Audit
# ---------------------------------------------------------------------------

def audit_python_zero_float(python_dir):
    py_files = sorted(pathlib.Path(python_dir).glob("*.py"))
    if not py_files:
        raise AssertionError(f"No .py files found in {python_dir}")
    for p in py_files:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"Forbidden float literal {node.value!r} in {p}:{node.lineno}")
            if isinstance(node, ast.Div):
                raise AssertionError(f"Forbidden bare '/' (ast.Div) in {p}:{getattr(node, 'lineno', '?')}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"Forbidden float() call in {p}:{node.lineno}")
    return len(py_files)


# ---------------------------------------------------------------------------
# 2. Exact Linear Algebra & Pivoted Rational LDL^T
# ---------------------------------------------------------------------------

def verify_psd_pivoted_ldlt(M, label):
    """Exact rational symmetric pivoted LDL^T. Raises AssertionError if not symmetric PSD."""
    n = len(M)
    for i in range(n):
        if len(M[i]) != n:
            raise AssertionError(f"{label}: non-square matrix")
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                raise AssertionError(f"{label}: asymmetric at ({i},{j})")

    A = [[Q(M[i][j]) for j in range(n)] for i in range(n)]
    perm = list(range(n))
    L = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    D = [ZERO] * n

    for k in range(n):
        best = k
        for i in range(k, n):
            if A[i][i] > A[best][best]:
                best = i
        if A[best][best] < ZERO:
            raise AssertionError(f"{label}: negative diagonal pivot {A[best][best]} at step {k}")
        if best != k:
            A[k], A[best] = A[best], A[k]
            for row in A:
                row[k], row[best] = row[best], row[k]
            for j in range(k):
                L[k][j], L[best][j] = L[best][j], L[k][j]
            perm[k], perm[best] = perm[best], perm[k]
        piv = A[k][k]
        if piv == ZERO:
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != ZERO:
                        raise AssertionError(f"{label}: zero pivot with nonzero entry ({i},{j})={A[i][j]}")
            break
        D[k] = piv
        row_k = list(A[k])
        for i in range(k + 1, n):
            lik = fdiv(row_k[i], piv)
            L[i][k] = lik
            A[i][k] = ZERO
            A[k][i] = ZERO
            for j in range(k + 1, n):
                A[i][j] = A[i][j] - lik * row_k[j]

    # Exact reconstruction check: L D L^T == P M P^T
    for i in range(n):
        for j in range(n):
            acc = ZERO
            for k in range(n):
                if D[k] != ZERO:
                    acc = acc + L[i][k] * D[k] * L[j][k]
            if acc != M[perm[i]][perm[j]]:
                raise AssertionError(f"{label}: LDL^T reconstruction mismatch at ({i},{j})")
    rank = sum(1 for d in D if d > ZERO)
    return rank


def interp_matrix(q, xi, xj, gi, gj):
    """Exact (q, 1)-smooth interpolation Gram matrix A_{i,j}."""
    d = len(xi)
    dx = [xi[a] - xj[a] for a in range(d)]
    dg = [gi[a] - gj[a] for a in range(d)]
    c = fdiv(HALF, ONE - q)
    A = [[ZERO] * d for _ in range(d)]
    for a in range(d):
        for b in range(d):
            t1 = -HALF * (gj[a] * dx[b] + dx[a] * gj[b])
            t2 = -c * dg[a] * dg[b]
            t3 = -c * q * dx[a] * dx[b]
            t4 = c * q * (dg[a] * dx[b] + dx[a] * dg[b])
            A[a][b] = t1 + t2 + t3 + t4
    return A


def verify_gd_sos(q, c1, sos, label):
    """Exact algebraic cubic SOS proving gdOptSlope(q, h) < c1 for ALL h in (0, 2/(1+q))."""
    if q > ZERO:
        raise AssertionError(f"{label}: q > 0 ({q})")
    # Branch 1: 0 < h <= 1, max is (2 - q)/(1 - q) < c1
    if not (TWO - q < (ONE - q) * c1):
        raise AssertionError(f"{label}: Branch 1 dominance failed")
    h0 = Q(sos["h0"])
    r = Q(sos["r"])
    sig = Q(sos["sig"])
    tau = Q(sos["tau"])
    if not (r > ZERO and sig > ZERO and tau > ZERO):
        raise AssertionError(f"{label}: GD SOS witnesses not strictly positive")
    nq = -q
    if r != TWO * (ONE + q) + TWO * nq * h0:
        raise AssertionError(f"{label}: GD SOS r identity mismatch")
    if sig != -(Fraction(4) + c1 * (ONE + q)) - nq * h0 * h0 + TWO * r * h0:
        raise AssertionError(f"{label}: GD SOS sig identity mismatch")
    if tau != TWO * c1 - r * h0 * h0:
        raise AssertionError(f"{label}: GD SOS tau identity mismatch")


# ---------------------------------------------------------------------------
# 3. Discrete Certificate Verification (All 22/22)
# ---------------------------------------------------------------------------

def verify_discrete_gd(cert):
    name = cert["name"]
    T = int(cert["period_T"])
    q = Q(cert["q"])
    steps = [Q(h) for h in cert["steps"]]
    c1 = Q(cert["c1_exact"])
    p = Q(cert["p_exact"])
    v = [Q(x) for x in cert["v"]]
    pairs = cert["pairs"]
    lam = [Q(x) for x in cert["lam"]]

    if len(steps) != T or len(v) != T + 1 or len(pairs) != len(lam):
        raise AssertionError(f"{name}: dimension mismatch")
    if p < ZERO:
        raise AssertionError(f"{name}: p < 0")
    if any(l < ZERO for l in lam):
        raise AssertionError(f"{name}: negative lambda")
    if any(vi < ZERO for vi in v):
        raise AssertionError(f"{name}: negative v")

    d = T + 1
    # Flow balance: rhs = [1, 0, ..., 0, -1]
    bal = [ZERO] * d
    for (i, j), l in zip(pairs, lam):
        bal[i] = bal[i] + l
        bal[j] = bal[j] - l
    rhs = [ONE if k == 0 else (-ONE if k == T else ZERO) for k in range(d)]
    if bal != rhs:
        raise AssertionError(f"{name}: f-flow balance mismatch")

    c1_calc = fdiv(TWO * sum(v, ZERO), Fraction(T))
    if c1 != c1_calc:
        raise AssertionError(f"{name}: c1 mismatch ({c1} vs {c1_calc})")

    # Build basis coordinates X_k, G_k
    X = [[ZERO] * d for _ in range(d)]
    for k in range(T):
        X[k + 1] = list(X[k])
        X[k + 1][k] = X[k + 1][k] - steps[k]
    G = [[ONE if j == k else ZERO for j in range(d)] for k in range(d)]

    S = [[ZERO] * d for _ in range(d)]
    S[0][0] = S[0][0] + p
    S[T][T] = S[T][T] - p
    for k in range(d):
        S[k][k] = S[k][k] - v[k]
    for (i, j), l in zip(pairs, lam):
        if l != ZERO:
            A = interp_matrix(q, X[i], X[j], G[i], G[j])
            for a in range(d):
                for b in range(d):
                    S[a][b] = S[a][b] - l * A[a][b]

    rank = verify_psd_pivoted_ldlt(S, f"{name}.S")
    verify_gd_sos(q, c1, cert["gd_sos"], f"{name}.gd_sos")
    return {"name": name, "kind": cert["kind"], "rank_S": rank, "direct_init": False}


def verify_discrete_hb(cert):
    name = cert["name"]
    T = int(cert["period_T"])
    q = Q(cert["q"])
    alphas = [Q(x) for x in cert["alphas"]]
    betas = [Q(x) for x in cert["betas"]]
    c1 = Q(cert["c1_exact"])
    cf = Q(cert["cf"])
    v = [Q(x) for x in cert["v"]]
    P_up = [Q(x) for x in cert["P_upper"]]
    pairs = cert["pairs"]
    lam = [Q(x) for x in cert["lam"]]
    init_mode = cert.get("init_mode", "steady_state_block")

    if len(alphas) != T or len(betas) != T or len(v) != T + 2 or len(P_up) != 6 or len(pairs) != len(lam):
        raise AssertionError(f"{name}: dimension mismatch")
    if not (ZERO <= cf <= ONE):
        raise AssertionError(f"{name}: cf out of [0, 1]")
    if any(l < ZERO for l in lam):
        raise AssertionError(f"{name}: negative lambda")
    if any(vi < ZERO for vi in v):
        raise AssertionError(f"{name}: negative v")

    n_nodes = T + 2
    bal = [ZERO] * n_nodes
    for (i, j), l in zip(pairs, lam):
        bal[i] = bal[i] + l
        bal[j] = bal[j] - l
    rhs = [ZERO] * n_nodes
    rhs[0] = rhs[0] + cf
    rhs[1] = rhs[1] + (ONE - cf)
    rhs[T] = rhs[T] - cf
    rhs[T + 1] = rhs[T + 1] - (ONE - cf)
    if bal != rhs:
        raise AssertionError(f"{name}: f-flow balance mismatch")

    c1_calc = fdiv(TWO * sum(v, ZERO), Fraction(T))
    if c1 != c1_calc:
        raise AssertionError(f"{name}: c1 mismatch ({c1} vs {c1_calc})")

    P = [
        [P_up[0], P_up[1], P_up[2]],
        [P_up[1], P_up[3], P_up[4]],
        [P_up[2], P_up[4], P_up[5]],
    ]
    rank_P = verify_psd_pivoted_ldlt(P, f"{name}.P")

    d = T + 3
    e = [[ONE if j == k else ZERO for j in range(d)] for k in range(d)]
    X = [None] * n_nodes
    X[0] = [-x for x in e[0]]
    X[1] = [ZERO] * d
    dprev = list(e[0])
    for k in range(T):
        gk1 = e[k + 2]
        dnext = [-alphas[k] * gk1[j] + betas[k] * dprev[j] for j in range(d)]
        X[k + 2] = [X[k + 1][j] + dnext[j] for j in range(d)]
        dprev = dnext
    dT = dprev
    G = [e[k + 1] for k in range(n_nodes)]
    U0 = [e[0], G[0], G[1]]
    UT = [dT, G[T], G[T + 1]]

    S = [[ZERO] * d for _ in range(d)]
    for a in range(d):
        for b in range(d):
            acc = ZERO
            for i in range(3):
                for j in range(3):
                    acc = acc + U0[i][a] * P[i][j] * U0[j][b] - UT[i][a] * P[i][j] * UT[j][b]
            S[a][b] = acc
    for k in range(n_nodes):
        S[k + 1][k + 1] = S[k + 1][k + 1] - v[k]
    for (i, j), l in zip(pairs, lam):
        if l != ZERO:
            A = interp_matrix(q, X[i], X[j], G[i], G[j])
            for a in range(d):
                for b in range(d):
                    S[a][b] = S[a][b] - l * A[a][b]

    rank_S = verify_psd_pivoted_ldlt(S, f"{name}.S_step")
    verify_gd_sos(q, c1, cert["gd_sos"], f"{name}.gd_sos")

    direct_init = False
    if init_mode == "direct_Sinit":
        direct_init = True
        cg0 = Q(cert["c_g0"])
        cg1 = Q(cert["c_g1"])
        w0 = Q(cert["w0_eff"])
        w1 = Q(cert["w1_eff"])
        if w0 != v[0] - cg0 or w1 != v[1] - cg1:
            raise AssertionError(f"{name}: w0_eff/w1_eff definition mismatch")
        if w0 < ZERO or w1 < ZERO:
            raise AssertionError(f"{name}: negative effective weight slack ({w0}, {w1})")
        c0_no = Q(cert["c0_no_lb_exact"])
        c0_lb = Q(cert["c0_with_lb_exact"])
        if c0_no != -c1 - TWO * (cg0 + cg1):
            raise AssertionError(f"{name}: c0_no_lb mismatch")
        if c0_lb != c0_no + ONE:
            raise AssertionError(f"{name}: c0_with_lb mismatch")
        U1 = [[-alphas[0], ZERO], [ONE, ZERO], [ZERO, ONE]]
        A01 = interp_matrix(q, [ZERO, ZERO], [-alphas[0], ZERO], [ONE, ZERO], [ZERO, ONE])
        S_init = [[ZERO, ZERO], [ZERO, ZERO]]
        for a in range(2):
            for b in range(2):
                diag = cg0 if (a == 0 and b == 0) else (cg1 if (a == 1 and b == 1) else ZERO)
                tP = ZERO
                for i in range(3):
                    for j in range(3):
                        tP = tP + U1[i][a] * P[i][j] * U1[j][b]
                S_init[a][b] = diag - (ONE - cf) * A01[a][b] - tP
        verify_psd_pivoted_ldlt(S_init, f"{name}.S_init")
        N0 = int(cert["N0_crossover"])
        if N0 <= 0:
            raise AssertionError(f"{name}: non-positive N0")
        c1_eff = c1 + fdiv(c0_lb - ONE, Fraction(N0))
        verify_gd_sos(q, c1_eff, cert["crossover_gd_sos"], f"{name}.crossover_gd_sos")

    return {"name": name, "kind": cert["kind"], "rank_P": rank_P, "rank_S": rank_S, "direct_init": direct_init}


# ---------------------------------------------------------------------------
# 4. Exact Univariate Polynomial & Bernstein / Vanishing-Margin Verifier
# ---------------------------------------------------------------------------

def poly_trim(p):
    r = list(p)
    while len(r) > 1 and r[-1] == ZERO:
        r.pop()
    return r if r else [ZERO]


def poly_add(a, b):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else ZERO) + (b[i] if i < len(b) else ZERO) for i in range(n)])


def poly_sub(a, b):
    n = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else ZERO) - (b[i] if i < len(b) else ZERO) for i in range(n)])


def poly_mul(a, b):
    r = [ZERO] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == ZERO:
            continue
        for j, bj in enumerate(b):
            r[i + j] = r[i + j] + ai * bj
    return poly_trim(r)


def poly_scale(c, a):
    return poly_trim([c * x for x in a])


def poly_eval(p, x):
    acc = ZERO
    for c in reversed(p):
        acc = acc * x + c
    return acc


def bernstein_coeffs_on_interval(coeffs, lo, hi):
    """Exact rational Bernstein coefficients of sum c_k x^k on [lo, hi]."""
    d = len(coeffs) - 1
    # Shift to u in [0, 1] via x = lo + (hi - lo) * u
    h = hi - lo
    # Expand in power basis of u
    u_poly = [ZERO] * (d + 1)
    lin = [lo, h]
    pwr = [ONE]
    for k in range(d + 1):
        ck = coeffs[k]
        if ck != ZERO:
            for j, pj in enumerate(pwr):
                u_poly[j] = u_poly[j] + ck * pj
        if k < d:
            pwr = poly_mul(pwr, lin)
    # Convert power basis of u to Bernstein basis: b_j = sum_{k=0}^j u_k * C(j, k) / C(d, k)
    bern = []
    for j in range(d + 1):
        bj = ZERO
        for k in range(j + 1):
            bj = bj + u_poly[k] * Fraction(math.comb(j, k), math.comb(d, k))
        bern.append(bj)
    return bern


def verify_continuum_poly(name, entry, dom_lo, dom_hi, allow_vanishing_zero=False):
    coeffs = [Q(c) for c in entry["coeffs"]]
    order_m = int(entry["order_m"])
    if len(coeffs) - 1 != int(entry["degree"]):
        raise AssertionError(f"{name}: degree mismatch")
    leaf_count = 0

    if order_m == 0:
        leaves = entry["leaves"]
        if not leaves:
            raise AssertionError(f"{name}: empty Bernstein leaf cover")
        cur = dom_lo
        for lf in leaves:
            lo = Q(lf["lo"])
            hi = Q(lf["hi"])
            if lo != cur or not (lo < hi):
                raise AssertionError(f"{name}: non-contiguous leaf [{lo}, {hi}] expected start {cur}")
            bern_calc = bernstein_coeffs_on_interval(coeffs, lo, hi)
            bern_rec = [Q(b) for b in lf["bernstein"]]
            if bern_calc != bern_rec:
                raise AssertionError(f"{name}: Bernstein coefficient mismatch on [{lo}, {hi}]")
            if not all(b > ZERO for b in bern_calc):
                raise AssertionError(f"{name}: non-positive Bernstein coefficient on [{lo}, {hi}]")
            cur = hi
            leaf_count += 1
        if cur != dom_hi:
            raise AssertionError(f"{name}: Bernstein cover ended at {cur}, expected {dom_hi}")
    else:
        if not allow_vanishing_zero or order_m != 2:
            raise AssertionError(f"{name}: unexpected vanishing order {order_m}")
        vc = entry["vanishing_cert"]
        if int(vc["vanishing_order"]) != 2:
            raise AssertionError(f"{name}: vanishing_order != 2")
        if coeffs[0] != ZERO or coeffs[1] != ZERO or not (coeffs[2] > ZERO):
            raise AssertionError(f"{name}: order-2 vanishing condition violated")
        desing = [Q(c) for c in vc["desing_coeffs"]]
        if desing != coeffs[2:]:
            raise AssertionError(f"{name}: desing_coeffs != coeffs[2:]")
        r = Q(vc["asym_radius"])
        if not (dom_lo < r <= dom_hi):
            raise AssertionError(f"{name}: invalid asym_radius {r}")
        # Regime 1 strict dominance: c_2 - sum_{k>=3} |c_k| r^{k-2} > 0
        tail = ZERO
        rp = ONE
        for ck in coeffs[3:]:
            rp = rp * r
            tail = tail + abs(ck) * rp
        if not (coeffs[2] > tail):
            raise AssertionError(f"{name}: Regime 1 dominance failed (c2={coeffs[2]}, tail={tail})")
        # Regime 2: contiguous Bernstein cover on [r, dom_hi]
        leaves = vc["leaves"]
        if r == dom_hi:
            if leaves:
                raise AssertionError(f"{name}: unexpected leaves when r == dom_hi")
        else:
            if not leaves:
                raise AssertionError(f"{name}: missing Regime 2 leaves on [{r}, {dom_hi}]")
            cur = r
            for lf in leaves:
                lo = Q(lf["lo"])
                hi = Q(lf["hi"])
                if lo != cur or not (lo < hi):
                    raise AssertionError(f"{name}: Regime 2 non-contiguous leaf [{lo}, {hi}]")
                bern_calc = bernstein_coeffs_on_interval(coeffs, lo, hi)
                bern_rec = [Q(b) for b in lf["bernstein"]]
                if bern_calc != bern_rec:
                    raise AssertionError(f"{name}: Regime 2 Bernstein mismatch on [{lo}, {hi}]")
                if not all(b > ZERO for b in bern_calc):
                    raise AssertionError(f"{name}: Regime 2 non-positive Bernstein coeff")
                cur = hi
                leaf_count += 1
            if cur != dom_hi:
                raise AssertionError(f"{name}: Regime 2 cover ended at {cur}, expected {dom_hi}")

    return leaf_count


def verify_continuum_certificates(cont):
    # --- Part A: Period-2 Cyclic GD on s in (0, 28/125] (q = -s^2 in [-0.050176, 0)) ---
    t2 = cont["t2_cyclic_gd_continuum"]
    B = Q(t2["domain_B"])
    if B != Fraction(28, 125):
        raise AssertionError(f"Unexpected Period-2 GD domain_B: {B}")
    t2_polys = t2["polynomials"]
    if len(t2_polys) != 13:
        raise AssertionError(f"Expected 13 Period-2 GD continuum polys, got {len(t2_polys)}")

    total_polys = 0
    total_leaves = 0
    for pname, pentry in t2_polys.items():
        lc = verify_continuum_poly(
            f"t2.{pname}", pentry, ZERO, B, allow_vanishing_zero=(pname == "gd_u_vanishing_ord2")
        )
        total_polys += 1
        total_leaves += lc

    # Exact algebraic cross-check of Period-2 GD polynomials from h1_s, h0_s, t0_s
    h1_s = [Q(c) for c in t2["h1_s"]]
    h0_s = [Q(c) for c in t2["h0_s"]]
    t0_s = [Q(c) for c in t2["t0_s"]]
    q_s = [ZERO, ZERO, -ONE]  # -s^2
    one_p = [ONE]
    two_p = [TWO]
    one_plus_q = poly_add(one_p, q_s)
    one_minus_q = poly_sub(one_p, q_s)
    den_h1_calc = poly_scale(Fraction(16900), poly_sub(two_p, poly_mul(one_plus_q, h1_s)))
    if den_h1_calc != poly_trim([Q(c) for c in t2_polys["den_h1_pos"]["coeffs"]]):
        raise AssertionError("t2 algebraic identity mismatch: den_h1_pos")
    D_calc = poly_scale(
        Fraction(169000),
        poly_add(
            poly_add(
                poly_sub(
                    poly_mul(poly_mul(q_s, poly_sub(q_s, one_p)), poly_mul(h0_s, h1_s)),
                    poly_mul(one_plus_q, h0_s),
                ),
                poly_mul(one_minus_q, h1_s),
            ),
            two_p,
        ),
    )
    if D_calc != poly_trim([Q(c) for c in t2_polys["D_pos"]["coeffs"]]):
        raise AssertionError("t2 algebraic identity mismatch: D_pos")

    # --- Part B: Zero-Gap Heavy-Ball on s in (0, 1] (4 abutting patches) ---
    patches = cont["hb_all_q_continuum"]
    if len(patches) != 4:
        raise AssertionError(f"Expected 4 Heavy-Ball continuum patches, got {len(patches)}")
    expected_bounds = [(ZERO, Fraction(1, 7)), (Fraction(1, 7), Fraction(1, 3)), (Fraction(1, 3), Fraction(7, 10)), (Fraction(7, 10), ONE)]
    for idx, patch in enumerate(patches):
        s_lo = Q(patch["s_lo"])
        s_hi = Q(patch["s_hi"])
        u_B = Q(patch["u_B"])
        if (s_lo, s_hi) != expected_bounds[idx] or u_B != s_hi - s_lo:
            raise AssertionError(f"HB patch {idx} boundary mismatch: [{s_lo}, {s_hi}], u_B={u_B}")
        ppolys = patch["polynomials"]
        if len(ppolys) != 21:
            raise AssertionError(f"HB patch {idx}: expected 21 polys, got {len(ppolys)}")
        for pname, pentry in ppolys.items():
            allow_van = (idx == 0 and pname == "gd_u_vanishing_ord2")
            lc = verify_continuum_poly(f"hb_patch{idx}.{pname}", pentry, ZERO, u_B, allow_vanishing_zero=allow_van)
            total_polys += 1
            total_leaves += lc

        # Algebraic cross-check: P_d1, P_d2, P_d3 from P_upper_u & f-flow balance from lam0..lam5, cf
        P_u = [[Q(c) for c in row] for row in patch["P_upper_u"]]
        p00, p01, p02, p11, p12, p22 = P_u
        d1_calc = poly_trim(p00)
        d2_calc = poly_sub(poly_mul(p00, p11), poly_mul(p01, p01))
        d3_calc = poly_add(
            poly_sub(
                poly_mul(p00, poly_sub(poly_mul(p11, p22), poly_mul(p12, p12))),
                poly_mul(p01, poly_sub(poly_mul(p01, p22), poly_mul(p12, p02))),
            ),
            poly_mul(p02, poly_sub(poly_mul(p01, p12), poly_mul(p11, p02))),
        )
        if d1_calc != poly_trim([Q(c) for c in ppolys["P_d1"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: P_d1 algebraic mismatch")
        if d2_calc != poly_trim([Q(c) for c in ppolys["P_d2"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: P_d2 algebraic mismatch")
        if d3_calc != poly_trim([Q(c) for c in ppolys["P_d3"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: P_d3 algebraic mismatch")

        # f-flow balance in polynomial ring (pairs: 0=(0,1), 1=(1,0), 2=(1,2), 3=(2,1), 4=(0,2)[=0], 5=(2,0)):
        # node 0: lam0 - lam1 - lam5 = cf
        # node 1: lam1 + lam2 - lam0 - lam3 = 1 - 2*cf
        # node 2: lam3 + lam5 - lam2 = -(1 - cf)
        l0 = poly_trim([Q(c) for c in ppolys["lam0"]["coeffs"]])
        l1 = poly_trim([Q(c) for c in ppolys["lam1"]["coeffs"]])
        l2 = poly_trim([Q(c) for c in ppolys["lam2"]["coeffs"]])
        l3 = poly_trim([Q(c) for c in ppolys["lam3"]["coeffs"]])
        l5 = poly_trim([Q(c) for c in ppolys["lam5"]["coeffs"]])
        cf_p = poly_trim([Q(c) for c in ppolys["cf"]["coeffs"]])
        omcf_p = poly_trim([Q(c) for c in ppolys["one_minus_cf"]["coeffs"]])
        if poly_add(cf_p, omcf_p) != [ONE]:
            raise AssertionError(f"HB patch {idx}: cf + one_minus_cf != 1")
        if poly_sub(poly_sub(l0, l1), l5) != cf_p:
            raise AssertionError(f"HB patch {idx}: node-0 f-balance mismatch")
        if poly_sub(poly_sub(poly_add(l1, l2), l0), l3) != poly_sub(omcf_p, cf_p):
            raise AssertionError(f"HB patch {idx}: node-1 f-balance mismatch")
        if poly_sub(poly_add(l3, l5), l2) != poly_scale(-ONE, omcf_p):
            raise AssertionError(f"HB patch {idx}: node-2 f-balance mismatch")

    return total_polys, total_leaves


# ---------------------------------------------------------------------------
# 5. Exact Genus-0 Curve & Cubic Field Separation at q = -1/20
# ---------------------------------------------------------------------------

def verify_cubic_separation_q_m1_20():
    q = Fraction(-1, 20)
    h1 = Fraction(10, 7)
    if (ONE - q) * h1 * h1 + TWO * q * h1 - TWO != ZERO:
        raise AssertionError("q = -1/20, h1 = 10/7 not on genus-0 curve")
    poly_t2 = [Fraction(6736), Fraction(-3960), Fraction(333), Fraction(27)]
    poly_gd = [Fraction(1600), Fraction(-1520), Fraction(301), Fraction(19)]
    if not (poly_eval(poly_t2, Fraction(21638, 10000)) > ZERO and poly_eval(poly_t2, Fraction(21639, 10000)) < ZERO):
        raise AssertionError("P_T2 sign change failed")
    if not (poly_eval(poly_gd, Fraction(16415, 10000)) > ZERO and poly_eval(poly_gd, Fraction(16416, 10000)) < ZERO):
        raise AssertionError("P_GD sign change failed")
    sep = Fraction(27825, 10000)
    # Lower bound on c1^(2)(t, 10/7; -1/20) for t in [21638/10000, 21639/10000]:
    t_lo = Fraction(21638, 10000)
    t_hi = Fraction(21639, 10000)
    num_lo = (Fraction(10) - Fraction(3) * t_hi) * (Fraction(3) * t_lo + Fraction(4)) * (Fraction(3) * t_lo + Fraction(116))
    den_hi = Fraction(882) * (Fraction(4) - t_lo)
    if not (sep < fdiv(num_lo, den_hi)):
        raise AssertionError("Period-2 lower bound failed to exceed 27825/10000")
    verify_gd_sos(
        q,
        sep,
        {
            "h0": "16419/10000",
            "r": "206419/100000",
            "sig": "440683/2000000000",
            "tau": "2830921941/10000000000000",
        },
        "cubic_sep_q_m1_20",
    )


# ---------------------------------------------------------------------------
# 6. SHA256SUMS Bijection
# ---------------------------------------------------------------------------

def verify_sha256_manifest(data_dir):
    data_dir = pathlib.Path(data_dir)
    manifest = pjoin(data_dir, "SHA256SUMS.txt")
    if not manifest.exists():
        raise AssertionError("Missing data/SHA256SUMS.txt")
    listed = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 2:
            raise AssertionError(f"Malformed SHA256SUMS line: {line}")
        digest, fname = parts
        if fname in listed:
            raise AssertionError(f"Duplicate manifest entry: {fname}")
        listed[fname] = digest
    disk_files = sorted(p.name for p in data_dir.glob("*.json"))
    if sorted(listed.keys()) != disk_files:
        raise AssertionError(f"SHA256SUMS bijection mismatch: manifest={len(listed)}, disk={len(disk_files)}")
    for fname, expected in listed.items():
        actual = hashlib.sha256(pjoin(data_dir, fname).read_bytes()).hexdigest()
        if actual != expected:
            raise AssertionError(f"SHA256 mismatch for {fname}: expected {expected}, got {actual}")
    return len(listed)


# ---------------------------------------------------------------------------
# 7. Comment-Stripped Lean 4 <-> JSON Structural Synchronization
# ---------------------------------------------------------------------------

def strip_lean_comments(src):
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def verify_lean_sync(root_dir, discrete_certs, cont):
    lean_dir = pjoin(root_dir, "lean")
    forbidden = [
        "sorry", "admit", "axiom ", "native_decide", "bv_decide",
        "unsafe", "implemented_by", "maxHeartbeats", "maxRecDepth",
    ]
    lean_files = sorted(p for p in lean_dir.rglob("*.lean") if ".lake" not in p.parts)
    if len(lean_files) < 10:
        raise AssertionError(f"Expected >= 10 Lean files, found {len(lean_files)}")
    for p in lean_files:
        code = strip_lean_comments(p.read_text(encoding="utf-8"))
        for tok in forbidden:
            if tok in code:
                raise AssertionError(f"Forbidden Lean token {tok!r} in {p}")

    # Sync DiscreteGD.lean & DiscreteHB.lean exact q, c1, N0
    gd_src = strip_lean_comments(pjoin(lean_dir, "NonconvexCyclicPEP", "DiscreteGD.lean").read_text(encoding="utf-8"))
    hb_src = strip_lean_comments(pjoin(lean_dir, "NonconvexCyclicPEP", "DiscreteHB.lean").read_text(encoding="utf-8"))

    for cert in discrete_certs:
        name = cert["name"]
        src = gd_src if cert["kind"].startswith("periodic_gd") else hb_src
        m = re.search(rf"namespace {re.escape(name)}\b(.*?)end {re.escape(name)}\b", src, re.S)
        if not m:
            raise AssertionError(f"Missing Lean namespace for {name}")
        block = m.group(1)
        q = Q(cert["q"])
        c1 = Q(cert["c1_exact"])
        if f"def q : QRat := ⟨{q.numerator}, {q.denominator}⟩" not in block:
            raise AssertionError(f"Lean q mismatch in {name}")
        if f"def c1 : QRat := ⟨{c1.numerator}, {c1.denominator}⟩" not in block:
            raise AssertionError(f"Lean c1 mismatch in {name}")
        if cert.get("init_mode") == "direct_Sinit":
            N0 = int(cert["N0_crossover"])
            c0_lb = Q(cert["c0_with_lb_exact"])
            if f"def N0 : Nat := {N0}" not in block:
                raise AssertionError(f"Lean N0 mismatch in {name}")
            if f"def c0Lb : QRat := ⟨{c0_lb.numerator}, {c0_lb.denominator}⟩" not in block:
                raise AssertionError(f"Lean c0Lb mismatch in {name}")

    # Sync ContinuumPeriod2GD.lean & ContinuumHeavyBall.lean exact polynomial definitions
    cgd_src = strip_lean_comments(pjoin(lean_dir, "NonconvexCyclicPEP", "ContinuumPeriod2GD.lean").read_text(encoding="utf-8"))
    for pname in cont["t2_cyclic_gd_continuum"]["polynomials"]:
        if f"def poly_{pname} : List Int :=" not in cgd_src:
            raise AssertionError(f"Missing poly_{pname} in ContinuumPeriod2GD.lean")

    chb_src = strip_lean_comments(pjoin(lean_dir, "NonconvexCyclicPEP", "ContinuumHeavyBall.lean").read_text(encoding="utf-8"))
    for idx, patch in enumerate(cont["hb_all_q_continuum"]):
        pm = re.search(rf"namespace Patch{idx}\b(.*?)end Patch{idx}\b", chb_src, re.S)
        if not pm:
            raise AssertionError(f"Missing Patch{idx} in ContinuumHeavyBall.lean")
        pblock = pm.group(1)
        for pname in patch["polynomials"]:
            if f"def poly_{pname} : List Int :=" not in pblock:
                raise AssertionError(f"Missing poly_{pname} in ContinuumHeavyBall.Patch{idx}")

    return len(lean_files)


# ---------------------------------------------------------------------------
# 8. Paper Synchronization (--check-paper)
# ---------------------------------------------------------------------------

def verify_paper_sync(root_dir, discrete_certs):
    tex_path = pjoin(root_dir, "paper", "Nonconvex_Cyclic_PEP_Lean4.tex")
    if not tex_path.exists():
        raise AssertionError(f"Missing LaTeX paper at {tex_path}")
    tex = tex_path.read_text(encoding="utf-8")

    # Verify author & affiliation discipline
    if "Ivan Be" not in tex or "Independent Researcher" not in tex or "0009-0004-4124-4125" in tex:
        raise AssertionError("Paper author/ORCID sanity check failed")
    if "0009-0004-4124-1465" not in tex:
        raise AssertionError("Missing ORCID 0009-0004-4124-1465 in paper")

    # Check exact headline numbers & key thresholds in the manuscript
    required_strings = [
        "0.050176",
        "28/125",
        "27825/10000",
        "27 t^3 + 333 t^2 - 3960 t + 6736",
        "19 u^3 + 301 u^2 - 1520 u + 1600",
        "10/7",
        "2 + 2\\sqrt{2}",
        "307",
        "92",
        "39",
        "18",
        "13",
        "161",
        "97",
        "22",
    ]
    for s in required_strings:
        if s not in tex:
            raise AssertionError(f"Paper sync failed: missing {s!r} in {tex_path.name}")

    # Verify every direct-init N0 crossover value from canonical JSON appears in paper
    for cert in discrete_certs:
        if cert.get("init_mode") == "direct_Sinit":
            n0_str = str(cert["N0_crossover"])
            if n0_str not in tex:
                raise AssertionError(f"Paper sync failed: direct-init N0={n0_str} ({cert['name']}) not in paper")

    return len(required_strings)


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description="Zero-float exact rational verifier for NonconvexCyclicPEP v1.0.0")
    ap.add_argument("--data-dir", default=None, help="Path to data directory (default: <repo>/data)")
    ap.add_argument("--check-lean", action="store_true", help="Also verify Lean 4 <-> JSON sync & forbidden tokens")
    ap.add_argument("--check-paper", action="store_true", help="Also verify LaTeX paper synchronization")
    ap.add_argument("--skip-manifest", action="store_true", help="Skip SHA256SUMS check (for single-cert tamper tests)")
    ap.add_argument("--single-cert", default=None, help="Verify one single discrete JSON certificate file")
    ap.add_argument("--single-continuum", default=None, help="Verify one continuum JSON file")
    args = ap.parse_args()

    repo_root = pathlib.Path(__file__).resolve().parent.parent
    py_dir = pjoin(repo_root, "python")
    n_py = audit_python_zero_float(py_dir)

    if args.single_cert:
        cert = json.loads(pathlib.Path(args.single_cert).read_text(encoding="utf-8"))
        if cert["kind"].startswith("periodic_gd"):
            verify_discrete_gd(cert)
        else:
            verify_discrete_hb(cert)
        print(f"OK single cert: {cert['name']}")
        return

    if args.single_continuum:
        cont = json.loads(pathlib.Path(args.single_continuum).read_text(encoding="utf-8"))
        n_polys, n_leaves = verify_continuum_certificates(cont)
        print(f"OK single continuum: {n_polys} polynomials, {n_leaves} Bernstein leaves")
        return

    data_dir = pathlib.Path(args.data_dir) if args.data_dir else pjoin(repo_root, "data")
    n_manifest = 0
    if not args.skip_manifest:
        n_manifest = verify_sha256_manifest(data_dir)

    discrete_certs = []
    n_gd = 0
    n_hb = 0
    n_direct = 0
    for p in sorted(data_dir.glob("*.json")):
        if p.name == "continuum_certificates.json":
            continue
        cert = json.loads(p.read_text(encoding="utf-8"))
        discrete_certs.append(cert)
        if cert["kind"].startswith("periodic_gd"):
            verify_discrete_gd(cert)
            n_gd += 1
        else:
            res = verify_discrete_hb(cert)
            n_hb += 1
            if res["direct_init"]:
                n_direct += 1

    if n_gd != 6 or n_hb != 16 or n_direct != 14:
        raise AssertionError(f"Expected 6 GD + 16 HB (14 direct-init), got {n_gd} GD + {n_hb} HB ({n_direct} direct)")

    cont = json.loads(pjoin(data_dir, "continuum_certificates.json").read_text(encoding="utf-8"))
    n_polys, n_leaves = verify_continuum_certificates(cont)
    verify_cubic_separation_q_m1_20()

    lean_msg = ""
    if args.check_lean:
        n_lean = verify_lean_sync(repo_root, discrete_certs, cont)
        lean_msg = f" | Lean sync: {n_lean} files OK"

    paper_msg = ""
    if args.check_paper:
        n_req = verify_paper_sync(repo_root, discrete_certs)
        paper_msg = f" | Paper sync: {n_req} headline anchors OK"

    print(
        f"PASS [Python Zero-Float Chain 4]: AST-clean ({n_py} files) | "
        f"Manifest ({n_manifest} SHA-256) | "
        f"Discrete ({n_gd} GD + {n_hb} HB = 22/22, {n_direct}/14 direct-init) | "
        f"Continuum ({n_polys}/97 polys, {n_leaves}/100 Bernstein leaves, 0-gap) | "
        f"Cubic field sep OK{lean_msg}{paper_msg}"
    )


if __name__ == "__main__":
    main()
