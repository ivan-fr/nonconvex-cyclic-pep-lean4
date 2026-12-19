#!/usr/bin/env python3
"""
Independent Zero-Float Exact-Rational Verifier (Chain 4) for NonconvexCyclicPEP v1.2.0.

Zero-float discipline (enforced by self-AST audit on all python/*.py files):
  - ZERO float literals
  - ZERO bare '/' (ast.Div) operators
  - ZERO float() calls

Verifies:
  1. data/SHA256SUMS.txt exact 24-file bijection and SHA-256 integrity.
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
  4. Exact genus-0 period-2 curve, cubic number-field separation at q = -1/20, AND complete
     algebraic phase-transition crossing certificate q_crit^(2) in (-50701/1000000, -507/10000):
       - exact 3x3 Bezout resultant reconstruction & factorization into degree-41 P_cross(h1),
       - exact formal derivative dP_cross & 1-leaf rational Bernstein positivity on [10/7, 143/100],
       - exact shifted polynomial Q_shift strict monotonicity (uniqueness) & opposite endpoint signs.
  5. Optional --check-lean: nested-comment-stripped Lean 4 <-> JSON structural sync, zero unbounded
     hgmin audit, & forbidden-token audit.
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

        # Verify aligned horizon N0_aligned (N ≡ 1 mod T) and unconditional all-integer N0_all_crossover!
        N0_aligned = int(cert["N0_aligned"])
        if N0_aligned < N0 or N0_aligned % T != 1 or N0_aligned < T + 1:
            raise AssertionError(f"{name}: invalid N0_aligned={N0_aligned} (T={T}, N0={N0})")
        c1_eff_al = c1 + fdiv(c0_lb - ONE, Fraction(N0_aligned))
        verify_gd_sos(q, c1_eff_al, cert["crossover_aligned_gd_sos"], f"{name}.crossover_aligned_gd_sos")

        c0_all_no = Q(cert["c0_all_no_lb_exact"])
        c0_all_lb = Q(cert["c0_all_with_lb_exact"])
        if c0_all_no != c0_no - Fraction(T - 1) * c1:
            raise AssertionError(f"{name}: c0_all_no_lb_exact mismatch")
        if c0_all_lb != c0_lb - Fraction(T - 1) * c1:
            raise AssertionError(f"{name}: c0_all_with_lb_exact mismatch")
        N0_all = int(cert["N0_all_crossover"])
        if N0_all < T + 1:
            raise AssertionError(f"{name}: invalid N0_all_crossover={N0_all}")
        c1_eff_all = c1 + fdiv(c0_all_lb - ONE, Fraction(N0_all))
        verify_gd_sos(q, c1_eff_all, cert["crossover_all_gd_sos"], f"{name}.crossover_all_gd_sos")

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


def poly_deriv(p):
    if len(p) <= 1:
        return [ZERO]
    return poly_trim([Fraction(k) * p[k] for k in range(1, len(p))])


def poly_comp(p, q_poly):
    acc = [ZERO]
    for c in reversed(p):
        acc = poly_add(poly_mul(acc, q_poly), [c])
    return acc


def poly_bezout3(a, b):
    a3, a2, a1, a0 = a
    b3, b2, b1, b0 = b
    m00 = poly_sub(poly_mul(a3, b2), poly_mul(a2, b3))
    m01 = poly_sub(poly_mul(a3, b1), poly_mul(a1, b3))
    m02 = poly_sub(poly_mul(a3, b0), poly_mul(a0, b3))
    m11 = poly_add(poly_sub(poly_mul(a3, b0), poly_mul(a0, b3)), poly_sub(poly_mul(a2, b1), poly_mul(a1, b2)))
    m12 = poly_sub(poly_mul(a2, b0), poly_mul(a0, b2))
    m22 = poly_sub(poly_mul(a1, b0), poly_mul(a0, b1))
    return poly_det3(m00, m01, m02, m11, m12, m22)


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


def poly_det2(a00, a01, a11):
    return poly_sub(poly_mul(a00, a11), poly_mul(a01, a01))


def poly_det3(p00, p01, p02, p11, p12, p22):
    t0 = poly_mul(p00, poly_sub(poly_mul(p11, p22), poly_mul(p12, p12)))
    t1 = poly_mul(p01, poly_sub(poly_mul(p01, p22), poly_mul(p12, p02)))
    t2 = poly_mul(p02, poly_sub(poly_mul(p01, p12), poly_mul(p11, p02)))
    return poly_add(poly_sub(t0, t1), t2)


def poly_det4(s00, s01, s02, s03, s11, s12, s13, s22, s23, s33):
    c0 = poly_add(
        poly_sub(
            poly_mul(s11, poly_sub(poly_mul(s22, s33), poly_mul(s23, s23))),
            poly_mul(s12, poly_sub(poly_mul(s12, s33), poly_mul(s23, s13))),
        ),
        poly_mul(s13, poly_sub(poly_mul(s12, s23), poly_mul(s22, s13))),
    )
    c1 = poly_add(
        poly_sub(
            poly_mul(s01, poly_sub(poly_mul(s22, s33), poly_mul(s23, s23))),
            poly_mul(s12, poly_sub(poly_mul(s02, s33), poly_mul(s23, s03))),
        ),
        poly_mul(s13, poly_sub(poly_mul(s02, s23), poly_mul(s22, s03))),
    )
    c2 = poly_add(
        poly_sub(
            poly_mul(s01, poly_sub(poly_mul(s12, s33), poly_mul(s23, s13))),
            poly_mul(s11, poly_sub(poly_mul(s02, s33), poly_mul(s23, s03))),
        ),
        poly_mul(s13, poly_sub(poly_mul(s02, s13), poly_mul(s12, s03))),
    )
    c3 = poly_add(
        poly_sub(
            poly_mul(s01, poly_sub(poly_mul(s12, s23), poly_mul(s22, s13))),
            poly_mul(s11, poly_sub(poly_mul(s02, s23), poly_mul(s22, s03))),
        ),
        poly_mul(s12, poly_sub(poly_mul(s02, s13), poly_mul(s12, s03))),
    )
    return poly_sub(poly_add(poly_sub(poly_mul(s00, c0), poly_mul(s01, c1)), poly_mul(s02, c2)), poly_mul(s03, c3))


def verify_continuum_certificates(cont):
    # --- Part A: Period-2 Cyclic GD on s in (0, 28/125] (q = -s^2 in [-0.050176, 0)) ---
    t2 = cont["t2_cyclic_gd_continuum"]
    B = Q(t2["domain_B"])
    if B != Fraction(28, 125):
        raise AssertionError(f"Unexpected Period-2 GD domain_B: {B}")
    t2_polys = t2["polynomials"]
    if len(t2_polys) != 13:
        raise AssertionError(f"Expected 13 Period-2 GD continuum polys, got {len(t2_polys)}")

    # End-to-end exact Q[s] symbolic reconstruction of ALL 13 Period-2 GD polynomials from (h0_s, h1_s, t0_s)
    h1_s = poly_trim([Q(c) for c in t2["h1_s"]])
    h0_s = poly_trim([Q(c) for c in t2["h0_s"]])
    t0_s = poly_trim([Q(c) for c in t2["t0_s"]])
    s2 = [ZERO, ZERO, ONE]
    s4 = [ZERO, ZERO, ZERO, ZERO, ONE]
    q_s = [ZERO, ZERO, -ONE]  # -s^2
    one_p = [ONE]
    two_p = [TWO]
    one_plus_q = poly_add(one_p, q_s)
    one_minus_q = poly_sub(one_p, q_s)
    h0D = Fraction(10)
    h1D = Fraction(16900)
    h0h1 = poly_mul(h0_s, h1_s)
    h0sq = poly_mul(h0_s, h0_s)
    h1sq = poly_mul(h1_s, h1_s)

    den_h1_calc = poly_scale(h1D, poly_sub(two_p, poly_mul(one_plus_q, h1_s)))
    D_calc = poly_scale(
        h0D * h1D,
        poly_add(
            poly_add(
                poly_sub(poly_mul(poly_mul(q_s, poly_sub(q_s, one_p)), h0h1), poly_mul(one_plus_q, h0_s)),
                poly_mul(one_minus_q, h1_s),
            ),
            two_p,
        ),
    )
    facC = poly_scale(
        h0D * h1D,
        poly_add(poly_add(poly_add(poly_mul(s4, h0h1), poly_mul(s2, h0_s)), poly_mul(s2, h1_s)), two_p),
    )
    facB = poly_scale(
        h0D * h0D * h1D,
        poly_add(
            poly_add(
                poly_sub(
                    poly_sub(poly_mul(one_plus_q, poly_mul(h0sq, h1_s)), poly_scale(TWO, h0sq)),
                    poly_scale(TWO, poly_mul(one_plus_q, h0h1)),
                ),
                poly_scale(Fraction(4), h0_s),
            ),
            poly_scale(TWO, h1_s),
        ),
    )
    M_c1_calc = poly_scale(TWO * h0D * h0D, poly_mul(den_h1_calc, D_calc))
    N_c1_calc = poly_mul(facC, facB)
    curve_calc = poly_scale(
        h1D * h1D,
        poly_add(poly_sub(poly_mul(poly_sub(q_s, one_p), h1sq), poly_scale(TWO, poly_mul(q_s, h1_s))), two_p),
    )
    omqh0 = poly_scale(h0D, poly_add(one_p, poly_mul(s2, h0_s)))
    lam21_fac = poly_scale(h0D * h1D, poly_sub(poly_add(h1_s, poly_mul(q_s, h0_s)), poly_mul(q_s, h0h1)))
    S11_calc = poly_mul(poly_mul(one_minus_q, poly_scale(h1D, h1_s)), poly_mul(curve_calc, facC))
    lam01_calc = poly_mul(poly_mul(poly_scale(h1D, h1_s), one_minus_q), omqh0)
    lam02_calc = poly_scale(h1D, omqh0)
    lam20_calc = poly_sub(poly_add(lam01_calc, lam02_calc), D_calc)
    lam21_calc = poly_mul(poly_mul(poly_scale(h1D, h1_s), one_minus_q), lam21_fac)
    lam12_calc = poly_add(poly_mul(den_h1_calc, lam01_calc), lam21_calc)
    branch1_calc = poly_sub(N_c1_calc, poly_scale(TWO, M_c1_calc))
    om2 = poly_mul(one_plus_q, one_plus_q)
    om3 = poly_mul(om2, one_plus_q)
    t0sq = poly_mul(t0_s, t0_s)
    gd_a0_calc = poly_add(
        poly_scale(Fraction(8), poly_mul(om2, M_c1_calc)),
        poly_scale(Fraction(16), poly_mul(s2, poly_mul(M_c1_calc, t0_s))),
    )
    gd_v_calc = poly_sub(poly_scale(TWO, poly_mul(om3, N_c1_calc)), poly_mul(gd_a0_calc, t0sq))
    gd_u_calc = poly_add(
        poly_sub(
            poly_sub(
                poly_sub(gd_v_calc, poly_scale(Fraction(8), poly_mul(om2, M_c1_calc))),
                poly_scale(TWO, poly_mul(om3, N_c1_calc)),
            ),
            poly_scale(Fraction(8), poly_mul(s2, poly_mul(M_c1_calc, t0sq))),
        ),
        poly_scale(TWO, poly_mul(gd_a0_calc, t0_s)),
    )
    t2_expected = {
        "den_h1_pos": den_h1_calc,
        "D_pos": D_calc,
        "M_c1_pos": M_c1_calc,
        "S11_num": S11_calc,
        "lam01_num": lam01_calc,
        "lam02_num": lam02_calc,
        "lam20_num": lam20_calc,
        "lam21_num": lam21_calc,
        "lam12_num": lam12_calc,
        "branch1_margin": branch1_calc,
        "gd_a0": gd_a0_calc,
        "gd_u_vanishing_ord2": gd_u_calc,
        "gd_v": gd_v_calc,
    }
    for pname, exp_poly in t2_expected.items():
        if poly_trim([Q(c) for c in t2_polys[pname]["coeffs"]]) != exp_poly:
            raise AssertionError(f"t2 end-to-end symbolic reconstruction mismatch: {pname}")

    total_polys = 0
    total_leaves = 0
    for pname, pentry in t2_polys.items():
        lc = verify_continuum_poly(
            f"t2.{pname}", pentry, ZERO, B, allow_vanishing_zero=(pname == "gd_u_vanishing_ord2")
        )
        total_polys += 1
        total_leaves += lc

    # --- Part B: Zero-Gap Heavy-Ball on s in (0, 1] (4 abutting patches, ALL 84 polys reconstructed!) ---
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

        # End-to-end exact Q[u] symbolic reconstruction from (alpha_u, beta_u, q=-(s_lo+u)^2, P_upper_u, lam, v, gd_pivot_u)
        s_u = poly_trim([s_lo, ONE])
        s2_u = poly_mul(s_u, s_u)
        q_u = poly_scale(-ONE, s2_u)
        omq_u = poly_sub(one_p, q_u)
        opq_u = poly_add(one_p, q_u)
        a_u = poly_trim([Q(c) for c in patch["alpha_u"]])
        b_u = poly_trim([Q(c) for c in patch["beta_u"]])
        piv_u = poly_trim([Q(c) for c in patch["gd_pivot_u"]])
        P_u = [poly_trim([Q(c) for c in row]) for row in patch["P_upper_u"]]
        if len(P_u) != 6:
            raise AssertionError(f"HB patch {idx}: P_upper_u must have 6 entries")
        P0, P1, P2, P3, P4, P5 = P_u

        l0 = poly_trim([Q(c) for c in ppolys["lam0"]["coeffs"]])
        l1 = poly_trim([Q(c) for c in ppolys["lam1"]["coeffs"]])
        l2 = poly_trim([Q(c) for c in ppolys["lam2"]["coeffs"]])
        l3 = poly_trim([Q(c) for c in ppolys["lam3"]["coeffs"]])
        l5 = poly_trim([Q(c) for c in ppolys["lam5"]["coeffs"]])
        v0 = poly_trim([Q(c) for c in ppolys["v0"]["coeffs"]])
        v1 = poly_trim([Q(c) for c in ppolys["v1"]["coeffs"]])
        v2 = poly_trim([Q(c) for c in ppolys["v2"]["coeffs"]])
        cf_p = poly_trim([Q(c) for c in ppolys["cf"]["coeffs"]])
        omcf_p = poly_trim([Q(c) for c in ppolys["one_minus_cf"]["coeffs"]])

        # 1. f-flow balance in Q[u]
        if poly_add(cf_p, omcf_p) != one_p:
            raise AssertionError(f"HB patch {idx}: cf + one_minus_cf != 1")
        if poly_sub(poly_sub(l0, l1), l5) != cf_p:
            raise AssertionError(f"HB patch {idx}: node-0 f-balance mismatch")
        if poly_sub(poly_sub(poly_add(l1, l2), l0), l3) != poly_sub(omcf_p, cf_p):
            raise AssertionError(f"HB patch {idx}: node-1 f-balance mismatch")
        if poly_sub(poly_add(l3, l5), l2) != poly_scale(-ONE, omcf_p):
            raise AssertionError(f"HB patch {idx}: node-2 f-balance mismatch")

        # 2. P leading minors P_d1, P_d2, P_d3
        if P0 != poly_trim([Q(c) for c in ppolys["P_d1"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: P_d1 reconstruction mismatch")
        if poly_det2(P0, P1, P3) != poly_trim([Q(c) for c in ppolys["P_d2"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: P_d2 reconstruction mismatch")
        if poly_det3(P0, P1, P2, P3, P4, P5) != poly_trim([Q(c) for c in ppolys["P_d3"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: P_d3 reconstruction mismatch")

        # 3. Exact 4x4 scaled Lyapunov matrix S_sc(u) and leading minors S_d1..S_d4 from (alpha_u, beta_u, q_u, P, lam, v)
        aSq = poly_mul(a_u, a_u)
        bSq = poly_mul(b_u, b_u)
        bp1 = poly_add(b_u, one_p)
        bp1Sq = poly_mul(bp1, bp1)
        two_omq = poly_scale(TWO, omq_u)
        s00 = poly_scale(
            HALF,
            poly_add(
                poly_mul(two_omq, poly_mul(poly_sub(one_p, bSq), P0)),
                poly_mul(
                    q_u,
                    poly_add(
                        poly_add(poly_add(l0, l1), poly_mul(bSq, poly_add(l2, l3))),
                        poly_mul(bp1Sq, l5),
                    ),
                ),
            ),
        )
        s01 = poly_scale(
            HALF,
            poly_add(
                poly_add(poly_add(poly_mul(two_omq, P1), poly_mul(q_u, l0)), l1),
                poly_mul(bp1, l5),
            ),
        )
        s02 = poly_scale(
            HALF,
            poly_sub(
                poly_add(
                    poly_add(
                        poly_sub(
                            poly_sub(
                                poly_mul(
                                    two_omq,
                                    poly_add(
                                        poly_sub(poly_mul(poly_mul(a_u, b_u), P0), poly_mul(b_u, P1)),
                                        P2,
                                    ),
                                ),
                                l0,
                            ),
                            poly_mul(q_u, l1),
                        ),
                        poly_mul(poly_mul(q_u, b_u), poly_mul(poly_sub(one_p, a_u), l2)),
                    ),
                    poly_mul(b_u, poly_mul(poly_sub(one_p, poly_mul(q_u, a_u)), l3)),
                ),
                poly_mul(poly_mul(q_u, a_u), poly_mul(bp1, l5)),
            ),
        )
        s03 = poly_scale(
            HALF,
            poly_sub(
                poly_sub(
                    poly_sub(poly_scale(-ONE, poly_mul(two_omq, poly_mul(b_u, P2))), poly_mul(b_u, l2)),
                    poly_mul(poly_mul(q_u, b_u), l3),
                ),
                poly_mul(q_u, poly_mul(bp1, l5)),
            ),
        )
        s11 = poly_scale(HALF, poly_add(poly_mul(two_omq, poly_sub(P3, v0)), poly_add(poly_add(l0, l1), l5)))
        s12 = poly_scale(HALF, poly_sub(poly_sub(poly_mul(two_omq, P4), poly_mul(a_u, l5)), poly_add(l0, l1)))
        s13 = poly_scale(-HALF, l5)
        s22 = poly_scale(
            HALF,
            poly_add(
                poly_add(
                    poly_add(
                        poly_add(
                            poly_mul(
                                two_omq,
                                poly_sub(
                                    poly_add(
                                        poly_sub(
                                            poly_add(poly_scale(-ONE, poly_mul(aSq, P0)), poly_scale(TWO, poly_mul(a_u, P1))),
                                            P3,
                                        ),
                                        P5,
                                    ),
                                    v1,
                                ),
                            ),
                            poly_add(l0, l1),
                        ),
                        poly_mul(poly_add(poly_sub(poly_mul(q_u, aSq), poly_scale(TWO, poly_mul(q_u, a_u))), one_p), l2),
                    ),
                    poly_mul(poly_add(poly_sub(poly_mul(q_u, aSq), poly_scale(TWO, a_u)), one_p), l3),
                ),
                poly_mul(poly_mul(q_u, aSq), l5),
            ),
        )
        s23 = poly_scale(
            HALF,
            poly_add(
                poly_add(
                    poly_add(
                        poly_mul(two_omq, poly_sub(poly_mul(a_u, P2), P4)),
                        poly_mul(poly_sub(a_u, one_p), l2),
                    ),
                    poly_mul(poly_sub(poly_mul(q_u, a_u), one_p), l3),
                ),
                poly_mul(poly_mul(q_u, a_u), l5),
            ),
        )
        s33 = poly_scale(
            HALF,
            poly_add(poly_mul(two_omq, poly_sub(poly_scale(-ONE, P5), v2)), poly_add(poly_add(l2, l3), l5)),
        )
        if s00 != poly_trim([Q(c) for c in ppolys["S_d1"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: S_d1 reconstruction mismatch from (alpha_u, beta_u, P, lam, v)")
        if poly_det2(s00, s01, s11) != poly_trim([Q(c) for c in ppolys["S_d2"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: S_d2 reconstruction mismatch from (alpha_u, beta_u, P, lam, v)")
        if poly_det3(s00, s01, s02, s11, s12, s22) != poly_trim([Q(c) for c in ppolys["S_d3"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: S_d3 reconstruction mismatch from (alpha_u, beta_u, P, lam, v)")
        if poly_det4(s00, s01, s02, s03, s11, s12, s13, s22, s23, s33) != poly_trim([Q(c) for c in ppolys["S_d4"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: S_d4 reconstruction mismatch from (alpha_u, beta_u, P, lam, v)")

        # 4. Exact branch1_margin and GD dominance polynomials from c1(u) = 2*(v0+v1+v2) and gd_pivot_u
        c1_u = poly_scale(TWO, poly_add(poly_add(v0, v1), v2))
        b1_calc = poly_sub(poly_mul(omq_u, c1_u), poly_sub(two_p, q_u))
        if b1_calc != poly_trim([Q(c) for c in ppolys["branch1_margin"]["coeffs"]]):
            raise AssertionError(f"HB patch {idx}: branch1_margin reconstruction mismatch")
        if patch["gd_mode"] == "t_in_0_1_vanishing_ord2":
            om2_u = poly_mul(opq_u, opq_u)
            om3_u = poly_mul(om2_u, opq_u)
            piv2 = poly_mul(piv_u, piv_u)
            a0_h = poly_add(poly_scale(Fraction(8), om2_u), poly_scale(Fraction(16), poly_mul(s2_u, piv_u)))
            v_h = poly_sub(poly_scale(TWO, poly_mul(om3_u, c1_u)), poly_mul(a0_h, piv2))
            u_h = poly_add(
                poly_sub(
                    poly_sub(poly_sub(v_h, poly_scale(Fraction(8), om2_u)), poly_scale(TWO, poly_mul(om3_u, c1_u))),
                    poly_scale(Fraction(8), poly_mul(s2_u, piv2)),
                ),
                poly_scale(TWO, poly_mul(a0_h, piv_u)),
            )
            if a0_h != poly_trim([Q(c) for c in ppolys["gd_a0"]["coeffs"]]):
                raise AssertionError(f"HB patch {idx}: gd_a0 reconstruction mismatch")
            if u_h != poly_trim([Q(c) for c in ppolys["gd_u_vanishing_ord2"]["coeffs"]]):
                raise AssertionError(f"HB patch {idx}: gd_u_vanishing_ord2 reconstruction mismatch")
            if v_h != poly_trim([Q(c) for c in ppolys["gd_v"]["coeffs"]]):
                raise AssertionError(f"HB patch {idx}: gd_v reconstruction mismatch")
        else:
            piv2 = poly_mul(piv_u, piv_u)
            r_h = poly_sub(poly_scale(TWO, opq_u), poly_scale(TWO, poly_mul(q_u, piv_u)))
            sig_h = poly_add(
                poly_add(
                    poly_scale(-ONE, poly_add([Fraction(4)], poly_mul(c1_u, opq_u))),
                    poly_mul(q_u, piv2),
                ),
                poly_scale(TWO, poly_mul(r_h, piv_u)),
            )
            tau_h = poly_sub(poly_scale(TWO, c1_u), poly_mul(r_h, piv2))
            if r_h != poly_trim([Q(c) for c in ppolys["gd_r"]["coeffs"]]):
                raise AssertionError(f"HB patch {idx}: gd_r reconstruction mismatch")
            if sig_h != poly_trim([Q(c) for c in ppolys["gd_sig"]["coeffs"]]):
                raise AssertionError(f"HB patch {idx}: gd_sig reconstruction mismatch")
            if tau_h != poly_trim([Q(c) for c in ppolys["gd_tau"]["coeffs"]]):
                raise AssertionError(f"HB patch {idx}: gd_tau reconstruction mismatch")

        for pname, pentry in ppolys.items():
            allow_van = (idx == 0 and pname == "gd_u_vanishing_ord2")
            lc = verify_continuum_poly(f"hb_patch{idx}.{pname}", pentry, ZERO, u_B, allow_vanishing_zero=allow_van)
            total_polys += 1
            total_leaves += lc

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
# 5b. Exact Algebraic Phase-Transition Crossing Certificate Verification
# ---------------------------------------------------------------------------

CANONICAL_F_P2 = {
    "c3": [864, -3456, 5040, -2560, -1072, 1888, -832, 128],
    "c2": [1296, -5328, 9264, -8688, 4204, -76, -1308, 852, -243, 27],
    "c1": [1152, -4224, 7008, -6976, 4528, -1888, 456, -48],
    "c0": [256, -1280, 2688, -3072, 2064, -816, 176, -16],
}

CANONICAL_F_GD_H1 = {
    "c3": [16, 48, -8, -104, 0, 88, -16, -24, 8],
    "c2": [-16, -160, 256, -64, -28, 16, -56, 52, -13],
    "c1": [0, 128, -64, -192, 224, -160, 144, -80, 16],
    "c0": [0, 0, -256, 768, -832, 384, -64],
}


def genus0_q(h1):
    return fdiv(h1 * h1 - TWO, h1 * (h1 - TWO))


def verify_phase_transition_certificate(phase):
    """Independently verify exact Bezout resultant, degree-41 P_cross, 1-leaf Bernstein dP_cross > 0,
    strict monotonicity via Q_shift, and opposite endpoint signs inside (-50701/1000000, -507/10000)."""
    q_L = Q(phase["q_L"])
    q_R = Q(phase["q_R"])
    if q_L != Fraction(-50701, 1000000) or q_R != Fraction(-507, 10000):
        raise AssertionError(f"Phase transition q bracket mismatch: [{q_L}, {q_R}]")

    h_lo = Q(phase["h1_inner_lo"])
    h_hi = Q(phase["h1_inner_hi"])
    A = int(phase["h1_mono_A"])
    B = int(phase["h1_mono_B"])
    L = int(phase["h1_mono_L"])
    if (A, B, L) != (1000, 1001, 700):
        raise AssertionError(f"Phase transition outer monotonicity bracket mismatch: ({A}, {B}, {L})")
    lo_mono = Fraction(A, L)
    hi_mono = Fraction(B, L)
    if not (lo_mono < h_lo < h_hi < hi_mono):
        raise AssertionError("Inner h1 bracket not strictly inside outer monotonicity interval [10/7, 143/100]")

    # Verify genus-0 mapping monotonicity & containment
    q_mono_lo = genus0_q(lo_mono)
    q_mono_hi = genus0_q(hi_mono)
    q_inner_lo = genus0_q(h_lo)
    q_inner_hi = genus0_q(h_hi)
    if not (q_mono_hi < q_L < q_inner_hi < q_inner_lo < q_R < q_mono_lo):
        raise AssertionError("Genus-0 phase-transition q enclosure ordering violated")

    ep = phase["endpoint_evals"]
    if Q(ep["q_at_h1_inner_lo"]) != q_inner_lo or Q(ep["q_at_h1_inner_hi"]) != q_inner_hi:
        raise AssertionError("Endpoint genus-0 q evaluation mismatch")

    # Verify minimal cubics F_p2 and F_gd_h1 match canonical definitions
    fp2 = []
    fgd = []
    for k in ("c3", "c2", "c1", "c0"):
        p2_k = poly_trim([Q(c) for c in phase["F_p2_coeffs_in_c"][k]])
        gd_k = poly_trim([Q(c) for c in phase["F_gd_h1_coeffs_in_c"][k]])
        if p2_k != poly_trim([Fraction(c) for c in CANONICAL_F_P2[k]]):
            raise AssertionError(f"F_p2.{k} mismatch against canonical minimal cubic")
        if gd_k != poly_trim([Fraction(c) for c in CANONICAL_F_GD_H1[k]]):
            raise AssertionError(f"F_gd_h1.{k} mismatch against canonical minimal cubic")
        fp2.append(p2_k)
        fgd.append(gd_k)

    P_cross = poly_trim([Q(c) for c in phase["P_cross_coeffs"]])
    dP_cross = poly_trim([Q(c) for c in phase["dP_cross_coeffs"]])
    if len(P_cross) - 1 != 41 or len(dP_cross) - 1 != 40:
        raise AssertionError("Phase transition P_cross / dP_cross degree mismatch")

    # 1. Reconstruct 3x3 Bezout resultant and verify exact factorization
    bez = poly_bezout3(fp2, fgd)
    h_m1 = [-ONE, ONE]
    h_m2 = [-TWO, ONE]
    h2_m2 = [-TWO, ZERO, ONE]
    fac = [Fraction(-2048)]
    for _ in range(2):
        fac = poly_mul(fac, h_m1)
    for _ in range(4):
        fac = poly_mul(fac, h_m2)
    fac = poly_mul(fac, h2_m2)
    if bez != poly_mul(fac, P_cross):
        raise AssertionError("Bezout 3x3 resultant factorization mismatch against P_cross")

    # 2. Verify exact formal derivative
    if dP_cross != poly_deriv(P_cross):
        raise AssertionError("dP_cross != deriv(P_cross)")

    # 3. Verify opposite endpoint signs of P_cross at h1_inner_lo and h1_inner_hi
    val_lo = poly_eval(P_cross, h_lo)
    val_hi = poly_eval(P_cross, h_hi)
    if not (val_lo < ZERO and val_hi > ZERO):
        raise AssertionError("P_cross endpoint sign change failed")
    if int(ep["P_cross_at_h1_inner_lo_sign"]) != -1 or int(ep["P_cross_at_h1_inner_hi_sign"]) != 1:
        raise AssertionError("Endpoint sign metadata mismatch")

    # 4. Verify 1-leaf Bernstein positivity of dP_cross on [A/L, B/L]
    lf = phase["dP_bernstein_leaf"]
    if (int(lf["A"]), int(lf["B"]), int(lf["L"])) != (A, B, L):
        raise AssertionError("dP_bernstein_leaf interval mismatch")
    S_b = Q(lf["S"])
    if S_b <= ZERO:
        raise AssertionError("dP_bernstein_leaf scale S must be positive")
    bs_rec = [Q(x) for x in lf["bs"]]
    bern_calc = bernstein_coeffs_on_interval(dP_cross, lo_mono, hi_mono)
    if len(bs_rec) != len(bern_calc):
        raise AssertionError("dP_bernstein_leaf length mismatch")
    for j, (bj, rj) in enumerate(zip(bern_calc, bs_rec)):
        if rj != S_b * bj:
            raise AssertionError(f"dP_bernstein_leaf coefficient {j} mismatch")
        if rj <= ZERO:
            raise AssertionError(f"dP_bernstein_leaf coefficient {j} non-positive")

    # 5. Verify shifted Q_shift strict monotonicity certificate on [A/L, B/L]
    S_mono = Q(phase["Q_shift_S"])
    if S_mono <= ZERO:
        raise AssertionError("Q_shift_S must be positive")
    Q_shift = poly_trim([Q(c) for c in phase["Q_shift_coeffs"]])
    if poly_comp(Q_shift, [Fraction(-A), Fraction(L)]) != poly_scale(S_mono, P_cross):
        raise AssertionError("Q_shift(700*h1 - 1000) != Q_shift_S * P_cross(h1)")
    if len(Q_shift) < 2:
        raise AssertionError("Q_shift degree too small")
    tail = sum((Fraction(k) * abs(Q_shift[k]) for k in range(2, len(Q_shift))), ZERO)
    if not (Q_shift[1] > tail):
        raise AssertionError("Q_shift strict monotonicity condition Q_1 > sum_{k>=2} k|Q_k| failed")

    # 6. Verify converse common-root rational formula c*(h1) = N_c(h1)/D_c(h1), D_c > 0, and c* enclosure
    Nc = poly_trim([Q(c) for c in phase["converse_Nc_coeffs"]])
    Dc = poly_trim([Q(c) for c in phase["converse_Dc_coeffs"]])
    Qp2 = poly_trim([Q(c) for c in phase["converse_Q_p2_coeffs"]])
    Qgd = poly_trim([Q(c) for c in phase["converse_Q_gd_coeffs"]])
    if len(Nc) != 30 or len(Dc) != 32 or len(Qp2) != 60 or len(Qgd) != 59:
        raise AssertionError("Phase transition converse polynomial degree mismatch")
    Nc2 = poly_mul(Nc, Nc)
    Nc3 = poly_mul(Nc2, Nc)
    Dc2 = poly_mul(Dc, Dc)
    Dc3 = poly_mul(Dc2, Dc)
    fp2_hom = poly_add(
        poly_add(poly_mul(fp2[0], Nc3), poly_mul(fp2[1], poly_mul(Nc2, Dc))),
        poly_add(poly_mul(fp2[2], poly_mul(Nc, Dc2)), poly_mul(fp2[3], Dc3)),
    )
    if fp2_hom != poly_mul(Qp2, P_cross):
        raise AssertionError("Converse F_p2 homogeneous division identity failed")
    fgd_hom = poly_add(
        poly_add(poly_mul(fgd[0], Nc3), poly_mul(fgd[1], poly_mul(Nc2, Dc))),
        poly_add(poly_mul(fgd[2], poly_mul(Nc, Dc2)), poly_mul(fgd[3], Dc3)),
    )
    if fgd_hom != poly_mul(Qgd, P_cross):
        raise AssertionError("Converse F_gd homogeneous division identity failed")

    lf_dc = phase["converse_Dc_bernstein_leaf"]
    if (int(lf_dc["A"]), int(lf_dc["B"]), int(lf_dc["L"])) != (A, B, L):
        raise AssertionError("converse_Dc_bernstein_leaf interval mismatch")
    S_dc = Q(lf_dc["S"])
    if S_dc <= ZERO:
        raise AssertionError("converse_Dc_bernstein_leaf S must be positive")
    bs_dc = [Q(x) for x in lf_dc["bs"]]
    bern_dc = bernstein_coeffs_on_interval(Dc, lo_mono, hi_mono)
    if len(bs_dc) != len(bern_dc):
        raise AssertionError("converse_Dc_bernstein_leaf length mismatch")
    for j, (bj, rj) in enumerate(zip(bern_dc, bs_dc)):
        if rj != S_dc * bj or rj <= ZERO:
            raise AssertionError(f"converse_Dc_bernstein_leaf coefficient {j} invalid")

    cb = phase["converse_cstar_bracket"]
    cA, cB, cL = int(cb["A"]), int(cb["B"]), int(cb["L"])
    if (cA, cB, cL) != (1428768, 1428769, 1000000):
        raise AssertionError("converse_cstar_bracket interval mismatch")
    if Q(cb["c_lo"]) != Fraction(27753, 10000) or Q(cb["c_hi"]) != Fraction(27754, 10000):
        raise AssertionError("converse_cstar_bracket c_lo/c_hi mismatch")
    t_lo = Fraction(cA, cL)
    t_hi = Fraction(cB, cL)
    for key, poly_b in (
        ("c_lo_bernstein_leaf", poly_sub(poly_scale(Fraction(10000), Nc), poly_scale(Fraction(27753), Dc))),
        ("c_hi_bernstein_leaf", poly_sub(poly_scale(Fraction(27754), Dc), poly_scale(Fraction(10000), Nc))),
    ):
        lf_b = cb[key]
        if (int(lf_b["A"]), int(lf_b["B"]), int(lf_b["L"])) != (cA, cB, cL):
            raise AssertionError(f"{key} interval mismatch")
        S_v = Q(lf_b["S"])
        if S_v <= ZERO:
            raise AssertionError(f"{key} S must be positive")
        bs_v = [Q(x) for x in lf_b["bs"]]
        bern_v = bernstein_coeffs_on_interval(poly_b, t_lo, t_hi)
        if len(bs_v) != len(bern_v):
            raise AssertionError(f"{key} length mismatch")
        for j, (bj, rj) in enumerate(zip(bern_v, bs_v)):
            if rj != S_v * bj or rj <= ZERO:
                raise AssertionError(f"{key} coefficient {j} invalid")

    return len(P_cross) - 1, len(bs_rec)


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


def verify_lean_sync(root_dir, discrete_certs, cont, phase):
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
        # Enforce ZERO unbounded finite-horizon trajectory quantifiers across all Lean modules
        if re.search(r"∀\s+\w+\s*:\s*Nat\s*,\s*gmin\s*≤\s*nsq", code):
            raise AssertionError(f"Forbidden unbounded hgmin quantifier in {p}")
        if p.name != "SmoothClass.lean":
            if re.search(r"\bDescentLB\s+f\s+g\b", code):
                raise AssertionError(f"Forbidden unbounded DescentLB hypothesis in {p}")
            if re.search(r"\bGlobalLB\s+f\b", code):
                raise AssertionError(f"Forbidden unbounded GlobalLB hypothesis in {p}")
            if re.search(r"∀\s+\w+\s+\w+\s*:\s*Nat\s*,\s*SmoothHypoconvexInterp\b", code):
                raise AssertionError(f"Forbidden unbounded SmoothHypoconvexInterp quantifier in {p}")
            if re.search(r"∀\s+\(?\w+\s*:\s*Nat\)?\s*,\s*x\s*\(\s*\w+\s*\*", code):
                raise AssertionError(f"Forbidden unbounded periodic GD recurrence quantifier in {p}")
            if re.search(r"∀\s+\(?\w+\s*:\s*Nat\)?\s*\(\s*\w+\s*:\s*Fin\b[^,]*,\s*x\s*\(", code):
                raise AssertionError(f"Forbidden unbounded block recurrence quantifier in {p}")
            if re.search(r"∀\s+\w+\s*:\s*Nat\s*,\s*x\s*\(\s*\w+\s*\+\s*2\s*\)", code):
                raise AssertionError(f"Forbidden unbounded HB recurrence quantifier in {p}")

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
            N0_al = int(cert["N0_aligned"])
            N0_all = int(cert["N0_all_crossover"])
            c0_lb = Q(cert["c0_with_lb_exact"])
            if f"def N0 : Nat := {N0}" not in block:
                raise AssertionError(f"Lean N0 mismatch in {name}")
            if f"def N0Aligned : Nat := {N0_al}" not in block:
                raise AssertionError(f"Lean N0Aligned mismatch in {name}")
            if f"def N0All : Nat := {N0_all}" not in block:
                raise AssertionError(f"Lean N0All mismatch in {name}")
            if f"def c0Lb : QRat := ⟨{c0_lb.numerator}, {c0_lb.denominator}⟩" not in block:
                raise AssertionError(f"Lean c0Lb mismatch in {name}")

    def parse_lean_int(src_blk, def_name, ctx):
        m = re.search(rf"\bdef {re.escape(def_name)} : Int := (-?\d+)", src_blk)
        if not m:
            raise AssertionError(f"Missing `def {def_name} : Int` in {ctx}")
        return int(m.group(1))

    def parse_lean_ipoly(src_blk, def_name, ctx):
        m = re.search(rf"\bdef {re.escape(def_name)} : List Int := \[([^\]]*)\]", src_blk)
        if not m:
            raise AssertionError(f"Missing `def {def_name} : List Int` in {ctx}")
        body = m.group(1).strip()
        if not body:
            return []
        return [int(x.strip()) for x in body.split(",")]

    def assert_lean_rat_poly(src_blk, poly_def, den_def, expected_q_coeffs, ctx):
        den = parse_lean_int(src_blk, den_def, ctx)
        if den <= 0:
            raise AssertionError(f"Non-positive {den_def} in {ctx}")
        nums = parse_lean_ipoly(src_blk, poly_def, ctx)
        got = poly_trim([Fraction(c, den) for c in nums])
        exp = poly_trim([Q(c) for c in expected_q_coeffs])
        if got != exp:
            raise AssertionError(f"Lean <-> JSON exact polynomial mismatch for {poly_def}/{den_def} in {ctx}")

    # Sync ContinuumPeriod2GD.lean: exact coefficients for h0, h1, t0 AND all 13/13 polynomials!
    cgd_src = strip_lean_comments(pjoin(lean_dir, "NonconvexCyclicPEP", "ContinuumPeriod2GD.lean").read_text(encoding="utf-8"))
    t2 = cont["t2_cyclic_gd_continuum"]
    assert_lean_rat_poly(cgd_src, "h0Poly", "h0Den", t2["h0_s"], "ContinuumPeriod2GD")
    assert_lean_rat_poly(cgd_src, "h1Poly", "h1Den", t2["h1_s"], "ContinuumPeriod2GD")
    assert_lean_rat_poly(cgd_src, "t0Poly", "t0Den", t2["t0_s"], "ContinuumPeriod2GD")
    t2_dens = {"gd_u_vanishing_ord2": 5, "gd_v": 5}
    for pname, pentry in t2["polynomials"].items():
        den = t2_dens.get(pname, 1)
        nums = parse_lean_ipoly(cgd_src, f"poly_{pname}", "ContinuumPeriod2GD")
        got = poly_trim([Fraction(c, den) for c in nums])
        exp = poly_trim([Q(c) for c in pentry["coeffs"]])
        if got != exp:
            raise AssertionError(f"Lean <-> JSON exact coefficient mismatch for poly_{pname} in ContinuumPeriod2GD")

    # Sync ContinuumHeavyBall.lean: exact coefficients for alpha, beta, pivot, P0..P5 AND all 84/84 polynomials!
    chb_src = strip_lean_comments(pjoin(lean_dir, "NonconvexCyclicPEP", "ContinuumHeavyBall.lean").read_text(encoding="utf-8"))
    for idx, patch in enumerate(cont["hb_all_q_continuum"]):
        pm = re.search(rf"namespace Patch{idx}\b(.*?)end Patch{idx}\b", chb_src, re.S)
        if not pm:
            raise AssertionError(f"Missing Patch{idx} in ContinuumHeavyBall.lean")
        pblock = pm.group(1)
        ctx = f"ContinuumHeavyBall.Patch{idx}"
        assert_lean_rat_poly(pblock, "alphaPoly", "alphaDen", patch["alpha_u"], ctx)
        assert_lean_rat_poly(pblock, "betaPoly", "betaDen", patch["beta_u"], ctx)
        assert_lean_rat_poly(pblock, "pivotPoly", "pivotDen", patch["gd_pivot_u"], ctx)
        for pi in range(6):
            assert_lean_rat_poly(pblock, f"P{pi}Poly", f"P{pi}Den", patch["P_upper_u"][pi], ctx)
        for pname, pentry in patch["polynomials"].items():
            assert_lean_rat_poly(pblock, f"poly_{pname}", f"den_{pname}", pentry["coeffs"], ctx)

    # Sync Genus0Period2.lean: exact phase-transition polynomials, Q_shift, and Bernstein leaf
    g0_src = strip_lean_comments(pjoin(lean_dir, "NonconvexCyclicPEP", "Genus0Period2.lean").read_text(encoding="utf-8"))
    for k in ("c3", "c2", "c1", "c0"):
        if parse_lean_ipoly(g0_src, f"phaseFp2_{k}", "Genus0Period2") != [int(c) for c in phase["F_p2_coeffs_in_c"][k]]:
            raise AssertionError(f"Lean <-> JSON mismatch for phaseFp2_{k}")
        if parse_lean_ipoly(g0_src, f"phaseFgd_{k}", "Genus0Period2") != [int(c) for c in phase["F_gd_h1_coeffs_in_c"][k]]:
            raise AssertionError(f"Lean <-> JSON mismatch for phaseFgd_{k}")
    if parse_lean_ipoly(g0_src, "poly_P_cross", "Genus0Period2") != [int(c) for c in phase["P_cross_coeffs"]]:
        raise AssertionError("Lean <-> JSON mismatch for poly_P_cross")
    if parse_lean_ipoly(g0_src, "poly_dP_cross", "Genus0Period2") != [int(c) for c in phase["dP_cross_coeffs"]]:
        raise AssertionError("Lean <-> JSON mismatch for poly_dP_cross")
    if parse_lean_int(g0_src, "phase_Q_shift_S", "Genus0Period2") != int(phase["Q_shift_S"]):
        raise AssertionError("Lean <-> JSON mismatch for phase_Q_shift_S")
    if parse_lean_ipoly(g0_src, "phase_Q_shift", "Genus0Period2") != [int(c) for c in phase["Q_shift_coeffs"]]:
        raise AssertionError("Lean <-> JSON mismatch for phase_Q_shift")
    lf = phase["dP_bernstein_leaf"]
    m_bs = re.search(r"def phase_dP_leaves\s*:\s*List BernLeaf\s*:=\s*\[\s*\{.*?S\s*:=\s*(\d+),\s*bs\s*:=\s*\[([^\]]*)\]", g0_src, re.S)
    if not m_bs:
        raise AssertionError("Missing phase_dP_leaves in Genus0Period2.lean")
    if int(m_bs.group(1)) != int(lf["S"]):
        raise AssertionError("Lean <-> JSON mismatch for phase_dP_leaves.S")
    lean_bs = [int(x.strip()) for x in m_bs.group(2).split(",")]
    if lean_bs != [int(x) for x in lf["bs"]]:
        raise AssertionError("Lean <-> JSON mismatch for phase_dP_leaves.bs")

    for jkey, ldef in (
        ("converse_Nc_coeffs", "poly_phase_Nc"),
        ("converse_Dc_coeffs", "poly_phase_Dc"),
        ("converse_Q_p2_coeffs", "poly_phase_Q_p2"),
        ("converse_Q_gd_coeffs", "poly_phase_Q_gd"),
    ):
        if parse_lean_ipoly(g0_src, ldef, "Genus0Period2") != [int(c) for c in phase[jkey]]:
            raise AssertionError(f"Lean <-> JSON mismatch for {ldef}")
    for ldef, lf_obj in (
        ("phase_Dc_leaves", phase["converse_Dc_bernstein_leaf"]),
        ("phase_clo_leaves", phase["converse_cstar_bracket"]["c_lo_bernstein_leaf"]),
        ("phase_chi_leaves", phase["converse_cstar_bracket"]["c_hi_bernstein_leaf"]),
    ):
        m_l = re.search(rf"def {ldef}\s*:\s*List BernLeaf\s*:=\s*\[\s*\{{.*?S\s*:=\s*(\d+),\s*bs\s*:=\s*\[([^\]]*)\]", g0_src, re.S)
        if not m_l:
            raise AssertionError(f"Missing {ldef} in Genus0Period2.lean")
        if int(m_l.group(1)) != int(lf_obj["S"]):
            raise AssertionError(f"Lean <-> JSON mismatch for {ldef}.S")
        if [int(x.strip()) for x in m_l.group(2).split(",")] != [int(x) for x in lf_obj["bs"]]:
            raise AssertionError(f"Lean <-> JSON mismatch for {ldef}.bs")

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
        "0.050701",
        "0.050700",
        "\\frac{100}{81}",
        "27825/10000",
        "27 t^3 + 333 t^2 - 3960 t + 6736",
        "19 u^3 + 301 u^2 - 1520 u + 1600",
        "10/7",
        "2 + 2\\sqrt{2}",
        "307",
        "94",
        "40",
        "19",
        "13",
        "4,972",
        "2,757",
        "4{,}974",
        "7{,}660.38",
        "7{,}658.98",
        "54{,}546",
        "359",
        "1,011",
        "97",
        "22",
        "61/61",
        "finMin",
        "IVTProperty",
        "P_{\\mathrm{cross}}",
        "SmoothHypoconvexInterpUpTo",
        "DescentLBUpTo",
        "converse\\_\\allowbreak maxima\\_\\allowbreak eq",
        "all\\_\\allowbreak integer\\_\\allowbreak comparison",
    ]
    for s in required_strings:
        if s not in tex:
            raise AssertionError(f"Paper sync failed: missing {s!r} in {tex_path.name}")

    # Independently verify the exact q = -1 Periodic HB (T=3) vs Constant HB (2-block) crossover
    by_name = {c["name"]: c for c in discrete_certs}
    c2 = by_name["const_hb_2block_q_m1"]
    p3 = by_name["periodic_hb_T3_q_m1"]
    c2_all = Q(c2["c0_all_with_lb_exact"])
    c2_c1 = Q(c2["c1_exact"])
    p3_all = Q(p3["c0_all_with_lb_exact"])
    p3_c1 = Q(p3["c1_exact"])
    if not (p3_all + p3_c1 * Fraction(4974) < c2_all + c2_c1 * Fraction(4974)):
        raise AssertionError("q = -1 all-integer comparison at N = 4974 failed")
    if not (p3_all + p3_c1 * Fraction(54545) < c2_all + c2_c1 * Fraction(54545)):
        raise AssertionError("q = -1 all-integer comparison at N = 54545 failed")
    if not (c2_all + c2_c1 * Fraction(54546) < p3_all + p3_c1 * Fraction(54546)):
        raise AssertionError("q = -1 all-integer overtaking at N = 54546 failed")

    # Verify every direct-init aligned N0_aligned AND all-integer N0_all_crossover appears in paper
    for cert in discrete_certs:
        if cert.get("init_mode") == "direct_Sinit":
            for key in ("N0_aligned", "N0_all_crossover"):
                val = int(cert[key])
                s_plain = str(val)
                s_comma = f"{val:,}"
                if s_plain not in tex and s_comma not in tex:
                    raise AssertionError(f"Paper sync failed: direct-init {key}={val} ({cert['name']}) not in paper")

    return len(required_strings)


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description="Zero-float exact rational verifier for NonconvexCyclicPEP v1.2.1")
    ap.add_argument("--data-dir", default=None, help="Path to data directory (default: <repo>/data)")
    ap.add_argument("--check-lean", action="store_true", help="Also verify Lean 4 <-> JSON sync & forbidden tokens")
    ap.add_argument("--check-paper", action="store_true", help="Also verify LaTeX paper synchronization")
    ap.add_argument("--skip-manifest", action="store_true", help="Skip SHA256SUMS check (for single-cert tamper tests)")
    ap.add_argument("--single-cert", default=None, help="Verify one single discrete JSON certificate file")
    ap.add_argument("--single-continuum", default=None, help="Verify one continuum JSON file")
    ap.add_argument("--single-phase", default=None, help="Verify one phase-transition crossing JSON file")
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

    if args.single_phase:
        phase = json.loads(pathlib.Path(args.single_phase).read_text(encoding="utf-8"))
        deg_p, n_bs = verify_phase_transition_certificate(phase)
        print(f"OK single phase-transition: deg={deg_p}, {n_bs} positive Bernstein coeffs")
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
        if p.name in ("continuum_certificates.json", "phase_transition_certificate.json"):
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
    phase = json.loads(pjoin(data_dir, "phase_transition_certificate.json").read_text(encoding="utf-8"))
    deg_p, n_bs = verify_phase_transition_certificate(phase)

    lean_msg = ""
    if args.check_lean:
        n_lean = verify_lean_sync(repo_root, discrete_certs, cont, phase)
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
        f"Phase-transition (deg {deg_p}, {n_bs} dP + converse Dc/c* Bernstein > 0) | "
        f"Cubic field sep OK{lean_msg}{paper_msg}"
    )


if __name__ == "__main__":
    main()
