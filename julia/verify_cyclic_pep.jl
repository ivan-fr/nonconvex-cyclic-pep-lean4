#!/usr/bin/env julia
#=
Independent Zero-Float Exact-Rational Verifier (Chain 3) for NonconvexCyclicPEP v1.0.0.

Uses strictly Julia Base stdlib (`BigInt`, `Rational{BigInt}`), ZERO external packages,
and ZERO floating-point arithmetic. Independently verifies:
  1. All 22 discrete SOS certificates (6 Periodic GD + 5 Multi-Block Constant HB + 11 Periodic HB),
     including exact matrix assembly, f-flow balance, pivoted Rational{BigInt} LDL^T + exact
     reconstruction, strict zero-weight-slack, and exact cubic-SOS GD dominance & crossover N0.
  2. All 97 continuum polynomials across Continuum Theorem I (13 polys on q in [-0.050176, 0))
     and Continuum Theorem II (84 polys across 4 abutting patches covering q in [-1, 0) with 0 gap),
     including algebraic identities, 100 exact Bernstein leaves, and both order-2 Regime-1 blow-ups.
  3. Exact genus-0 period-2 curve & cubic number-field separation at q = -1/20.
  4. Exact Lean 4 source constant synchronization (when run on full repository).
=#

const R0 = Rational{BigInt}(0, 1)
const R1 = Rational{BigInt}(1, 1)
const R2 = Rational{BigInt}(2, 1)
const RHALF = Rational{BigInt}(1, 2)

# ---------------------------------------------------------------------------
# Minimal Pure-Stdlib Exact JSON Parser (ZERO floats, ZERO packages)
# ---------------------------------------------------------------------------

mutable struct JParser
    s::String
    i::Int
    n::Int
end

function skip_ws!(p::JParser)
    while p.i <= p.n
        c = p.s[p.i]
        if c == ' ' || c == '\t' || c == '\n' || c == '\r'
            p.i = nextind(p.s, p.i)
        else
            break
        end
    end
end

function parse_string!(p::JParser)::String
    @assert p.s[p.i] == '"'
    p.i = nextind(p.s, p.i)
    buf = IOBuffer()
    while p.i <= p.n
        c = p.s[p.i]
        p.i = nextind(p.s, p.i)
        if c == '"'
            return String(take!(buf))
        elseif c == '\\'
            esc = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if esc == '"' || esc == '\\' || esc == '/'
                write(buf, esc)
            elseif esc == 'n'
                write(buf, '\n')
            elseif esc == 't'
                write(buf, '\t')
            elseif esc == 'r'
                write(buf, '\r')
            else
                error("Unsupported JSON escape: \\$esc")
            end
        else
            write(buf, c)
        end
    end
    error("Unterminated JSON string")
end

function parse_int!(p::JParser)::BigInt
    start = p.i
    if p.i <= p.n && p.s[p.i] == '-'
        p.i = nextind(p.s, p.i)
    end
    while p.i <= p.n && isdigit(p.s[p.i])
        p.i = nextind(p.s, p.i)
    end
    if p.i <= p.n && (p.s[p.i] == '.' || p.s[p.i] == 'e' || p.s[p.i] == 'E')
        error("Forbidden floating-point literal in JSON at pos $(p.i)")
    end
    return parse(BigInt, p.s[start:prevind(p.s, p.i)])
end

function parse_val!(p::JParser)
    skip_ws!(p)
    c = p.s[p.i]
    if c == '"'
        return parse_string!(p)
    elseif c == '{'
        p.i = nextind(p.s, p.i)
        d = Dict{String, Any}()
        skip_ws!(p)
        if p.s[p.i] == '}'
            p.i = nextind(p.s, p.i)
            return d
        end
        while true
            skip_ws!(p)
            k = parse_string!(p)
            skip_ws!(p)
            @assert p.s[p.i] == ':'
            p.i = nextind(p.s, p.i)
            v = parse_val!(p)
            d[k] = v
            skip_ws!(p)
            if p.s[p.i] == ','
                p.i = nextind(p.s, p.i)
            elseif p.s[p.i] == '}'
                p.i = nextind(p.s, p.i)
                return d
            else
                error("Expected ',' or '}' in JSON object at pos $(p.i)")
            end
        end
    elseif c == '['
        p.i = nextind(p.s, p.i)
        arr = Any[]
        skip_ws!(p)
        if p.s[p.i] == ']'
            p.i = nextind(p.s, p.i)
            return arr
        end
        while true
            push!(arr, parse_val!(p))
            skip_ws!(p)
            if p.s[p.i] == ','
                p.i = nextind(p.s, p.i)
            elseif p.s[p.i] == ']'
                p.i = nextind(p.s, p.i)
                return arr
            else
                error("Expected ',' or ']' in JSON array at pos $(p.i)")
            end
        end
    elseif c == 't'
        @assert startswith(SubString(p.s, p.i), "true")
        p.i += 4
        return true
    elseif c == 'f'
        @assert startswith(SubString(p.s, p.i), "false")
        p.i += 5
        return false
    elseif c == 'n'
        @assert startswith(SubString(p.s, p.i), "null")
        p.i += 4
        return nothing
    else
        return parse_int!(p)
    end
end

function parse_json_file(path::AbstractString)
    txt = read(path, String)
    p = JParser(txt, firstindex(txt), lastindex(txt))
    return parse_val!(p)
end

function parse_q(x)::Rational{BigInt}
    if x isa Rational{BigInt}
        return x
    elseif x isa Integer
        return Rational{BigInt}(BigInt(x), BigInt(1))
    end
    s = strip(String(x))
    idx = findfirst('/', s)
    if idx === nothing
        return Rational{BigInt}(parse(BigInt, s), BigInt(1))
    else
        num = parse(BigInt, s[firstindex(s):prevind(s, idx)])
        den = parse(BigInt, s[nextind(s, idx):lastindex(s)])
        @assert den > 0 "Non-positive rational denominator in $s"
        return Rational{BigInt}(num, den)
    end
end

# ---------------------------------------------------------------------------
# Exact Rational Pivoted LDL^T & Interpolation Matrix
# ---------------------------------------------------------------------------

function verify_psd_ldlt!(M::Matrix{Rational{BigInt}}, label::String)
    n = size(M, 1)
    @assert size(M, 2) == n "$label: non-square"
    for i in 1:n, j in (i+1):n
        @assert M[i, j] == M[j, i] "$label: asymmetric at ($i, $j)"
    end
    A = copy(M)
    perm = collect(1:n)
    L = Matrix{Rational{BigInt}}(undef, n, n)
    for i in 1:n, j in 1:n
        L[i, j] = (i == j) ? R1 : R0
    end
    D = fill(R0, n)

    for k in 1:n
        best = k
        for i in k:n
            if A[i, i] > A[best, best]
                best = i
            end
        end
        @assert A[best, best] >= R0 "$label: negative pivot $(A[best, best]) at step $k"
        if best != k
            for j in 1:n
                A[k, j], A[best, j] = A[best, j], A[k, j]
            end
            for i in 1:n
                A[i, k], A[i, best] = A[i, best], A[i, k]
            end
            for j in 1:(k-1)
                L[k, j], L[best, j] = L[best, j], L[k, j]
            end
            perm[k], perm[best] = perm[best], perm[k]
        end
        piv = A[k, k]
        if piv == R0
            for i in k:n, j in k:n
                @assert A[i, j] == R0 "$label: zero pivot with nonzero ($i,$j)"
            end
            break
        end
        D[k] = piv
        row_k = [A[k, j] for j in 1:n]
        for i in (k+1):n
            lik = row_k[i] // piv
            L[i, k] = lik
            A[i, k] = R0
            A[k, i] = R0
            for j in (k+1):n
                A[i, j] -= lik * row_k[j]
            end
        end
    end

    for i in 1:n, j in 1:n
        acc = R0
        for k in 1:n
            if D[k] != R0
                acc += L[i, k] * D[k] * L[j, k]
            end
        end
        @assert acc == M[perm[i], perm[j]] "$label: LDL^T reconstruction mismatch at ($i,$j)"
    end
    return count(>(R0), D)
end

function interp_matrix(q::Rational{BigInt}, xi, xj, gi, gj)
    d = length(xi)
    dx = [xi[a] - xj[a] for a in 1:d]
    dg = [gi[a] - gj[a] for a in 1:d]
    c = RHALF // (R1 - q)
    A = Matrix{Rational{BigInt}}(undef, d, d)
    for a in 1:d, b in 1:d
        t1 = -RHALF * (gj[a] * dx[b] + dx[a] * gj[b])
        t2 = -c * dg[a] * dg[b]
        t3 = -c * q * dx[a] * dx[b]
        t4 = c * q * (dg[a] * dx[b] + dx[a] * dg[b])
        A[a, b] = t1 + t2 + t3 + t4
    end
    return A
end

function verify_gd_sos(q::Rational{BigInt}, c1::Rational{BigInt}, sos::Dict{String, Any}, label::String)
    @assert q <= R0 "$label: q > 0"
    @assert (R2 - q) < (R1 - q) * c1 "$label: Branch 1 dominance failed"
    h0 = parse_q(sos["h0"])
    r = parse_q(sos["r"])
    sig = parse_q(sos["sig"])
    tau = parse_q(sos["tau"])
    @assert r > R0 && sig > R0 && tau > R0 "$label: GD SOS witness not positive"
    nq = -q
    @assert r == R2 * (R1 + q) + R2 * nq * h0 "$label: r identity mismatch"
    @assert sig == -(Rational{BigInt}(4) + c1 * (R1 + q)) - nq * h0 * h0 + R2 * r * h0 "$label: sig identity mismatch"
    @assert tau == R2 * c1 - r * h0 * h0 "$label: tau identity mismatch"
end

# ---------------------------------------------------------------------------
# Discrete Certificate Verification (All 22/22)
# ---------------------------------------------------------------------------

function verify_discrete_gd(cert::Dict{String, Any})
    name = String(cert["name"])
    T = Int(cert["period_T"])
    q = parse_q(cert["q"])
    steps = [parse_q(x) for x in cert["steps"]]
    c1 = parse_q(cert["c1_exact"])
    p = parse_q(cert["p_exact"])
    v = [parse_q(x) for x in cert["v"]]
    pairs = cert["pairs"]
    lam = [parse_q(x) for x in cert["lam"]]

    d = T + 1
    @assert length(steps) == T && length(v) == d && length(pairs) == length(lam)
    @assert p >= R0 && all(>=(R0), lam) && all(>=(R0), v)

    bal = fill(R0, d)
    for idx in 1:length(pairs)
        i = Int(pairs[idx][1]) + 1
        j = Int(pairs[idx][2]) + 1
        bal[i] += lam[idx]
        bal[j] -= lam[idx]
    end
    rhs = [k == 1 ? R1 : (k == d ? -R1 : R0) for k in 1:d]
    @assert bal == rhs "$name: f-flow balance mismatch"
    @assert c1 == (R2 * sum(v)) // Rational{BigInt}(T) "$name: c1 mismatch"

    X = [fill(R0, d) for _ in 1:d]
    for k in 1:T
        X[k+1] = copy(X[k])
        X[k+1][k] -= steps[k]
    end
    G = [[j == k ? R1 : R0 for j in 1:d] for k in 1:d]

    S = fill(R0, d, d)
    S[1, 1] += p
    S[d, d] -= p
    for k in 1:d
        S[k, k] -= v[k]
    end
    for idx in 1:length(pairs)
        l = lam[idx]
        if l != R0
            i = Int(pairs[idx][1]) + 1
            j = Int(pairs[idx][2]) + 1
            A = interp_matrix(q, X[i], X[j], G[i], G[j])
            S .-= l .* A
        end
    end
    verify_psd_ldlt!(S, "$name.S")
    verify_gd_sos(q, c1, cert["gd_sos"], "$name.gd_sos")
    return false
end

function verify_discrete_hb(cert::Dict{String, Any})
    name = String(cert["name"])
    T = Int(cert["period_T"])
    q = parse_q(cert["q"])
    alphas = [parse_q(x) for x in cert["alphas"]]
    betas = [parse_q(x) for x in cert["betas"]]
    c1 = parse_q(cert["c1_exact"])
    cf = parse_q(cert["cf"])
    v = [parse_q(x) for x in cert["v"]]
    P_up = [parse_q(x) for x in cert["P_upper"]]
    pairs = cert["pairs"]
    lam = [parse_q(x) for x in cert["lam"]]
    init_mode = get(cert, "init_mode", "steady_state_block")

    n_nodes = T + 2
    @assert length(alphas) == T && length(betas) == T && length(v) == n_nodes && length(P_up) == 6
    @assert R0 <= cf <= R1 && all(>=(R0), lam) && all(>=(R0), v)

    bal = fill(R0, n_nodes)
    for idx in 1:length(pairs)
        i = Int(pairs[idx][1]) + 1
        j = Int(pairs[idx][2]) + 1
        bal[i] += lam[idx]
        bal[j] -= lam[idx]
    end
    rhs = fill(R0, n_nodes)
    rhs[1] += cf
    rhs[2] += (R1 - cf)
    rhs[T+1] -= cf
    rhs[T+2] -= (R1 - cf)
    @assert bal == rhs "$name: f-flow balance mismatch"
    @assert c1 == (R2 * sum(v)) // Rational{BigInt}(T) "$name: c1 mismatch"

    P = [P_up[1] P_up[2] P_up[3];
         P_up[2] P_up[4] P_up[5];
         P_up[3] P_up[5] P_up[6]]
    verify_psd_ldlt!(P, "$name.P")

    d = T + 3
    e = [[j == k ? R1 : R0 for j in 1:d] for k in 1:d]
    X = Vector{Vector{Rational{BigInt}}}(undef, n_nodes)
    X[1] = [-x for x in e[1]]
    X[2] = fill(R0, d)
    dprev = copy(e[1])
    for k in 1:T
        gk1 = e[k+2]
        dnext = [-alphas[k] * gk1[j] + betas[k] * dprev[j] for j in 1:d]
        X[k+2] = [X[k+1][j] + dnext[j] for j in 1:d]
        dprev = dnext
    end
    dT = dprev
    G = [e[k+1] for k in 1:n_nodes]
    U0 = [e[1], G[1], G[2]]
    UT = [dT, G[T+1], G[T+2]]

    S = fill(R0, d, d)
    for a in 1:d, b in 1:d
        acc = R0
        for i in 1:3, j in 1:3
            acc += U0[i][a] * P[i, j] * U0[j][b] - UT[i][a] * P[i, j] * UT[j][b]
        end
        S[a, b] = acc
    end
    for k in 1:n_nodes
        S[k+1, k+1] -= v[k]
    end
    for idx in 1:length(pairs)
        l = lam[idx]
        if l != R0
            i = Int(pairs[idx][1]) + 1
            j = Int(pairs[idx][2]) + 1
            A = interp_matrix(q, X[i], X[j], G[i], G[j])
            S .-= l .* A
        end
    end
    verify_psd_ldlt!(S, "$name.S_step")
    verify_gd_sos(q, c1, cert["gd_sos"], "$name.gd_sos")

    if init_mode == "direct_Sinit"
        cg0 = parse_q(cert["c_g0"])
        cg1 = parse_q(cert["c_g1"])
        w0 = parse_q(cert["w0_eff"])
        w1 = parse_q(cert["w1_eff"])
        @assert w0 == v[1] - cg0 && w1 == v[2] - cg1 "$name: w0/w1 mismatch"
        @assert w0 >= R0 && w1 >= R0 "$name: negative effective weight slack"
        c0_no = parse_q(cert["c0_no_lb_exact"])
        c0_lb = parse_q(cert["c0_with_lb_exact"])
        @assert c0_no == -c1 - R2 * (cg0 + cg1) "$name: c0_no_lb mismatch"
        @assert c0_lb == c0_no + R1 "$name: c0_with_lb mismatch"
        U1 = [[-alphas[1], R0], [R1, R0], [R0, R1]]
        A01 = interp_matrix(q, [R0, R0], [-alphas[1], R0], [R1, R0], [R0, R1])
        S_init = fill(R0, 2, 2)
        for a in 1:2, b in 1:2
            diag = (a == 1 && b == 1) ? cg0 : ((a == 2 && b == 2) ? cg1 : R0)
            tP = R0
            for i in 1:3, j in 1:3
                tP += U1[i][a] * P[i, j] * U1[j][b]
            end
            S_init[a, b] = diag - (R1 - cf) * A01[a, b] - tP
        end
        verify_psd_ldlt!(S_init, "$name.S_init")
        N0 = Int(cert["N0_crossover"])
        @assert N0 > 0
        c1_eff = c1 + (c0_lb - R1) // Rational{BigInt}(N0)
        verify_gd_sos(q, c1_eff, cert["crossover_gd_sos"], "$name.crossover_gd_sos")
        return true
    end
    return false
end

# ---------------------------------------------------------------------------
# Exact Univariate Polynomials & Bernstein / Vanishing-Margin Verifier
# ---------------------------------------------------------------------------

function poly_trim(p::Vector{Rational{BigInt}})
    r = copy(p)
    while length(r) > 1 && r[end] == R0
        pop!(r)
    end
    return isempty(r) ? [R0] : r
end

function poly_add(a::Vector{Rational{BigInt}}, b::Vector{Rational{BigInt}})
    n = max(length(a), length(b))
    return poly_trim([(i <= length(a) ? a[i] : R0) + (i <= length(b) ? b[i] : R0) for i in 1:n])
end

function poly_sub(a::Vector{Rational{BigInt}}, b::Vector{Rational{BigInt}})
    n = max(length(a), length(b))
    return poly_trim([(i <= length(a) ? a[i] : R0) - (i <= length(b) ? b[i] : R0) for i in 1:n])
end

function poly_mul(a::Vector{Rational{BigInt}}, b::Vector{Rational{BigInt}})
    r = fill(R0, length(a) + length(b) - 1)
    for i in 1:length(a)
        a[i] == R0 && continue
        for j in 1:length(b)
            r[i + j - 1] += a[i] * b[j]
        end
    end
    return poly_trim(r)
end

function poly_scale(c::Rational{BigInt}, a::Vector{Rational{BigInt}})
    return poly_trim([c * x for x in a])
end

function poly_eval(p::Vector{Rational{BigInt}}, x::Rational{BigInt})
    acc = R0
    for i in length(p):-1:1
        acc = acc * x + p[i]
    end
    return acc
end

function bernstein_on_interval(coeffs::Vector{Rational{BigInt}}, lo::Rational{BigInt}, hi::Rational{BigInt})
    d = length(coeffs) - 1
    h = hi - lo
    u_poly = fill(R0, d + 1)
    lin = [lo, h]
    pwr = [R1]
    for k in 0:d
        ck = coeffs[k+1]
        if ck != R0
            for j in 1:length(pwr)
                u_poly[j] += ck * pwr[j]
            end
        end
        if k < d
            pwr = poly_mul(pwr, lin)
        end
    end
    bern = Vector{Rational{BigInt}}(undef, d + 1)
    for j in 0:d
        bj = R0
        for k in 0:j
            bj += u_poly[k+1] * Rational{BigInt}(binomial(BigInt(j), BigInt(k)), binomial(BigInt(d), BigInt(k)))
        end
        bern[j+1] = bj
    end
    return bern
end

function verify_continuum_poly(name::String, entry::Dict{String, Any}, dom_lo::Rational{BigInt}, dom_hi::Rational{BigInt}, allow_van::Bool)
    coeffs = [parse_q(c) for c in entry["coeffs"]]
    order_m = Int(entry["order_m"])
    @assert length(coeffs) - 1 == Int(entry["degree"]) "$name: degree mismatch"
    leaf_count = 0
    if order_m == 0
        leaves = entry["leaves"]
        @assert !isempty(leaves) "$name: empty leaves"
        cur = dom_lo
        for lf in leaves
            lo = parse_q(lf["lo"])
            hi = parse_q(lf["hi"])
            @assert lo == cur && lo < hi "$name: non-contiguous leaf"
            b_calc = bernstein_on_interval(coeffs, lo, hi)
            b_rec = [parse_q(x) for x in lf["bernstein"]]
            @assert b_calc == b_rec "$name: Bernstein mismatch"
            @assert all(>(R0), b_calc) "$name: non-positive Bernstein coeff"
            cur = hi
            leaf_count += 1
        end
        @assert cur == dom_hi "$name: cover incomplete"
    else
        @assert allow_van && order_m == 2 "$name: unexpected order_m=$order_m"
        vc = entry["vanishing_cert"]
        @assert Int(vc["vanishing_order"]) == 2
        @assert coeffs[1] == R0 && coeffs[2] == R0 && coeffs[3] > R0 "$name: order-2 vanishing violated"
        desing = [parse_q(x) for x in vc["desing_coeffs"]]
        @assert desing == coeffs[3:end]
        r = parse_q(vc["asym_radius"])
        @assert dom_lo < r <= dom_hi
        tail = R0
        rp = R1
        for k in 4:length(coeffs)
            rp *= r
            tail += abs(coeffs[k]) * rp
        end
        @assert coeffs[3] > tail "$name: Regime 1 blow-up failed"
        leaves = vc["leaves"]
        if r == dom_hi
            @assert isempty(leaves)
        else
            @assert !isempty(leaves)
            cur = r
            for lf in leaves
                lo = parse_q(lf["lo"])
                hi = parse_q(lf["hi"])
                @assert lo == cur && lo < hi
                b_calc = bernstein_on_interval(coeffs, lo, hi)
                b_rec = [parse_q(x) for x in lf["bernstein"]]
                @assert b_calc == b_rec && all(>(R0), b_calc)
                cur = hi
                leaf_count += 1
            end
            @assert cur == dom_hi
        end
    end
    return leaf_count
end

function verify_continuum_all(cont::Dict{String, Any})
    t2 = cont["t2_cyclic_gd_continuum"]
    B = parse_q(t2["domain_B"])
    @assert B == Rational{BigInt}(28, 125)
    t2_polys = t2["polynomials"]
    @assert length(t2_polys) == 13
    total_polys = 0
    total_leaves = 0
    for (pname, pentry) in t2_polys
        total_leaves += verify_continuum_poly("t2.$pname", pentry, R0, B, pname == "gd_u_vanishing_ord2")
        total_polys += 1
    end

    h1_s = [parse_q(c) for c in t2["h1_s"]]
    h0_s = [parse_q(c) for c in t2["h0_s"]]
    q_s = [R0, R0, -R1]
    den_h1_calc = poly_scale(Rational{BigInt}(16900), poly_sub([R2], poly_mul(poly_add([R1], q_s), h1_s)))
    @assert den_h1_calc == poly_trim([parse_q(c) for c in t2_polys["den_h1_pos"]["coeffs"]])
    D_calc = poly_scale(Rational{BigInt}(169000),
        poly_add(poly_add(poly_sub(
            poly_mul(poly_mul(q_s, poly_sub(q_s, [R1])), poly_mul(h0_s, h1_s)),
            poly_mul(poly_add([R1], q_s), h0_s)),
            poly_mul(poly_sub([R1], q_s), h1_s)), [R2]))
    @assert D_calc == poly_trim([parse_q(c) for c in t2_polys["D_pos"]["coeffs"]])

    patches = cont["hb_all_q_continuum"]
    @assert length(patches) == 4
    expected = [(R0, Rational{BigInt}(1, 7)), (Rational{BigInt}(1, 7), Rational{BigInt}(1, 3)),
                (Rational{BigInt}(1, 3), Rational{BigInt}(7, 10)), (Rational{BigInt}(7, 10), R1)]
    for idx in 1:4
        patch = patches[idx]
        s_lo = parse_q(patch["s_lo"])
        s_hi = parse_q(patch["s_hi"])
        u_B = parse_q(patch["u_B"])
        @assert (s_lo, s_hi) == expected[idx] && u_B == s_hi - s_lo
        ppolys = patch["polynomials"]
        @assert length(ppolys) == 21
        for (pname, pentry) in ppolys
            total_leaves += verify_continuum_poly("hb$(idx-1).$pname", pentry, R0, u_B, idx == 1 && pname == "gd_u_vanishing_ord2")
            total_polys += 1
        end
        P_u = [[parse_q(c) for c in row] for row in patch["P_upper_u"]]
        p00, p01, p02, p11, p12, p22 = P_u
        d1 = poly_trim(p00)
        d2 = poly_sub(poly_mul(p00, p11), poly_mul(p01, p01))
        d3 = poly_add(
            poly_sub(poly_mul(p00, poly_sub(poly_mul(p11, p22), poly_mul(p12, p12))),
                     poly_mul(p01, poly_sub(poly_mul(p01, p22), poly_mul(p12, p02)))),
            poly_mul(p02, poly_sub(poly_mul(p01, p12), poly_mul(p11, p02))))
        @assert d1 == poly_trim([parse_q(c) for c in ppolys["P_d1"]["coeffs"]])
        @assert d2 == poly_trim([parse_q(c) for c in ppolys["P_d2"]["coeffs"]])
        @assert d3 == poly_trim([parse_q(c) for c in ppolys["P_d3"]["coeffs"]])

        l0 = poly_trim([parse_q(c) for c in ppolys["lam0"]["coeffs"]])
        l1 = poly_trim([parse_q(c) for c in ppolys["lam1"]["coeffs"]])
        l2 = poly_trim([parse_q(c) for c in ppolys["lam2"]["coeffs"]])
        l3 = poly_trim([parse_q(c) for c in ppolys["lam3"]["coeffs"]])
        l5 = poly_trim([parse_q(c) for c in ppolys["lam5"]["coeffs"]])
        cf_p = poly_trim([parse_q(c) for c in ppolys["cf"]["coeffs"]])
        omcf_p = poly_trim([parse_q(c) for c in ppolys["one_minus_cf"]["coeffs"]])
        @assert poly_add(cf_p, omcf_p) == [R1]
        @assert poly_sub(poly_sub(l0, l1), l5) == cf_p
        @assert poly_sub(poly_sub(poly_add(l1, l2), l0), l3) == poly_sub(omcf_p, cf_p)
        @assert poly_sub(poly_add(l3, l5), l2) == poly_scale(-R1, omcf_p)
    end
    return total_polys, total_leaves
end

function verify_cubic_separation()
    q = Rational{BigInt}(-1, 20)
    h1 = Rational{BigInt}(10, 7)
    @assert (R1 - q) * h1 * h1 + R2 * q * h1 - R2 == R0
    p_t2 = [Rational{BigInt}(6736), Rational{BigInt}(-3960), Rational{BigInt}(333), Rational{BigInt}(27)]
    p_gd = [Rational{BigInt}(1600), Rational{BigInt}(-1520), Rational{BigInt}(301), Rational{BigInt}(19)]
    @assert poly_eval(p_t2, Rational{BigInt}(21638, 10000)) > R0 && poly_eval(p_t2, Rational{BigInt}(21639, 10000)) < R0
    @assert poly_eval(p_gd, Rational{BigInt}(16415, 10000)) > R0 && poly_eval(p_gd, Rational{BigInt}(16416, 10000)) < R0
    sep = Rational{BigInt}(27825, 10000)
    t_lo = Rational{BigInt}(21638, 10000)
    t_hi = Rational{BigInt}(21639, 10000)
    num_lo = (Rational{BigInt}(10) - Rational{BigInt}(3) * t_hi) * (Rational{BigInt}(3) * t_lo + Rational{BigInt}(4)) * (Rational{BigInt}(3) * t_lo + Rational{BigInt}(116))
    den_hi = Rational{BigInt}(882) * (Rational{BigInt}(4) - t_lo)
    @assert sep < num_lo // den_hi
    verify_gd_sos(q, sep, Dict{String, Any}(
        "h0" => "16419/10000",
        "r" => "206419/100000",
        "sig" => "440683/2000000000",
        "tau" => "2830921941/10000000000000",
    ), "cubic_sep_q_m1_20")
end

function verify_lean_sync(repo_root::String, certs::Vector{Dict{String, Any}})
    gd_src = read(joinpath(repo_root, "lean", "NonconvexCyclicPEP", "DiscreteGD.lean"), String)
    hb_src = read(joinpath(repo_root, "lean", "NonconvexCyclicPEP", "DiscreteHB.lean"), String)
    for cert in certs
        name = String(cert["name"])
        src = startswith(String(cert["kind"]), "periodic_gd") ? gd_src : hb_src
        @assert occursin("namespace $name", src) "Missing Lean namespace $name"
        c1 = parse_q(cert["c1_exact"])
        @assert occursin("def c1 : QRat := ⟨$(numerator(c1)), $(denominator(c1))⟩", src) "Lean c1 mismatch for $name"
        if get(cert, "init_mode", "") == "direct_Sinit"
            N0 = Int(cert["N0_crossover"])
            @assert occursin("def N0 : Nat := $N0", src) "Lean N0 mismatch for $name"
        end
    end
end

function main()
    if length(ARGS) >= 2 && ARGS[1] == "--single-cert"
        cert = parse_json_file(ARGS[2])
        if startswith(String(cert["kind"]), "periodic_gd")
            verify_discrete_gd(cert)
        else
            verify_discrete_hb(cert)
        end
        println("OK single cert: $(cert["name"])")
        flush(stdout)
        return
    elseif length(ARGS) >= 2 && ARGS[1] == "--single-continuum"
        cont = parse_json_file(ARGS[2])
        n_p, n_l = verify_continuum_all(cont)
        println("OK single continuum: $n_p polys, $n_l leaves")
        flush(stdout)
        return
    end

    repo_root = abspath(joinpath(@__DIR__, ".."))
    data_dir = length(ARGS) >= 1 ? abspath(ARGS[1]) : joinpath(repo_root, "data")
    files = sort(filter(f -> endswith(f, ".json"), readdir(data_dir)))

    certs = Dict{String, Any}[]
    n_gd = 0
    n_hb = 0
    n_direct = 0
    for f in files
        f == "continuum_certificates.json" && continue
        cert = parse_json_file(joinpath(data_dir, f))
        push!(certs, cert)
        if startswith(String(cert["kind"]), "periodic_gd")
            verify_discrete_gd(cert)
            n_gd += 1
        else
            if verify_discrete_hb(cert)
                n_direct += 1
            end
            n_hb += 1
        end
    end
    @assert n_gd == 6 && n_hb == 16 && n_direct == 14

    cont = parse_json_file(joinpath(data_dir, "continuum_certificates.json"))
    n_polys, n_leaves = verify_continuum_all(cont)
    verify_cubic_separation()
    verify_lean_sync(repo_root, certs)

    println("PASS [Julia Rational{BigInt} Chain 3]: Discrete ($n_gd GD + $n_hb HB = 22/22, $n_direct/14 direct-init) | Continuum ($n_polys/97 polys, $n_leaves/100 Bernstein leaves, 0-gap) | Cubic sep OK | Lean sync OK")
    flush(stdout)
end

main()
