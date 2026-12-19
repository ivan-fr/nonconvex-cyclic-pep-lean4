#!/usr/bin/env julia
#=
Independent Zero-Float Exact-Rational Verifier (Chain 3) for NonconvexCyclicPEP v1.2.0.

Uses strictly Julia Base stdlib (`BigInt`, `Rational{BigInt}`), ZERO external packages,
and ZERO floating-point arithmetic. Independently verifies:
  1. All 22 discrete SOS certificates (6 Periodic GD + 5 Multi-Block Constant HB + 11 Periodic HB),
     including exact matrix assembly, f-flow balance, pivoted Rational{BigInt} LDL^T + exact
     reconstruction, strict zero-weight-slack, and exact cubic-SOS GD dominance & crossover N0.
  2. All 97 continuum polynomials across Continuum Theorem I (13 polys on q in [-0.050176, 0))
     and Continuum Theorem II (84 polys across 4 abutting patches covering q in [-1, 0) with 0 gap),
     including algebraic identities, 100 exact Bernstein leaves, and both order-2 Regime-1 blow-ups.
  3. Exact genus-0 period-2 curve, cubic number-field separation at q = -1/20, AND complete
     algebraic phase-transition crossing certificate (3x3 Bezout resultant, degree-41 P_cross,
     1-leaf Bernstein positivity of dP_cross, shifted Q_shift strict monotonicity, endpoint signs).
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

        N0_al = Int(cert["N0_aligned"])
        @assert N0_al >= N0 && mod(N0_al, T) == 1 && N0_al >= T + 1 "$name: invalid N0_aligned"
        c1_eff_al = c1 + (c0_lb - R1) // Rational{BigInt}(N0_al)
        verify_gd_sos(q, c1_eff_al, cert["crossover_aligned_gd_sos"], "$name.crossover_aligned_gd_sos")

        c0_all_no = parse_q(cert["c0_all_no_lb_exact"])
        c0_all_lb = parse_q(cert["c0_all_with_lb_exact"])
        @assert c0_all_no == c0_no - Rational{BigInt}(T - 1) * c1 "$name: c0_all_no mismatch"
        @assert c0_all_lb == c0_lb - Rational{BigInt}(T - 1) * c1 "$name: c0_all_lb mismatch"
        N0_all = Int(cert["N0_all_crossover"])
        @assert N0_all >= T + 1 "$name: invalid N0_all_crossover"
        c1_eff_all = c1 + (c0_all_lb - R1) // Rational{BigInt}(N0_all)
        verify_gd_sos(q, c1_eff_all, cert["crossover_all_gd_sos"], "$name.crossover_all_gd_sos")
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

function poly_deriv(p::Vector{Rational{BigInt}})
    length(p) <= 1 && return [R0]
    return poly_trim([Rational{BigInt}(k) * p[k + 1] for k in 1:(length(p) - 1)])
end

function poly_comp(p::Vector{Rational{BigInt}}, q_poly::Vector{Rational{BigInt}})
    acc = [R0]
    for i in length(p):-1:1
        acc = poly_add(poly_mul(acc, q_poly), [p[i]])
    end
    return acc
end

function poly_bezout3(a, b)
    a3, a2, a1, a0 = a
    b3, b2, b1, b0 = b
    m00 = poly_sub(poly_mul(a3, b2), poly_mul(a2, b3))
    m01 = poly_sub(poly_mul(a3, b1), poly_mul(a1, b3))
    m02 = poly_sub(poly_mul(a3, b0), poly_mul(a0, b3))
    m11 = poly_add(poly_sub(poly_mul(a3, b0), poly_mul(a0, b3)), poly_sub(poly_mul(a2, b1), poly_mul(a1, b2)))
    m12 = poly_sub(poly_mul(a2, b0), poly_mul(a0, b2))
    m22 = poly_sub(poly_mul(a1, b0), poly_mul(a0, b1))
    return poly_det3(m00, m01, m02, m11, m12, m22)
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

function poly_det2(a00, a01, a11)
    return poly_sub(poly_mul(a00, a11), poly_mul(a01, a01))
end

function poly_det3(p00, p01, p02, p11, p12, p22)
    t0 = poly_mul(p00, poly_sub(poly_mul(p11, p22), poly_mul(p12, p12)))
    t1 = poly_mul(p01, poly_sub(poly_mul(p01, p22), poly_mul(p12, p02)))
    t2 = poly_mul(p02, poly_sub(poly_mul(p01, p12), poly_mul(p11, p02)))
    return poly_add(poly_sub(t0, t1), t2)
end

function poly_det4(s00, s01, s02, s03, s11, s12, s13, s22, s23, s33)
    c0 = poly_add(
        poly_sub(poly_mul(s11, poly_sub(poly_mul(s22, s33), poly_mul(s23, s23))),
                 poly_mul(s12, poly_sub(poly_mul(s12, s33), poly_mul(s23, s13)))),
        poly_mul(s13, poly_sub(poly_mul(s12, s23), poly_mul(s22, s13))))
    c1 = poly_add(
        poly_sub(poly_mul(s01, poly_sub(poly_mul(s22, s33), poly_mul(s23, s23))),
                 poly_mul(s12, poly_sub(poly_mul(s02, s33), poly_mul(s23, s03)))),
        poly_mul(s13, poly_sub(poly_mul(s02, s23), poly_mul(s22, s03))))
    c2 = poly_add(
        poly_sub(poly_mul(s01, poly_sub(poly_mul(s12, s33), poly_mul(s23, s13))),
                 poly_mul(s11, poly_sub(poly_mul(s02, s33), poly_mul(s23, s03)))),
        poly_mul(s13, poly_sub(poly_mul(s02, s13), poly_mul(s12, s03))))
    c3 = poly_add(
        poly_sub(poly_mul(s01, poly_sub(poly_mul(s12, s23), poly_mul(s22, s13))),
                 poly_mul(s11, poly_sub(poly_mul(s02, s23), poly_mul(s22, s03)))),
        poly_mul(s12, poly_sub(poly_mul(s02, s13), poly_mul(s12, s03))))
    return poly_sub(poly_add(poly_sub(poly_mul(s00, c0), poly_mul(s01, c1)), poly_mul(s02, c2)), poly_mul(s03, c3))
end

function verify_continuum_all(cont::Dict{String, Any})
    t2 = cont["t2_cyclic_gd_continuum"]
    B = parse_q(t2["domain_B"])
    @assert B == Rational{BigInt}(28, 125)
    t2_polys = t2["polynomials"]
    @assert length(t2_polys) == 13

    # End-to-end exact Q[s] symbolic reconstruction of ALL 13 Period-2 GD polynomials from (h0_s, h1_s, t0_s)
    h1_s = poly_trim([parse_q(c) for c in t2["h1_s"]])
    h0_s = poly_trim([parse_q(c) for c in t2["h0_s"]])
    t0_s = poly_trim([parse_q(c) for c in t2["t0_s"]])
    s2 = [R0, R0, R1]
    s4 = [R0, R0, R0, R0, R1]
    q_s = [R0, R0, -R1]
    one_p = [R1]
    two_p = [R2]
    opq = poly_add(one_p, q_s)
    omq = poly_sub(one_p, q_s)
    h0D = Rational{BigInt}(10)
    h1D = Rational{BigInt}(16900)
    h0h1 = poly_mul(h0_s, h1_s)
    h0sq = poly_mul(h0_s, h0_s)
    h1sq = poly_mul(h1_s, h1_s)

    den_h1 = poly_scale(h1D, poly_sub(two_p, poly_mul(opq, h1_s)))
    D_calc = poly_scale(h0D * h1D,
        poly_add(poly_add(poly_sub(poly_mul(poly_mul(q_s, poly_sub(q_s, one_p)), h0h1),
            poly_mul(opq, h0_s)), poly_mul(omq, h1_s)), two_p))
    facC = poly_scale(h0D * h1D,
        poly_add(poly_add(poly_add(poly_mul(s4, h0h1), poly_mul(s2, h0_s)), poly_mul(s2, h1_s)), two_p))
    facB = poly_scale(h0D * h0D * h1D,
        poly_add(poly_add(poly_sub(poly_sub(poly_mul(opq, poly_mul(h0sq, h1_s)), poly_scale(R2, h0sq)),
            poly_scale(R2, poly_mul(opq, h0h1))), poly_scale(Rational{BigInt}(4), h0_s)), poly_scale(R2, h1_s)))
    M_c1 = poly_scale(R2 * h0D * h0D, poly_mul(den_h1, D_calc))
    N_c1 = poly_mul(facC, facB)
    curve = poly_scale(h1D * h1D,
        poly_add(poly_sub(poly_mul(poly_sub(q_s, one_p), h1sq), poly_scale(R2, poly_mul(q_s, h1_s))), two_p))
    omqh0 = poly_scale(h0D, poly_add(one_p, poly_mul(s2, h0_s)))
    lam21_fac = poly_scale(h0D * h1D, poly_sub(poly_add(h1_s, poly_mul(q_s, h0_s)), poly_mul(q_s, h0h1)))
    S11_c = poly_mul(poly_mul(omq, poly_scale(h1D, h1_s)), poly_mul(curve, facC))
    lam01_c = poly_mul(poly_mul(poly_scale(h1D, h1_s), omq), omqh0)
    lam02_c = poly_scale(h1D, omqh0)
    lam20_c = poly_sub(poly_add(lam01_c, lam02_c), D_calc)
    lam21_c = poly_mul(poly_mul(poly_scale(h1D, h1_s), omq), lam21_fac)
    lam12_c = poly_add(poly_mul(den_h1, lam01_c), lam21_c)
    b1_c = poly_sub(N_c1, poly_scale(R2, M_c1))
    om2 = poly_mul(opq, opq)
    om3 = poly_mul(om2, opq)
    t0sq = poly_mul(t0_s, t0_s)
    gd_a0_c = poly_add(poly_scale(Rational{BigInt}(8), poly_mul(om2, M_c1)),
                       poly_scale(Rational{BigInt}(16), poly_mul(s2, poly_mul(M_c1, t0_s))))
    gd_v_c = poly_sub(poly_scale(R2, poly_mul(om3, N_c1)), poly_mul(gd_a0_c, t0sq))
    gd_u_c = poly_add(
        poly_sub(poly_sub(poly_sub(gd_v_c, poly_scale(Rational{BigInt}(8), poly_mul(om2, M_c1))),
            poly_scale(R2, poly_mul(om3, N_c1))), poly_scale(Rational{BigInt}(8), poly_mul(s2, poly_mul(M_c1, t0sq)))),
        poly_scale(R2, poly_mul(gd_a0_c, t0_s)))

    for (pname, exp_p) in [("den_h1_pos", den_h1), ("D_pos", D_calc), ("M_c1_pos", M_c1),
                           ("S11_num", S11_c), ("lam01_num", lam01_c), ("lam02_num", lam02_c),
                           ("lam20_num", lam20_c), ("lam21_num", lam21_c), ("lam12_num", lam12_c),
                           ("branch1_margin", b1_c), ("gd_a0", gd_a0_c),
                           ("gd_u_vanishing_ord2", gd_u_c), ("gd_v", gd_v_c)]
        @assert poly_trim([parse_q(c) for c in t2_polys[pname]["coeffs"]]) == exp_p "t2 reconstruction mismatch: $pname"
    end

    total_polys = 0
    total_leaves = 0
    for (pname, pentry) in t2_polys
        total_leaves += verify_continuum_poly("t2.$pname", pentry, R0, B, pname == "gd_u_vanishing_ord2")
        total_polys += 1
    end

    # --- Part B: Zero-Gap Heavy-Ball on s in (0, 1] (ALL 84 polys reconstructed!) ---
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

        s_u = poly_trim([s_lo, R1])
        s2_u = poly_mul(s_u, s_u)
        q_u = poly_scale(-R1, s2_u)
        omq_u = poly_sub(one_p, q_u)
        opq_u = poly_add(one_p, q_u)
        a_u = poly_trim([parse_q(c) for c in patch["alpha_u"]])
        b_u = poly_trim([parse_q(c) for c in patch["beta_u"]])
        piv_u = poly_trim([parse_q(c) for c in patch["gd_pivot_u"]])
        P_u = [poly_trim([parse_q(c) for c in row]) for row in patch["P_upper_u"]]
        @assert length(P_u) == 6
        P0, P1, P2, P3, P4, P5 = P_u

        l0 = poly_trim([parse_q(c) for c in ppolys["lam0"]["coeffs"]])
        l1 = poly_trim([parse_q(c) for c in ppolys["lam1"]["coeffs"]])
        l2 = poly_trim([parse_q(c) for c in ppolys["lam2"]["coeffs"]])
        l3 = poly_trim([parse_q(c) for c in ppolys["lam3"]["coeffs"]])
        l5 = poly_trim([parse_q(c) for c in ppolys["lam5"]["coeffs"]])
        v0 = poly_trim([parse_q(c) for c in ppolys["v0"]["coeffs"]])
        v1 = poly_trim([parse_q(c) for c in ppolys["v1"]["coeffs"]])
        v2 = poly_trim([parse_q(c) for c in ppolys["v2"]["coeffs"]])
        cf_p = poly_trim([parse_q(c) for c in ppolys["cf"]["coeffs"]])
        omcf_p = poly_trim([parse_q(c) for c in ppolys["one_minus_cf"]["coeffs"]])

        @assert poly_add(cf_p, omcf_p) == one_p
        @assert poly_sub(poly_sub(l0, l1), l5) == cf_p
        @assert poly_sub(poly_sub(poly_add(l1, l2), l0), l3) == poly_sub(omcf_p, cf_p)
        @assert poly_sub(poly_add(l3, l5), l2) == poly_scale(-R1, omcf_p)

        @assert P0 == poly_trim([parse_q(c) for c in ppolys["P_d1"]["coeffs"]])
        @assert poly_det2(P0, P1, P3) == poly_trim([parse_q(c) for c in ppolys["P_d2"]["coeffs"]])
        @assert poly_det3(P0, P1, P2, P3, P4, P5) == poly_trim([parse_q(c) for c in ppolys["P_d3"]["coeffs"]])

        aSq = poly_mul(a_u, a_u)
        bSq = poly_mul(b_u, b_u)
        bp1 = poly_add(b_u, one_p)
        bp1Sq = poly_mul(bp1, bp1)
        two_omq = poly_scale(R2, omq_u)
        s00 = poly_scale(RHALF, poly_add(
            poly_mul(two_omq, poly_mul(poly_sub(one_p, bSq), P0)),
            poly_mul(q_u, poly_add(poly_add(poly_add(l0, l1), poly_mul(bSq, poly_add(l2, l3))), poly_mul(bp1Sq, l5)))))
        s01 = poly_scale(RHALF, poly_add(
            poly_add(poly_add(poly_mul(two_omq, P1), poly_mul(q_u, l0)), l1), poly_mul(bp1, l5)))
        s02 = poly_scale(RHALF, poly_sub(poly_add(poly_add(poly_sub(poly_sub(
            poly_mul(two_omq, poly_add(poly_sub(poly_mul(poly_mul(a_u, b_u), P0), poly_mul(b_u, P1)), P2)),
            l0), poly_mul(q_u, l1)),
            poly_mul(poly_mul(q_u, b_u), poly_mul(poly_sub(one_p, a_u), l2))),
            poly_mul(b_u, poly_mul(poly_sub(one_p, poly_mul(q_u, a_u)), l3))),
            poly_mul(poly_mul(q_u, a_u), poly_mul(bp1, l5))))
        s03 = poly_scale(RHALF, poly_sub(poly_sub(poly_sub(
            poly_scale(-R1, poly_mul(two_omq, poly_mul(b_u, P2))), poly_mul(b_u, l2)),
            poly_mul(poly_mul(q_u, b_u), l3)), poly_mul(q_u, poly_mul(bp1, l5))))
        s11 = poly_scale(RHALF, poly_add(poly_mul(two_omq, poly_sub(P3, v0)), poly_add(poly_add(l0, l1), l5)))
        s12 = poly_scale(RHALF, poly_sub(poly_sub(poly_mul(two_omq, P4), poly_mul(a_u, l5)), poly_add(l0, l1)))
        s13 = poly_scale(-RHALF, l5)
        s22 = poly_scale(RHALF, poly_add(poly_add(poly_add(poly_add(
            poly_mul(two_omq, poly_sub(poly_add(poly_sub(poly_add(poly_scale(-R1, poly_mul(aSq, P0)),
                poly_scale(R2, poly_mul(a_u, P1))), P3), P5), v1)),
            poly_add(l0, l1)),
            poly_mul(poly_add(poly_sub(poly_mul(q_u, aSq), poly_scale(R2, poly_mul(q_u, a_u))), one_p), l2)),
            poly_mul(poly_add(poly_sub(poly_mul(q_u, aSq), poly_scale(R2, a_u)), one_p), l3)),
            poly_mul(poly_mul(q_u, aSq), l5)))
        s23 = poly_scale(RHALF, poly_add(poly_add(poly_add(
            poly_mul(two_omq, poly_sub(poly_mul(a_u, P2), P4)),
            poly_mul(poly_sub(a_u, one_p), l2)),
            poly_mul(poly_sub(poly_mul(q_u, a_u), one_p), l3)),
            poly_mul(poly_mul(q_u, a_u), l5)))
        s33 = poly_scale(RHALF, poly_add(poly_mul(two_omq, poly_sub(poly_scale(-R1, P5), v2)), poly_add(poly_add(l2, l3), l5)))

        @assert s00 == poly_trim([parse_q(c) for c in ppolys["S_d1"]["coeffs"]]) "hb$(idx-1): S_d1 mismatch"
        @assert poly_det2(s00, s01, s11) == poly_trim([parse_q(c) for c in ppolys["S_d2"]["coeffs"]]) "hb$(idx-1): S_d2 mismatch"
        @assert poly_det3(s00, s01, s02, s11, s12, s22) == poly_trim([parse_q(c) for c in ppolys["S_d3"]["coeffs"]]) "hb$(idx-1): S_d3 mismatch"
        @assert poly_det4(s00, s01, s02, s03, s11, s12, s13, s22, s23, s33) == poly_trim([parse_q(c) for c in ppolys["S_d4"]["coeffs"]]) "hb$(idx-1): S_d4 mismatch"

        c1_u = poly_scale(R2, poly_add(poly_add(v0, v1), v2))
        @assert poly_sub(poly_mul(omq_u, c1_u), poly_sub(two_p, q_u)) == poly_trim([parse_q(c) for c in ppolys["branch1_margin"]["coeffs"]])
        piv2 = poly_mul(piv_u, piv_u)
        if patch["gd_mode"] == "t_in_0_1_vanishing_ord2"
            om2_u = poly_mul(opq_u, opq_u)
            om3_u = poly_mul(om2_u, opq_u)
            a0_h = poly_add(poly_scale(Rational{BigInt}(8), om2_u), poly_scale(Rational{BigInt}(16), poly_mul(s2_u, piv_u)))
            v_h = poly_sub(poly_scale(R2, poly_mul(om3_u, c1_u)), poly_mul(a0_h, piv2))
            u_h = poly_add(
                poly_sub(poly_sub(poly_sub(v_h, poly_scale(Rational{BigInt}(8), om2_u)),
                    poly_scale(R2, poly_mul(om3_u, c1_u))), poly_scale(Rational{BigInt}(8), poly_mul(s2_u, piv2))),
                poly_scale(R2, poly_mul(a0_h, piv_u)))
            @assert a0_h == poly_trim([parse_q(c) for c in ppolys["gd_a0"]["coeffs"]])
            @assert u_h == poly_trim([parse_q(c) for c in ppolys["gd_u_vanishing_ord2"]["coeffs"]])
            @assert v_h == poly_trim([parse_q(c) for c in ppolys["gd_v"]["coeffs"]])
        else
            r_h = poly_sub(poly_scale(R2, opq_u), poly_scale(R2, poly_mul(q_u, piv_u)))
            sig_h = poly_add(
                poly_add(poly_scale(-R1, poly_add([Rational{BigInt}(4)], poly_mul(c1_u, opq_u))), poly_mul(q_u, piv2)),
                poly_scale(R2, poly_mul(r_h, piv_u)))
            tau_h = poly_sub(poly_scale(R2, c1_u), poly_mul(r_h, piv2))
            @assert r_h == poly_trim([parse_q(c) for c in ppolys["gd_r"]["coeffs"]])
            @assert sig_h == poly_trim([parse_q(c) for c in ppolys["gd_sig"]["coeffs"]])
            @assert tau_h == poly_trim([parse_q(c) for c in ppolys["gd_tau"]["coeffs"]])
        end

        for (pname, pentry) in ppolys
            total_leaves += verify_continuum_poly("hb$(idx-1).$pname", pentry, R0, u_B, idx == 1 && pname == "gd_u_vanishing_ord2")
            total_polys += 1
        end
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

const CANONICAL_F_P2 = Dict(
    "c3" => [864, -3456, 5040, -2560, -1072, 1888, -832, 128],
    "c2" => [1296, -5328, 9264, -8688, 4204, -76, -1308, 852, -243, 27],
    "c1" => [1152, -4224, 7008, -6976, 4528, -1888, 456, -48],
    "c0" => [256, -1280, 2688, -3072, 2064, -816, 176, -16],
)

const CANONICAL_F_GD_H1 = Dict(
    "c3" => [16, 48, -8, -104, 0, 88, -16, -24, 8],
    "c2" => [-16, -160, 256, -64, -28, 16, -56, 52, -13],
    "c1" => [0, 128, -64, -192, 224, -160, 144, -80, 16],
    "c0" => [0, 0, -256, 768, -832, 384, -64],
)

genus0_q(h1::Rational{BigInt}) = (h1 * h1 - R2) // (h1 * (h1 - R2))

function verify_phase_transition(phase::Dict{String, Any})
    q_L = parse_q(phase["q_L"])
    q_R = parse_q(phase["q_R"])
    @assert q_L == Rational{BigInt}(-50701, 1000000) && q_R == Rational{BigInt}(-507, 10000)
    h_lo = parse_q(phase["h1_inner_lo"])
    h_hi = parse_q(phase["h1_inner_hi"])
    A = BigInt(phase["h1_mono_A"])
    B = BigInt(phase["h1_mono_B"])
    L = BigInt(phase["h1_mono_L"])
    @assert A == 1000 && B == 1001 && L == 700
    lo_m = Rational{BigInt}(A, L)
    hi_m = Rational{BigInt}(B, L)
    @assert lo_m < h_lo < h_hi < hi_m

    q_m_lo = genus0_q(lo_m)
    q_m_hi = genus0_q(hi_m)
    q_i_lo = genus0_q(h_lo)
    q_i_hi = genus0_q(h_hi)
    @assert q_m_hi < q_L < q_i_hi < q_i_lo < q_R < q_m_lo

    ep = phase["endpoint_evals"]
    @assert parse_q(ep["q_at_h1_inner_lo"]) == q_i_lo && parse_q(ep["q_at_h1_inner_hi"]) == q_i_hi

    fp2 = Vector{Vector{Rational{BigInt}}}()
    fgd = Vector{Vector{Rational{BigInt}}}()
    for k in ("c3", "c2", "c1", "c0")
        p2_k = poly_trim([parse_q(c) for c in phase["F_p2_coeffs_in_c"][k]])
        gd_k = poly_trim([parse_q(c) for c in phase["F_gd_h1_coeffs_in_c"][k]])
        @assert p2_k == poly_trim([Rational{BigInt}(c) for c in CANONICAL_F_P2[k]]) "F_p2.$k mismatch"
        @assert gd_k == poly_trim([Rational{BigInt}(c) for c in CANONICAL_F_GD_H1[k]]) "F_gd_h1.$k mismatch"
        push!(fp2, p2_k)
        push!(fgd, gd_k)
    end

    P_cross = poly_trim([parse_q(c) for c in phase["P_cross_coeffs"]])
    dP_cross = poly_trim([parse_q(c) for c in phase["dP_cross_coeffs"]])
    @assert length(P_cross) - 1 == 41 && length(dP_cross) - 1 == 40

    # 1. Exact 3x3 Bezout resultant factorization
    bez = poly_bezout3(fp2, fgd)
    h_m1 = [-R1, R1]
    h_m2 = [-R2, R1]
    h2_m2 = [-R2, R0, R1]
    fac = [Rational{BigInt}(-2048)]
    for _ in 1:2; fac = poly_mul(fac, h_m1); end
    for _ in 1:4; fac = poly_mul(fac, h_m2); end
    fac = poly_mul(fac, h2_m2)
    @assert bez == poly_mul(fac, P_cross) "Bezout 3x3 factorization mismatch"

    # 2. Formal derivative
    @assert dP_cross == poly_deriv(P_cross) "dP_cross != deriv(P_cross)"

    # 3. Opposite endpoint signs
    @assert poly_eval(P_cross, h_lo) < R0 && poly_eval(P_cross, h_hi) > R0 "P_cross sign change failed"
    @assert Int(ep["P_cross_at_h1_inner_lo_sign"]) == -1 && Int(ep["P_cross_at_h1_inner_hi_sign"]) == 1

    # 4. 1-leaf Bernstein positivity of dP_cross on [10/7, 143/100]
    lf = phase["dP_bernstein_leaf"]
    @assert BigInt(lf["A"]) == A && BigInt(lf["B"]) == B && BigInt(lf["L"]) == L
    S_b = parse_q(lf["S"])
    @assert S_b > R0
    bs_rec = [parse_q(x) for x in lf["bs"]]
    bern_calc = bernstein_on_interval(dP_cross, lo_m, hi_m)
    @assert length(bs_rec) == length(bern_calc)
    for j in 1:length(bern_calc)
        @assert bs_rec[j] == S_b * bern_calc[j] "dP Bernstein coeff $j mismatch"
        @assert bs_rec[j] > R0 "dP Bernstein coeff $j non-positive"
    end

    # 5. Shifted Q_shift strict monotonicity
    S_mono = parse_q(phase["Q_shift_S"])
    @assert S_mono > R0
    Q_shift = poly_trim([parse_q(c) for c in phase["Q_shift_coeffs"]])
    @assert poly_comp(Q_shift, [Rational{BigInt}(-A), Rational{BigInt}(L)]) == poly_scale(S_mono, P_cross) "Q_shift identity mismatch"
    tail = R0
    for k in 2:(length(Q_shift) - 1)
        tail += Rational{BigInt}(k) * abs(Q_shift[k + 1])
    end
    @assert Q_shift[2] > tail "Q_shift strict monotonicity failed"

    # 6. Converse common-root identity c*(h1) = N_c(h1)/D_c(h1) + D_c > 0 + c* enclosure
    Nc = poly_trim([parse_q(c) for c in phase["converse_Nc_coeffs"]])
    Dc = poly_trim([parse_q(c) for c in phase["converse_Dc_coeffs"]])
    Qp2 = poly_trim([parse_q(c) for c in phase["converse_Q_p2_coeffs"]])
    Qgd = poly_trim([parse_q(c) for c in phase["converse_Q_gd_coeffs"]])
    @assert length(Nc) == 30 && length(Dc) == 32 && length(Qp2) == 60 && length(Qgd) == 59
    Nc2 = poly_mul(Nc, Nc)
    Nc3 = poly_mul(Nc2, Nc)
    Dc2 = poly_mul(Dc, Dc)
    Dc3 = poly_mul(Dc2, Dc)
    fp2_hom = poly_add(
        poly_add(poly_mul(fp2[1], Nc3), poly_mul(fp2[2], poly_mul(Nc2, Dc))),
        poly_add(poly_mul(fp2[3], poly_mul(Nc, Dc2)), poly_mul(fp2[4], Dc3)),
    )
    @assert fp2_hom == poly_mul(Qp2, P_cross) "converse F_p2 homogeneous division failed"
    fgd_hom = poly_add(
        poly_add(poly_mul(fgd[1], Nc3), poly_mul(fgd[2], poly_mul(Nc2, Dc))),
        poly_add(poly_mul(fgd[3], poly_mul(Nc, Dc2)), poly_mul(fgd[4], Dc3)),
    )
    @assert fgd_hom == poly_mul(Qgd, P_cross) "converse F_gd homogeneous division failed"

    lf_dc = phase["converse_Dc_bernstein_leaf"]
    @assert BigInt(lf_dc["A"]) == A && BigInt(lf_dc["B"]) == B && BigInt(lf_dc["L"]) == L
    S_dc = parse_q(lf_dc["S"])
    @assert S_dc > R0
    bs_dc = [parse_q(x) for x in lf_dc["bs"]]
    bern_dc = bernstein_on_interval(Dc, lo_m, hi_m)
    @assert length(bs_dc) == length(bern_dc)
    for j in 1:length(bern_dc)
        @assert bs_dc[j] == S_dc * bern_dc[j] && bs_dc[j] > R0 "converse D_c Bernstein coeff $j failed"
    end

    cb = phase["converse_cstar_bracket"]
    cA, cB, cL = BigInt(cb["A"]), BigInt(cb["B"]), BigInt(cb["L"])
    @assert cA == 1428768 && cB == 1428769 && cL == 1000000
    @assert parse_q(cb["c_lo"]) == Rational{BigInt}(27753, 10000) && parse_q(cb["c_hi"]) == Rational{BigInt}(27754, 10000)
    t_lo = Rational{BigInt}(cA, cL)
    t_hi = Rational{BigInt}(cB, cL)
    for (key, poly_b) in (
        ("c_lo_bernstein_leaf", poly_sub(poly_scale(Rational{BigInt}(10000), Nc), poly_scale(Rational{BigInt}(27753), Dc))),
        ("c_hi_bernstein_leaf", poly_sub(poly_scale(Rational{BigInt}(27754), Dc), poly_scale(Rational{BigInt}(10000), Nc))),
    )
        lf_b = cb[key]
        @assert BigInt(lf_b["A"]) == cA && BigInt(lf_b["B"]) == cB && BigInt(lf_b["L"]) == cL
        S_v = parse_q(lf_b["S"])
        @assert S_v > R0
        bs_v = [parse_q(x) for x in lf_b["bs"]]
        bern_v = bernstein_on_interval(poly_b, t_lo, t_hi)
        @assert length(bs_v) == length(bern_v)
        for j in 1:length(bern_v)
            @assert bs_v[j] == S_v * bern_v[j] && bs_v[j] > R0 "$key Bernstein coeff $j failed"
        end
    end

    return length(P_cross) - 1, length(bs_rec)
end

function verify_lean_sync(repo_root::String, certs::Vector{Dict{String, Any}}, phase::Dict{String, Any})
    gd_src = read(joinpath(repo_root, "lean", "NonconvexCyclicPEP", "DiscreteGD.lean"), String)
    hb_src = read(joinpath(repo_root, "lean", "NonconvexCyclicPEP", "DiscreteHB.lean"), String)
    g0_src = read(joinpath(repo_root, "lean", "NonconvexCyclicPEP", "Genus0Period2.lean"), String)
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
    p_str = join(phase["P_cross_coeffs"], ", ")
    @assert occursin("def poly_P_cross : List Int := [$p_str]", g0_src) "Lean poly_P_cross mismatch"
    dp_str = join(phase["dP_cross_coeffs"], ", ")
    @assert occursin("def poly_dP_cross : List Int := [$dp_str]", g0_src) "Lean poly_dP_cross mismatch"
    for (jkey, ldef) in (
        ("converse_Nc_coeffs", "poly_phase_Nc"),
        ("converse_Dc_coeffs", "poly_phase_Dc"),
        ("converse_Q_p2_coeffs", "poly_phase_Q_p2"),
        ("converse_Q_gd_coeffs", "poly_phase_Q_gd"),
    )
        s = join(phase[jkey], ", ")
        @assert occursin("def $ldef : List Int := [$s]", g0_src) "Lean $ldef mismatch"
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
    elseif length(ARGS) >= 2 && ARGS[1] == "--single-phase"
        phase = parse_json_file(ARGS[2])
        deg_p, n_bs = verify_phase_transition(phase)
        println("OK single phase-transition: deg=$deg_p, $n_bs Bernstein > 0")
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
        (f == "continuum_certificates.json" || f == "phase_transition_certificate.json") && continue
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
    phase = parse_json_file(joinpath(data_dir, "phase_transition_certificate.json"))
    deg_p, n_bs = verify_phase_transition(phase)
    verify_lean_sync(repo_root, certs, phase)

    println("PASS [Julia Rational{BigInt} Chain 3]: Discrete ($n_gd GD + $n_hb HB = 22/22, $n_direct/14 direct-init) | Continuum ($n_polys/97 polys, $n_leaves/100 Bernstein leaves, 0-gap) | Phase-transition (deg $deg_p, $n_bs dP + converse Dc/c* Bernstein > 0) | Cubic sep OK | Lean sync OK")
    flush(stdout)
end

main()
