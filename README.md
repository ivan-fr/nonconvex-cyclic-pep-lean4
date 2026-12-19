# NonconvexCyclicPEP (`v1.2.1`)

**Pure-Kernel Lean 4.37.0 Formalization & Four-Chain Zero-Float Verification of Periodic Cyclic Stepsizes, Hypoconvex Phase Transitions, and Zero-Gap Heavy-Ball Dominance on $(\mu, L)$-Smooth Nonconvex Functions**

- **Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465), `b.ivan.fr@gmail.com`)
- **Paper:** [`paper/Nonconvex_Cyclic_PEP_Lean4.pdf`](paper/Nonconvex_Cyclic_PEP_Lean4.pdf) ([LaTeX source](paper/Nonconvex_Cyclic_PEP_Lean4.tex), 3 vector figures)
- **Lean Toolchain:** `leanprover/lean4:v4.37.0` (**zero Mathlib**, **zero external dependencies**, builds in `< 40s`)

---

## Machine-Checked Pure-Kernel Theorems (Lean 4.37.0, 1,011 Declarations / 359 Audited Theorems)

All results below are proved end-to-end inside pure-kernel Lean 4.37.0 (zero Mathlib, axioms strictly in `{propext, Classical.choice, Quot.sound}`), with **strictly bounded finite-horizon hypotheses on `0..N`** (`SmoothHypoconvexInterpUpTo`, `DescentLBUpTo`, finite-horizon recurrences, and `hgmin` — zero infinite-trajectory quantifiers anywhere in `lean/`) and explicit **`finMin` trajectory guarantees** connecting explicit algorithm parameters to concrete bounds on $\min_{0 \le k \le N} \|\nabla f(x_k)\|^2$:

1. **Exact Finite-Horizon GD Upper-Envelope Comparison (`SmoothClass.lean`, `Main.lean`):**
   - Formalizes the exact finite-horizon counterexample $f(x) = x^2/2$ ($q = -1$, $h = 19/10$, $N = 1$, $x_0 = 1$) giving $100/81 < 1 + c_{\mathrm{GD}}(-1, 19/10) = 13705/10000$, plus the $h \ge 2$ failure to decrease on $f(x) = x^2/2$.
   - Aligns with Rotaru–Glineur–Patrinos (2026, Thm 2.4 & Prop 2.15): $1 + N c_{\mathrm{GD}}(q, h)$ is an exact **upper envelope** on the worst-case constant-GD denominator $D_N^{\mathrm{GD}}(q, h)$ for $0 < h < 2$ (tight for $0 < h \le 1$, strictly larger on $1 < h < 2$). Therefore, beating $1 + N c_{\mathrm{GD}}(q, h)$ strictly beats $D_N^{\mathrm{GD}}(q, h)$ at finite $N$.

2. **Exact Genus-0 Period-2 Curve, Cubic Separation & Bidirectional Phase-Transition Crossing ($\exists!$ with Attained Global-Maxima Equality) (`Genus0Period2.lean`, `Main.lean`):**
   - For period-2 cyclic GD ($T=2$) on $\mathcal{F}_{q, 1}$ ($q = \mu/L \le 0$), the $3 \times 3$ periodic Lyapunov Gram matrix collapses identically to rank $0$ ($S = \mathrm{diag}(0, S_{11}, 0) \equiv 0$) on the genus-0 rational curve $(1-q)h_1^2 + 2qh_1 - 2 = 0$.
   - Smooth-convex limit: $c_1^{(2),\star}(0) = 2 + 2\sqrt{2} > 48284/10000 > 4$ (`+20.71%`).
   - Exact cubic number-field separation at $q = -1/20$ ($h_1^\star = 10/7$): unique roots of `27 t^3 + 333 t^2 - 3960 t + 6736 = 0` and `19 u^3 + 301 u^2 - 1520 u + 1600 = 0` strictly separated across `27825/10000`.
   - Complete **bidirectional** algebraic phase-transition crossing bridge: $3\times 3$ Bézout resultant between minimal cubics $F_{P2}(h_1, c)$ and $F_{\mathrm{GD}}(q(h_1), c)$ factors cleanly into the degree-41 crossing polynomial $P_{\mathrm{cross}}(h_1)$, whose derivative $P'_{\mathrm{cross}}(h_1) > 0$ on $[10/7, 143/100]$ is certified by a single rational Bernstein leaf; shifted-polynomial strict monotonicity proves uniqueness over every ordered field, and an explicit `IVTProperty` structure hypothesis (zero custom axioms) yields $\exists!\, q_{\mathrm{crit}}^{(2)} \in (-0.050701, -0.050700)$. **Pure-kernel converse (`phase_crossing_converse_common_root`, `phase_transition_converse_global_maxima_eq`, `main_period2_phase_transition_converse_maxima_eq`):** every root $h_1^\star \in [10/7, 143/100]$ of $P_{\mathrm{cross}}(h_1^\star) = 0$ satisfies $D_c(h_1^\star) > 0$ (1-leaf Bernstein), produces the exact rational common root $c^\star = N_c(h_1^\star)/D_c(h_1^\star)$ of both minimal cubics, and recovers strictly admissible stepsizes $h_0^\star \in (2.157, 2.158)$ and $h_{\mathrm{GD}}^\star \in (1.639, 1.640)$ attaining the **exact equality of unique strict global maxima** $c_1^{(2)}(h_0^\star, h_1^\star; q(h_1^\star)) = c^\star = c_{\mathrm{GD}}(q(h_1^\star), h_{\mathrm{GD}}^\star)$, independently verified across all 4 chains via `data/phase_transition_certificate.json`.

3. **Continuum Theorem I — End-to-End Period-2 Cyclic GD Trajectory Dominance on ALL $q \in [-0.050176, 0)$ (`ContinuumPeriod2GD.lean`, `Main.lean`):**
   - All **13/13** exact univariate polynomials are **kernel-reconstructed directly** from $(h_0(s), h_1(s), t_0(s))$ and certified via exact rational Bernstein bases + order-2 Regime-1 blow-up on $(0, 7/4000] \cup [7/4000, 28/125]$, proving concrete trajectory stationarity bounds with strict slope dominance over every admissible constant-stepsize GD $h \in (0, 2/(1+q))$ for all $q \in [-0.050176, 0)$ (leaving a disclosed $5.25 \times 10^{-4}$ micro-gap to $q_{\mathrm{crit}}^{(2)}$).

4. **Continuum Theorem II — Zero-Gap End-to-End Heavy-Ball Trajectory Dominance on ALL $q \in [-1, 0)$ (`ContinuumHeavyBall.lean`, `Main.lean`):**
   - All **84/84** exact univariate polynomials (including all $4\times 4$ Sylvester minors $S_{d1}, \dots, S_{d4}$ of $S_{\mathrm{step}}$ and $3\times 3$ minors $P_{d1}, P_{d2}, P_{d3}$ of $P$) are **kernel-reconstructed directly** from $(\alpha(u), \beta(u), P(u), \lambda(u), v(u), h_{\mathrm{piv}}(u))$ across four abutting patches $(0, 1/7] \cup [1/7, 1/3] \cup [1/3, 7/10] \cup [7/10, 1]$, proving concrete Heavy-Ball trajectory dominance over optimal constant-stepsize GD for **every** $q \in [-1, 0)$ with **zero gap**.

5. **All 22/22 Discrete Periodic & Multi-Block SOS Certificates — Aligned & All-Integer Horizons (`DiscreteEngine.lean`, `DiscreteGD.lean`, `DiscreteHB.lean`, `Main.lean`):**
   - **6 Periodic GD** ($T=2,3,4$ at $q \in \{-1/20, -1/50, -1/100\}$), **5 Multi-Block Constant HB** ($2$- and $3$-block ablations), and **11 Periodic HB** ($T=2,3$ across $q \in \{-1, -1/2, -1/4, -1/10, -1/20, -1/100\}$, up to `+28.55%` slope gain), each with an end-to-end trajectory theorem.
   - **All 14/14 Direct-$S_{\mathrm{init}}$ Finite-Horizon Crossovers** (strict zero-weight-slack $w_0^{\mathrm{eff}}, w_1^{\mathrm{eff}} \ge 0$) proved for **BOTH**:
     - **Aligned horizons ($N = MT + 1 \ge N_0^{\mathrm{al}}$):** e.g., $T=3$ Periodic HB achieves $N_0^{\mathrm{al}} = 307, 94, 40, 19, 13$ across $q \in \{-1, -1/2, -1/4, -1/10, -1/20\}$ (`2.5x–6.2x` reduction vs. 1-step constant HB).
     - **Unconditional all-integer horizons ($\forall N \in \mathbb{N},\, N \ge N_0^{\mathrm{all}}$, all residue classes mod $T$):** e.g., $T=2$ achieves $N_0^{\mathrm{all}} = 2757, 456, 134, 48, 28$ and $T=3$ achieves $N_0^{\mathrm{all}} = 4972, 765, 209, 66, 37$ with zero residue gaps.
     - **Exact `q = -1` Periodic HB vs. Constant HB Comparison (`main_hb_q_m1_all_integer_comparison`):** Periodic HB ($T=3$) beats 2-block constant HB in asymptotic slope $c_1$ across all regimes and on aligned horizons for all $N \ge 14$ at $q = -1$; on the coarse drop-remainder all-integer lower envelopes, the larger $-(T-1)c_1$ penalty (`-2c_1` vs. `-c_1`) lets 2-block constant HB retain a slightly larger guaranteed denominator on intermediate horizons (e.g. `7,660.38` vs. `7,658.98` at $N = 4{,}974$), before $T=3$ periodic HB overtakes it for all $N \ge 54{,}546$.

---

## Numerical / Primal-SDP Observations (Not Machine-Checked Universal Impossibility)

Clearly separated from the machine-checked theorems above, primal-SDP searches and finite-horizon numerical experiments provide the following empirical observations (not universally proved in Lean):
- For $q \le q_{\mathrm{crit}}^{(2)} \approx -0.05070064$, primal-SDP searches over memoryless periodic cyclic GD schedules ($T = 2, 3, 4$) and uncalibrated convex Silver prefixes (e.g., $h_k \in \{1+\sqrt{2}, 2\}$) do not beat optimal constant-stepsize GD; proving universal impossibility across all finite periods $T \ge 2$ and arbitrary non-quadratic PEP instances remains an open problem.
- Warmup crossover estimates $N_0^*$ for the 8 steady-state periodic certificates in Table 2 of the paper are numerical estimates; only their asymptotic trajectories and $c_1 > c_{\mathrm{GD}}^\star(q)$ are formally certified in Lean.

---

## Four Independent Zero-Float Verification Chains

| Chain | Implementation | Scope Verified | Command |
| :--- | :--- | :--- | :--- |
| **1. Lean 4.37.0** | `lean/NonconvexCyclicPEP/` (11 files, 1,011 theorems/lemmas, 0 Mathlib) | Strictly finite-horizon (`SmoothHypoconvexInterpUpTo`, `DescentLBUpTo`, `finMin`) trajectory theorems, 97-poly kernel reconstruction, bidirectional degree-41 Bézout crossing + converse global-maxima equality + `IVTProperty` $\exists!$, exact `q = -1` HB comparison, cubic sep, 22/22 discrete certs ($N_0^{\mathrm{al}}$ & $N_0^{\mathrm{all}}$), 359 `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}` | `cd lean && lake build && lake env lean NonconvexCyclicPEP/Audit.lean` |
| **2. Strict ISO C99** | `c99/verify_cyclic_pep.c` (`-std=c99 -O2 -Wall -Wextra -Werror -fsanitize=undefined`, 0 floats) | Base-$2^{30}$ BigInt/BigRat: 22/22 discrete certs ($LDL^\top$, $N_0^{\mathrm{al}}$, $N_0^{\mathrm{all}}$), full $\mathbb{Q}[s]/\mathbb{Q}[u]$ reconstruction of 97/97 continuum polys (100 Bernstein leaves), bidirectional degree-41 phase-transition cert (Bézout + 1-leaf Bernstein $P'_{\mathrm{cross}}, D_c, c^\star > 0$ + converse homogeneous divisions + $Q_{\mathrm{shift}}$), cubic sep | `cc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=undefined c99/verify_cyclic_pep.c -o /tmp/verify_cyclic_pep && /tmp/verify_cyclic_pep data` |
| **3. Julia Base** | `julia/verify_cyclic_pep.jl` (stdlib `Rational{BigInt}`, 0 packages, 0 floats) | 22/22 discrete certs ($N_0^{\mathrm{al}}$, $N_0^{\mathrm{all}}$), full $\mathbb{Q}[s]/\mathbb{Q}[u]$ reconstruction of 97/97 continuum polys, bidirectional degree-41 phase-transition cert, cubic sep, Lean sync | `julia --startup-file=no julia/verify_cyclic_pep.jl data` |
| **4. Python AST Zero-Float** | `python/verify_cyclic_pep.py` & `test_negative_verifiers.py` (0 floats, 0 `/`, 0 `float()`) | Self-AST audit, `data/SHA256SUMS.txt` 24-file bijection, 22/22 discrete, 97/97 reconstructed continuum polys, bidirectional degree-41 phase-transition cert, exact Lean coeff + zero-unbounded-trajectory sync (`--check-lean`), `--check-paper`, + **61/61 negative tamper suite** (incl. forward + converse phase-transition tampers, recomputed-SHA256 $\alpha = -100$ across all 3 chains, + Lean coeff tamper) | `python3 python/verify_cyclic_pep.py --check-lean --check-paper && python3 python/test_negative_verifiers.py --chains python,c99,julia --c99-bin /tmp/verify_cyclic_pep` |

---

## Repository Layout

```text
├── data/                     # 22 discrete JSON certs + continuum_certificates.json + phase_transition_certificate.json + SHA256SUMS.txt
├── lean/                     # Pure-kernel Lean 4.37.0 library (zero Mathlib, 11 modules, 1,011 theorems/lemmas, 359 audited)
├── c99/                      # Strict ISO C99 zero-float arbitrary-precision verifier (continuum + bidirectional phase-transition)
├── julia/                    # Pure-stdlib Julia Rational{BigInt} verifier (continuum + bidirectional phase-transition)
├── python/                   # AST-audited zero-float Python verifier & 61/61 negative tamper suite
├── paper/                    # Publication-grade LaTeX manuscript, 3 vector PDF figures, and compiled PDF
├── .github/workflows/ci.yml  # 5-job GitHub Actions CI (Lean, C99, Julia, Python, LaTeX)
├── CITATION.cff
└── LICENSE                   # MIT License
```

## License

Released under the [MIT License](LICENSE).
