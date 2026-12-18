# NonconvexCyclicPEP (`v1.0.0`)

**Pure-Kernel Lean 4.37.0 Formalization & Four-Chain Zero-Float Verification of Periodic Cyclic Stepsizes, Hypoconvex Phase Transitions, and Zero-Gap Heavy-Ball Dominance on $(\mu, L)$-Smooth Nonconvex Functions**

- **Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465), `b.ivan.fr@gmail.com`)
- **Paper:** [`paper/Nonconvex_Cyclic_PEP_Lean4.pdf`](paper/Nonconvex_Cyclic_PEP_Lean4.pdf) ([LaTeX source](paper/Nonconvex_Cyclic_PEP_Lean4.tex), 10 pages, 3 vector figures)
- **Lean Toolchain:** `leanprover/lean4:v4.37.0` (**zero Mathlib**, **zero external dependencies**, builds in `< 10s`)

---

## Main Mathematical Results (100% Machine-Checked)

1. **Exact Genus-0 Period-2 Curve & Cubic Number-Field Separation (`NonconvexCyclicPEP/Genus0Period2.lean`):**
   - For period-2 cyclic Gradient Descent ($T=2$) on $\mathcal{F}_{\mu, L}$ ($L=1$, $q=\mu/L \le 0$), the $3 \times 3$ periodic Lyapunov Gram matrix collapses identically to rank~$0$ ($S = \mathrm{diag}(0, S_{11}, 0) \equiv 0$) on the genus-0 rational curve $(1-q)h_1^2 + 2qh_1 - 2 = 0$.
   - Smooth-convex limit: $c_1^{(2),\star}(0) = 2 + 2\sqrt{2} > 48284/10000 > 4$ (`+20.71%`).
   - Exact cubic number-field separation at $q = -1/20$ ($h_1^\star = 10/7$): unique roots of `27 t^3 + 333 t^2 - 3960 t + 6736 = 0` and `19 u^3 + 301 u^2 - 1520 u + 1600 = 0` strictly separated across `27825/10000`.
   - Sharp first-order phase transition at $q_{\mathrm{crit}}^{(2)} \approx -0.05070064$: for $q \le q_{\mathrm{crit}}^{(2)}$, memoryless cyclic GD ($T=2,3,4$) and uncalibrated convex Silver prefixes fail to beat optimal constant-stepsize GD.

2. **Continuum Theorem I — Period-2 Cyclic GD on ALL $q \in [-0.050176, 0)$ (`NonconvexCyclicPEP/ContinuumPeriod2GD.lean`):**
   - All **13/13** exact univariate polynomials certified (12 single-leaf exact rational Bernstein certificates + 1 degree-24 order-2 vanishing-margin two-regime certificate on $(0, 7/4000] \cup [7/4000, 28/125]$), proving Period-2 Cyclic GD strictly beats every admissible constant-stepsize GD $h \in (0, 2/(1+q))$ for every $q \in [-0.050176, 0)$.

3. **Continuum Theorem II — Zero-Gap Heavy-Ball Dominance on ALL $q \in [-1, 0)$ (`NonconvexCyclicPEP/ContinuumHeavyBall.lean`):**
   - All **84/84** exact univariate polynomials certified across four abutting patches $(0, 1/7] \cup [1/7, 1/3] \cup [1/3, 7/10] \cup [7/10, 1]$ (including fixed $(\alpha,\beta) = (19/10, 4/25)$ on Patch 0 via order-2 asymptotic blow-up), proving Heavy-Ball strictly beats optimal constant-stepsize GD for **every** $q \in [-1, 0)$ with **zero gap**.

4. **All 22/22 Discrete Periodic & Multi-Block SOS Certificates (`NonconvexCyclicPEP/DiscreteGD.lean`, `DiscreteHB.lean`):**
   - **6 Periodic GD certificates** ($T=2,3,4$ across $q \in \{-1/20, -1/50, -1/100\}$).
   - **5 Multi-Block Constant HB ablations** ($2$-block & $3$-block).
   - **11 Periodic Heavy-Ball certificates** ($T=2,3$ across $q \in \{-1, -1/2, -1/4, -1/10, -1/20, -1/100\}$, up to `+28.55%` slope gain over optimal constant GD).
   - **14/14 Direct-$S_{\mathrm{init}}$ Finite-Horizon Crossovers** with strict zero-weight-slack ($w_0^{\mathrm{eff}}, w_1^{\mathrm{eff}} \ge 0$), slashing exact crossovers $N_0$ by $2.6\times$–$6.2\times$ (`307, 92, 39, 18, 13`).

---

## Four Independent Zero-Float Verification Chains

| Chain | Implementation | Scope Verified | Command |
| :--- | :--- | :--- | :--- |
| **1. Lean 4.37.0** | `lean/NonconvexCyclicPEP/` (11 files, 631 theorems/lemmas, 0 Mathlib) | All continuum theorems, Genus-0 curve, cubic separation, all 22/22 discrete certs, 161 `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}` | `cd lean && lake build && lake env lean NonconvexCyclicPEP/Audit.lean` |
| **2. Strict ISO C99** | `c99/verify_cyclic_pep.c` (`-std=c99 -O2 -Wall -Wextra -Werror`, 0 external libs, 0 floats) | Base-$2^{30}$ BigInt/BigRat: 22/22 discrete certs (pivoted $LDL^\top$), 97/97 continuum polys (100 Bernstein leaves, 0-gap), cubic separation (`0.44s`) | `cc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_cyclic_pep.c -o /tmp/verify_cyclic_pep && /tmp/verify_cyclic_pep data` |
| **3. Julia Base** | `julia/verify_cyclic_pep.jl` (stdlib `Rational{BigInt}`, 0 packages, 0 floats) | 22/22 discrete certs, 97/97 continuum polys, cubic separation, Lean constant sync | `julia --startup-file=no julia/verify_cyclic_pep.jl data` |
| **4. Python AST Zero-Float** | `python/verify_cyclic_pep.py` & `test_negative_verifiers.py` (0 floats, 0 `/`, 0 `float()`) | Self-AST audit, `data/SHA256SUMS.txt` 23-file bijection, 22/22 discrete, 97/97 continuum, Lean↔JSON sync, `--check-paper`, + **30/30 negative tamper suite** | `python3 python/verify_cyclic_pep.py --check-lean --check-paper && python3 python/test_negative_verifiers.py --chains python,c99,julia` |

---

## Repository Layout

```text
├── data/                     # 22 exact-rational discrete JSON certs + continuum_certificates.json + SHA256SUMS.txt
├── lean/                     # Pure-kernel Lean 4.37.0 library (zero Mathlib, 11 modules, 631 theorems/lemmas)
├── c99/                      # Strict ISO C99 zero-float arbitrary-precision verifier
├── julia/                    # Pure-stdlib Julia Rational{BigInt} verifier
├── python/                   # AST-audited zero-float Python verifier & 30/30 negative tamper suite
├── paper/                    # Publication-grade LaTeX manuscript, 3 vector PDF figures, and compiled PDF
├── .github/workflows/ci.yml  # 5-job GitHub Actions CI (Lean, C99, Julia, Python, LaTeX)
├── CITATION.cff
└── LICENSE                   # MIT License
```

## License

Released under the [MIT License](LICENSE).
