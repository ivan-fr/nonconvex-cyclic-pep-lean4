import NonconvexCyclicPEP.ExactField
import NonconvexCyclicPEP.SmoothClass
import NonconvexCyclicPEP.Genus0Period2
import NonconvexCyclicPEP.ContinuumPeriod2GD
import NonconvexCyclicPEP.ContinuumHeavyBall
import NonconvexCyclicPEP.DiscreteEngine
import NonconvexCyclicPEP.DiscreteGD
import NonconvexCyclicPEP.DiscreteHB

/-!
# Master Synthesis Theorems for `NonconvexCyclicPEP` (v1.2.0)

Unifies all formal results in pure-kernel Lean 4.37.0 (zero Mathlib, zero `native_decide`,
zero `sorry`, zero custom axioms):
1. **Exact Genus-0 Period-2 Curve, Cubic Number-Field Separation, Certified Phase-Transition
   Enclosure, & Exact Crossing Uniqueness / `IVTProperty` `∃!`** (`Genus0Period2`:
   `q_crit^(2) ∈ (-50701/1000000, -507/10000)` via Bézout elimination `P_cross(h1)`, 1-leaf
   Bernstein `P_cross' > 0`, pure-algebraic strict monotonicity, and `∃!` under `IVTProperty K`).
2. **Exact Finite-Horizon GD Counterexample & Divergence Threshold** (`SmoothClass`:
   `f(x) = x²/2` at `q = -1, h = 19/10, N = 1` violates `1 + N c_GD` from below, proving the
   piecewise linear envelope `1 + N c_GD*(q)` is an upper envelope on finite-horizon GD!).
3. **End-to-End Bounded-Horizon & `finMin` Continuum Theorem I**: Period-2 Cyclic GD strictly beats
   optimal constant-stepsize GD AND yields concrete finite-horizon (`k ≤ 2*M`) & explicit `finMin`
   stationarity trajectory bounds for EVERY `q ∈ [-0.050176, 0)` (all 13/13 polynomials + `p_num`
   kernel-reconstructed from `(h0(s), h1(s), t0(s))`).
4. **End-to-End Bounded-Horizon & `finMin` Continuum Theorem II**: Heavy-Ball strictly beats optimal
   constant-stepsize GD AND yields concrete finite-horizon (`k ≤ M + 1`) & explicit `finMin`
   stationarity trajectory bounds for EVERY `q ∈ [-1, 0)` with ZERO GAP via 4 abutting patches
   `(0, 1/7] ∪ [1/7, 1/3] ∪ [1/3, 7/10] ∪ [7/10, 1]` (all 84/84 polynomials including all 4×4
   `S_sc` leading minors kernel-reconstructed from `(α(u), β(u), P(u), λ(u), v(u))`).
5. **All 22/22 Discrete Periodic & Multi-Block Bounded-Horizon & Explicit `finMin` Trajectory &
   Crossover Certificates**:
   - 6 Periodic GD bounded-horizon (`k ≤ M_blk*T`) & explicit `finMin` trajectory + slope dominance theorems (`T = 2, 3, 4`).
   - 16 Heavy-Ball steady-state bounded-horizon (`k ≤ M_blk*T + 1`) & explicit `finMin` trajectory + slope dominance theorems.
   - 14 Direct-Init Heavy-Ball certificates with BOTH aligned (`N = MT+1 ≥ N0_aligned`, `k ≤ MT+1`) AND
     unconditional all-integer (`∀ N ∈ ℕ, N ≥ N0_all`, `k ≤ N`, all residue classes mod `T`) concrete
     bounded-horizon & explicit `finMin` trajectory bounds and finite-horizon crossovers!
-/

namespace NonconvexCyclicPEP.Main

open NonconvexCyclicPEP
open NonconvexCyclicPEP.DiscreteGD
open NonconvexCyclicPEP.DiscreteHB

/-- **Master Theorem 1 (Genus-0 Period-2 Curve, Convex Limit, & Cubic Field Separation at `q = -1/20`)**:
    (a) On the convex limit `q = 0`, the optimal period-2 slope satisfies `2 + 2√2 > 48284/10000 > 4`.
    (b) At `q = -1/20` (`h1* = 10/7`), both cubics have unique isolated roots on `[21638/10000, 21639/10000]`
        and `[16415/10000, 16416/10000]` respectively, strictly separated by `27825/10000`. -/
theorem main_genus0_period2_and_cubic_separation {K : Type u} [OrderedField K]
    {r t : K} (hr_pos : 0 < r) (hr_sq : r * r = twoK K)
    (ht_lo : ofNat K 21638 / ofNat K 10000 ≤ t)
    (ht_hi : t ≤ ofNat K 21639 / ofNat K 10000) :
    (ofNat K 48284 / ofNat K 10000 < twoK K + twoK K * r ∧
     ofNat K 4 < twoK K + twoK K * r) ∧
    (∀ h : K, 0 < h → (1 + -(1 / ofNat K 20)) * h < twoK K →
      gdOptSlope (-(1 / ofNat K 20)) h < ofNat K 27825 / ofNat K 10000 ∧
      ofNat K 27825 / ofNat K 10000 <
        (ofNat K 10 - ofNat K 3 * t) * (ofNat K 3 * t + ofNat K 4) * (ofNat K 3 * t + ofNat K 116) /
        (ofNat K 882 * (ofNat K 4 - t))) :=
  ⟨(period2_convex_limit_exact hr_pos hr_sq).2,
   fun _ hh0 hh_dom => q_m1_20_cubic_field_separation ht_lo ht_hi hh0 hh_dom⟩

/-- **Master Theorem 2 (Continuum Theorem I — Period-2 Cyclic GD on `q ∈ [-0.050176, 0)`)**:
    For EVERY `[OrderedField K]` and EVERY `s ∈ (0, 28/125]` (covering `q = -s^2 ∈ [-0.050176, 0)`),
    the explicit rational-in-`s` Period-2 Cyclic GD schedule is strictly PSD-certified and strictly
    beats EVERY admissible constant-stepsize GD `h ∈ (0, 2/(1 - s^2))`. -/
theorem main_continuum_period2_gd {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hs1 : s ≤ ofInt K 28 / ofInt K 125) :
    ∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K →
      gdOptSlope (-(s * s)) h < ContinuumPeriod2GD.c1Eval s :=
  (ContinuumPeriod2GD.continuum_period2_cyclic_gd_beats_gd hs0 hs1).2.2.2.2.2.2.2.2.2

/-- **Master Theorem 3 (Continuum Theorem II — Zero-Gap Heavy-Ball Dominance on `q ∈ [-1, 0)`)**:
    For EVERY `[OrderedField K]` and EVERY `s ∈ (0, 1]` (covering EVERY `q = -s^2 ∈ [-1, 0)` with
    ZERO GAP), there exist explicit Heavy-Ball parameters `(α, β)` and a certified slope `c1`
    strictly beating EVERY admissible constant-stepsize GD `h ∈ (0, 2/(1 - s^2))`. -/
theorem main_continuum_heavy_ball_zero_gap {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (α β c1 : K),
      (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1) ∧
      (α = ContinuumHeavyBall.Patch0.alphaEval s ∧ β = ContinuumHeavyBall.Patch0.betaEval s ∧ c1 = ContinuumHeavyBall.Patch0.c1Eval s ∨
       α = ContinuumHeavyBall.Patch1.alphaEval (s - ofInt K 1 / ofInt K 7) ∧ β = ContinuumHeavyBall.Patch1.betaEval (s - ofInt K 1 / ofInt K 7) ∧ c1 = ContinuumHeavyBall.Patch1.c1Eval (s - ofInt K 1 / ofInt K 7) ∨
       α = ContinuumHeavyBall.Patch2.alphaEval (s - ofInt K 1 / ofInt K 3) ∧ β = ContinuumHeavyBall.Patch2.betaEval (s - ofInt K 1 / ofInt K 3) ∧ c1 = ContinuumHeavyBall.Patch2.c1Eval (s - ofInt K 1 / ofInt K 3) ∨
       α = ContinuumHeavyBall.Patch3.alphaEval (s - ofInt K 7 / ofInt K 10) ∧ β = ContinuumHeavyBall.Patch3.betaEval (s - ofInt K 7 / ofInt K 10) ∧ c1 = ContinuumHeavyBall.Patch3.c1Eval (s - ofInt K 7 / ofInt K 10)) :=
  ContinuumHeavyBall.continuum_all_q_heavy_ball_beats_gd hs0 hs1

/-- **Master Theorem 4 (All 6/6 Discrete Periodic GD Certificates — Exact Assembly, PSD, & Strict GD Dominance)**. -/
theorem main_all_6_periodic_gd_certified {K : Type u} [OrderedField K] :
    (∀ h : K, 0 < h → (1 + cyclic_gd_T2_q_m1_100.q.toField K) * h < twoK K → gdOptSlope (cyclic_gd_T2_q_m1_100.q.toField K) h < cyclic_gd_T2_q_m1_100.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + cyclic_gd_T2_q_m1_20.q.toField K) * h < twoK K → gdOptSlope (cyclic_gd_T2_q_m1_20.q.toField K) h < cyclic_gd_T2_q_m1_20.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + cyclic_gd_T2_q_m1_50.q.toField K) * h < twoK K → gdOptSlope (cyclic_gd_T2_q_m1_50.q.toField K) h < cyclic_gd_T2_q_m1_50.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + cyclic_gd_T3_q_m1_100.q.toField K) * h < twoK K → gdOptSlope (cyclic_gd_T3_q_m1_100.q.toField K) h < cyclic_gd_T3_q_m1_100.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + cyclic_gd_T3_q_m1_50.q.toField K) * h < twoK K → gdOptSlope (cyclic_gd_T3_q_m1_50.q.toField K) h < cyclic_gd_T3_q_m1_50.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + cyclic_gd_T4_q_m1_100.q.toField K) * h < twoK K → gdOptSlope (cyclic_gd_T4_q_m1_100.q.toField K) h < cyclic_gd_T4_q_m1_100.c1.toField K) :=
  ⟨cyclic_gd_T2_q_m1_100.slope_beats_all_gd,
   cyclic_gd_T2_q_m1_20.slope_beats_all_gd,
   cyclic_gd_T2_q_m1_50.slope_beats_all_gd,
   cyclic_gd_T3_q_m1_100.slope_beats_all_gd,
   cyclic_gd_T3_q_m1_50.slope_beats_all_gd,
   cyclic_gd_T4_q_m1_100.slope_beats_all_gd⟩

/-- **Master Theorem 5 (All 16/16 Discrete Heavy-Ball Certificates — Strict Asymptotic GD Dominance)**. -/
theorem main_all_16_heavy_ball_certified {K : Type u} [OrderedField K] :
    (∀ h : K, 0 < h → (1 + const_hb_2block_q_m1.q.toField K) * h < twoK K → gdOptSlope (const_hb_2block_q_m1.q.toField K) h < const_hb_2block_q_m1.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_10.q.toField K) * h < twoK K → gdOptSlope (const_hb_2block_q_m1_10.q.toField K) h < const_hb_2block_q_m1_10.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_2.q.toField K) * h < twoK K → gdOptSlope (const_hb_2block_q_m1_2.q.toField K) h < const_hb_2block_q_m1_2.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_4.q.toField K) * h < twoK K → gdOptSlope (const_hb_2block_q_m1_4.q.toField K) h < const_hb_2block_q_m1_4.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + const_hb_3block_q_m1.q.toField K) * h < twoK K → gdOptSlope (const_hb_3block_q_m1.q.toField K) h < const_hb_3block_q_m1.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_10.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T2_q_m1_10.q.toField K) h < periodic_hb_T2_q_m1_10.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_100.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T2_q_m1_100.q.toField K) h < periodic_hb_T2_q_m1_100.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_2.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T2_q_m1_2.q.toField K) h < periodic_hb_T2_q_m1_2.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_20.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T2_q_m1_20.q.toField K) h < periodic_hb_T2_q_m1_20.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_4.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T2_q_m1_4.q.toField K) h < periodic_hb_T2_q_m1_4.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T3_q_m1.q.toField K) h < periodic_hb_T3_q_m1.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_10.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T3_q_m1_10.q.toField K) h < periodic_hb_T3_q_m1_10.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_100.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T3_q_m1_100.q.toField K) h < periodic_hb_T3_q_m1_100.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_2.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T3_q_m1_2.q.toField K) h < periodic_hb_T3_q_m1_2.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_20.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T3_q_m1_20.q.toField K) h < periodic_hb_T3_q_m1_20.c1.toField K) ∧
    (∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_4.q.toField K) * h < twoK K → gdOptSlope (periodic_hb_T3_q_m1_4.q.toField K) h < periodic_hb_T3_q_m1_4.c1.toField K) :=
  ⟨const_hb_2block_q_m1.slope_beats_all_gd,
   const_hb_2block_q_m1_10.slope_beats_all_gd,
   const_hb_2block_q_m1_2.slope_beats_all_gd,
   const_hb_2block_q_m1_4.slope_beats_all_gd,
   const_hb_3block_q_m1.slope_beats_all_gd,
   periodic_hb_T2_q_m1_10.slope_beats_all_gd,
   periodic_hb_T2_q_m1_100.slope_beats_all_gd,
   periodic_hb_T2_q_m1_2.slope_beats_all_gd,
   periodic_hb_T2_q_m1_20.slope_beats_all_gd,
   periodic_hb_T2_q_m1_4.slope_beats_all_gd,
   periodic_hb_T3_q_m1.slope_beats_all_gd,
   periodic_hb_T3_q_m1_10.slope_beats_all_gd,
   periodic_hb_T3_q_m1_100.slope_beats_all_gd,
   periodic_hb_T3_q_m1_2.slope_beats_all_gd,
   periodic_hb_T3_q_m1_20.slope_beats_all_gd,
   periodic_hb_T3_q_m1_4.slope_beats_all_gd⟩

/-- **Master Theorem 6 (All 14/14 Direct-Init Heavy-Ball Finite-Horizon Crossovers `N ≥ N0`)**:
    Every direct-init Heavy-Ball certificate (`q ∈ {-1, -1/2, -1/4, -1/10, -1/20}`) beats EVERY
    admissible constant-stepsize GD for EVERY iteration count `N ≥ N0` (slashing prior
    1-block crossovers to `307`, `92`, `39`, `18`, and `13`). -/
theorem main_all_14_direct_crossovers_certified {K : Type u} [OrderedField K] :
    (∀ N : Nat, const_hb_2block_q_m1.N0 ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1.q.toField K) h * ofNat K N < const_hb_2block_q_m1.c0Lb.toField K + const_hb_2block_q_m1.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, const_hb_3block_q_m1.N0 ≤ N → ∀ h : K, 0 < h → (1 + const_hb_3block_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_3block_q_m1.q.toField K) h * ofNat K N < const_hb_3block_q_m1.c0Lb.toField K + const_hb_3block_q_m1.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T3_q_m1.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1.c0Lb.toField K + periodic_hb_T3_q_m1.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, const_hb_2block_q_m1_2.N0 ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_2.q.toField K) h * ofNat K N < const_hb_2block_q_m1_2.c0Lb.toField K + const_hb_2block_q_m1_2.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T2_q_m1_2.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_2.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_2.c0Lb.toField K + periodic_hb_T2_q_m1_2.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T3_q_m1_2.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_2.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_2.c0Lb.toField K + periodic_hb_T3_q_m1_2.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, const_hb_2block_q_m1_4.N0 ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_4.q.toField K) h * ofNat K N < const_hb_2block_q_m1_4.c0Lb.toField K + const_hb_2block_q_m1_4.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T2_q_m1_4.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_4.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_4.c0Lb.toField K + periodic_hb_T2_q_m1_4.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T3_q_m1_4.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_4.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_4.c0Lb.toField K + periodic_hb_T3_q_m1_4.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, const_hb_2block_q_m1_10.N0 ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_10.q.toField K) h * ofNat K N < const_hb_2block_q_m1_10.c0Lb.toField K + const_hb_2block_q_m1_10.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T2_q_m1_10.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_10.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_10.c0Lb.toField K + periodic_hb_T2_q_m1_10.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T3_q_m1_10.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_10.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_10.c0Lb.toField K + periodic_hb_T3_q_m1_10.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T2_q_m1_20.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_20.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_20.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_20.c0Lb.toField K + periodic_hb_T2_q_m1_20.c1.toField K * ofNat K N) ∧
    (∀ N : Nat, periodic_hb_T3_q_m1_20.N0 ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_20.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_20.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_20.c0Lb.toField K + periodic_hb_T3_q_m1_20.c1.toField K * ofNat K N) :=
  ⟨const_hb_2block_q_m1.beats_gd_from_N0,
   const_hb_3block_q_m1.beats_gd_from_N0,
   periodic_hb_T3_q_m1.beats_gd_from_N0,
   const_hb_2block_q_m1_2.beats_gd_from_N0,
   periodic_hb_T2_q_m1_2.beats_gd_from_N0,
   periodic_hb_T3_q_m1_2.beats_gd_from_N0,
   const_hb_2block_q_m1_4.beats_gd_from_N0,
   periodic_hb_T2_q_m1_4.beats_gd_from_N0,
   periodic_hb_T3_q_m1_4.beats_gd_from_N0,
   const_hb_2block_q_m1_10.beats_gd_from_N0,
   periodic_hb_T2_q_m1_10.beats_gd_from_N0,
   periodic_hb_T3_q_m1_10.beats_gd_from_N0,
   periodic_hb_T2_q_m1_20.beats_gd_from_N0,
   periodic_hb_T3_q_m1_20.beats_gd_from_N0⟩

/-- **Master Theorem 7 (Finite-Horizon GD Counterexample & Divergence Threshold `h ≥ 2`)**:
    On `f(x) = x²/2 ∈ ℱ_{-1, 1}` at `h = 19/10, N = 1`, the exact GD worst-case denominator is
    `100/81 < 1 + c_GD(-1, 19/10) = 13705/10000`, proving that `1 + N c_GD(q, h)` is an upper
    envelope (not a lower bound) on finite-horizon GD for `h > h_lin(q)`, and for `h ≥ 2` the
    quadratic gradient norm never decreases. -/
theorem main_finite_horizon_gd_counterexample {K : Type u} [OrderedField K] :
    (let q : K := -(1 : K)
     let h : K := ofNat K 19 / ofNat K 10
     1 / ((1 - h) * (1 - h)) < 1 + gdOptSlope q h) ∧
    (∀ (h g0_sq : K), twoK K ≤ h → 0 ≤ g0_sq → ∀ k : Nat, g0_sq ≤ kpow ((1 - h) * (1 - h)) k * g0_sq) :=
  ⟨gd_finite_horizon_counterexample_q_m1_h19, fun _ _ hh hg0 k => gd_quadratic_ge2_no_decrease hh hg0 k⟩

/-- **Master Theorem 8 (Certified Period-2 Phase-Transition Enclosure `q_crit^(2) ∈ (-50701/1000000, -507/10000)`)**:
    (a) At `q_R = -0.0507`, an explicit PSD-certified period-2 GD schedule beats EVERY constant GD.
    (b) At `q_L = -0.050701`, along the genus-0 branch the optimal constant GD slope strictly
        exceeds the entire period-2 genus-0 curve (`q_crit^(2) ∈ (-0.050701, -0.050700)`). -/
theorem main_period2_phase_transition_enclosure {K : Type u} [OrderedField K] :
    (let qR : K := -(ofNat K 507 / ofNat K 10000)
     let h0 : K := ofNat K 21576 / ofNat K 10000
     let h1 : K := ofNat K 1428768 / ofNat K 1000000
     let cSep : K := ofNat K 27753508 / ofNat K 10000000
     (0 < twoK K - (1 + qR) * h1 ∧ 0 < period2D qR h0 h1 ∧ 0 < period2S11 qR h0 h1) ∧
     (cSep < period2C1 qR h0 h1) ∧
     (∀ h : K, 0 < h → (1 + qR) * h < twoK K → gdOptSlope qR h < cSep)) ∧
    (∀ h1 : K, 0 < h1 →
      (1 - (-(ofNat K 50701 / ofNat K 1000000))) * (h1 * h1) +
        twoK K * (-(ofNat K 50701 / ofNat K 1000000)) * h1 - twoK K = 0 →
      let qL : K := -(ofNat K 50701 / ofNat K 1000000)
      let htest : K := ofNat K 1639565 / ofNat K 1000000
      let cmid : K := ofNat K 27753415 / ofNat K 10000000
      (ofNat K 142876869 / ofNat K 100000000 ≤ h1 ∧ h1 ≤ ofNat K 142876870 / ofNat K 100000000) ∧
      (cmid < gdOptSlope qL htest) ∧
      (0 < evalIPoly K qL_c3_poly h1 ∧ 0 < evalIPoly K qL_r_poly h1 ∧
       0 < evalIPoly K qL_sig_poly h1 ∧ 0 < evalIPoly K qL_tau_poly h1)) :=
  ⟨q_crit_period2_right_bound, fun _ hh1 hc => q_crit_period2_left_bound hh1 hc⟩

/-- **Master Theorem 8b (Formal Phase-Transition Crossing Bridge, Strict Monotonicity, & `IVTProperty` `∃!`)**:
    (a) Bézout elimination bridge: any common root `c` of the minimal cubics `F_p2(h1, c) = 0` and
        `F_gd(q(h1), c) = 0` on `[10/7, 143/100]` forces `P_cross(h1) = 0`.
    (b) 1-leaf Bernstein derivative positivity `P_cross'(h1) > 0` and pure-algebraic strict
        monotonicity `P_cross(x) < P_cross(y)` on `[10/7, 143/100]` over EVERY `[OrderedField K]`.
    (c) Under `IVTProperty K` (zero custom Lean axioms!), there exists a UNIQUE crossing point
        `q_crit^(2) ∈ (-50701/1000000, -507/10000)`! -/
theorem main_period2_phase_transition_crossing_exists_unique {K : Type u} [OrderedField K]
    (hivt : IVTProperty K) :
    (∀ h1 c : K, ofInt K 1000 / ofInt K 700 ≤ h1 → h1 ≤ ofInt K 1001 / ofInt K 700 →
      evalPhaseFp2 h1 c = 0 → evalPhaseFgd h1 c = 0 → evalIPoly K poly_P_cross h1 = 0) ∧
    (∀ h1 : K, ofInt K 1000 / ofInt K 700 ≤ h1 → h1 ≤ ofInt K 1001 / ofInt K 700 →
      0 < evalIPoly K poly_dP_cross h1) ∧
    (∀ x y : K, ofInt K 1000 / ofInt K 700 ≤ x → x < y → y ≤ ofInt K 1001 / ofInt K 700 →
      evalIPoly K poly_P_cross x < evalIPoly K poly_P_cross y) ∧
    (let qL : K := -(ofNat K 50701 / ofNat K 1000000)
     let qR : K := -(ofNat K 507 / ofNat K 10000)
     ∃ q_crit : K,
       (qL < q_crit ∧ q_crit < qR) ∧
       (∃ h1 : K, 0 < h1 ∧
         (1 - q_crit) * (h1 * h1) + twoK K * q_crit * h1 - twoK K = 0 ∧
         evalIPoly K poly_P_cross h1 = 0 ∧
         0 < evalIPoly K poly_dP_cross h1) ∧
       (∀ q' : K, qL ≤ q' → q' ≤ qR →
         (∃ h1' : K, 0 < h1' ∧
           (1 - q') * (h1' * h1') + twoK K * q' * h1' - twoK K = 0 ∧
           evalIPoly K poly_P_cross h1' = 0) →
         q' = q_crit)) :=
  ⟨fun _ _ hlo hhi h1 h2 => phase_crossing_algebraic_bridge hlo hhi h1 h2,
   fun _ hlo hhi => phase_dP_cross_pos hlo hhi,
   fun _ _ hx hxy hy => phase_P_cross_strictMono hx hxy hy,
   phase_transition_crossing_exists_unique hivt⟩

/-- **Master Theorem 9 (End-to-End Continuum Theorem I — Concrete Period-2 GD Trajectory Bound on `q ∈ [-0.050176, 0)`)**:
    Connects the kernel-reconstructed rank-0 genus-0 certificate directly to ANY Period-2 Cyclic GD
    trajectory `(x_k, g_k, f_k)` on `ℱ_{-s², 1}`, proving BOTH the concrete stationarity bound
    and strict slope dominance over EVERY constant-stepsize GD. -/
theorem main_continuum_period2_gd_trajectory {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (hlb : DescentLB f g f_star)
    (hstep0 : ∀ m : Nat, x (m * 2 + 1) = x (m * 2) - InnerSpace.smul (ContinuumPeriod2GD.h0Eval s) (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul (ContinuumPeriod2GD.h1Eval s) (g (x (m * 2 + 1))))
    (hinterp : ∀ i j : Nat, SmoothHypoconvexInterp (-(s * s)) f g (x i) (x j))
    (M : Nat)
    (hgmin : ∀ k : Nat, k ≤ M * 2 → gmin ≤ nsq (g (x k))) :
    let q := -(s * s)
    let p := period2P q (ContinuumPeriod2GD.h0Eval s) (ContinuumPeriod2GD.h1Eval s)
    (0 < p) ∧
    (1 + twoK K * p + ofNat K (M * 2) * ContinuumPeriod2GD.c1Eval s) * gmin ≤
      twoK K * (f (x 0) - f_star) + twoK K * p * nsq (g (x 0)) ∧
    (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h < ContinuumPeriod2GD.c1Eval s) :=
  ContinuumPeriod2GD.continuum_period2_cyclic_gd_trajectory_with_lb hs0 hsB hlb hstep0 hstep1 hinterp M hgmin

/-- **Master Theorem 9b (Explicit `finMin` Continuum Theorem I — Period-2 GD)**:
    Directly bounds `min_{0 ≤ k ≤ 2*M} ‖g(x_k)‖²` with zero auxiliary `gmin` parameter! -/
theorem main_continuum_period2_gd_trajectory_finMin {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    (hlb : DescentLB f g f_star)
    (hstep0 : ∀ m : Nat, x (m * 2 + 1) = x (m * 2) - InnerSpace.smul (ContinuumPeriod2GD.h0Eval s) (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul (ContinuumPeriod2GD.h1Eval s) (g (x (m * 2 + 1))))
    (hinterp : ∀ i j : Nat, SmoothHypoconvexInterp (-(s * s)) f g (x i) (x j))
    (M : Nat) :
    let q := -(s * s)
    let p := period2P q (ContinuumPeriod2GD.h0Eval s) (ContinuumPeriod2GD.h1Eval s)
    (0 < p) ∧
    (1 + twoK K * p + ofNat K (M * 2) * ContinuumPeriod2GD.c1Eval s) *
        finMin (fun k => nsq (g (x k))) (M * 2) ≤
      twoK K * (f (x 0) - f_star) + twoK K * p * nsq (g (x 0)) ∧
    (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h < ContinuumPeriod2GD.c1Eval s) :=
  ContinuumPeriod2GD.continuum_period2_cyclic_gd_trajectory_finMin hs0 hsB hlb hstep0 hstep1 hinterp M

/-- **Master Theorem 10 (End-to-End Continuum Theorem II — Concrete Zero-Gap Heavy-Ball Trajectory Bound on `q ∈ [-1, 0)`)**:
    Connects the 4-patch kernel-reconstructed 4×4 Lyapunov certificates (`P ≻ 0`, `S_step ≻ 0`)
    directly to ANY Heavy-Ball trajectory `(x_k, g_k, f_k)` on `ℱ_{-s², 1}`, requiring `hgmin`
    ONLY on the finite horizon `0 ≤ k ≤ M + 1`! -/
theorem main_continuum_heavy_ball_zero_gap_trajectory {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (α β c1 cf P0 P1 P2 P3 P4 P5 : K),
      (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1) ∧
      (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star gmin : K) (M : Nat),
        DescentLB f g f_star →
        (∀ i j : Nat, SmoothHypoconvexInterp (-(s * s)) f g (x i) (x j)) →
        (∀ k : Nat, x (k + 2) - x (k + 1) =
          InnerSpace.smul (-α) (g (x (k + 1))) + InnerSpace.smul β (x (k + 1) - x k)) →
        (∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) →
        (1 + c1 * ofNat K M) * gmin ≤
          twoK K * ContinuumHeavyBall.hb1ContPot cf P0 P1 P2 P3 P4 P5 f g x f_star 0) :=
  ContinuumHeavyBall.continuum_all_q_heavy_ball_trajectory hs0 hs1

/-- **Master Theorem 10b (Explicit `finMin` Continuum Theorem II — Zero-Gap Heavy-Ball on `q ∈ [-1, 0)`)**:
    Directly bounds `min_{0 ≤ k ≤ M+1} ‖g(x_k)‖²` with zero auxiliary `gmin` parameter! -/
theorem main_continuum_heavy_ball_zero_gap_trajectory_finMin {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (α β c1 cf P0 P1 P2 P3 P4 P5 : K),
      (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1) ∧
      (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M : Nat),
        DescentLB f g f_star →
        (∀ i j : Nat, SmoothHypoconvexInterp (-(s * s)) f g (x i) (x j)) →
        (∀ k : Nat, x (k + 2) - x (k + 1) =
          InnerSpace.smul (-α) (g (x (k + 1))) + InnerSpace.smul β (x (k + 1) - x k)) →
        (1 + c1 * ofNat K M) * finMin (fun k => nsq (g (x k))) (M + 1) ≤
          twoK K * ContinuumHeavyBall.hb1ContPot cf P0 P1 P2 P3 P4 P5 f g x f_star 0) :=
  ContinuumHeavyBall.continuum_all_q_heavy_ball_trajectory_finMin hs0 hs1

/-- **Master Theorem 11 (All 14/14 Direct-Init Aligned (`N0Aligned`) AND Unconditional All-Integer (`N0All`) Crossovers)**:
    Certifies BOTH the exact aligned crossover (`N = MT + 1 ≥ N0Aligned`) AND the unconditional
    all-integer crossover (`∀ N ∈ ℕ, N ≥ N0All`, every residue class mod `T`!) for all 14 direct-init
    Heavy-Ball certificates against the linear GD upper envelope `1 + N c_GD*(q)`. -/
theorem main_all_14_aligned_and_all_N_crossovers_certified {K : Type u} [OrderedField K] :
    ((∀ N : Nat, const_hb_2block_q_m1.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1.q.toField K) h * ofNat K N < const_hb_2block_q_m1.c0Lb.toField K + const_hb_2block_q_m1.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, const_hb_2block_q_m1.N0All ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1.q.toField K) h * ofNat K N < (const_hb_2block_q_m1.c0Lb.toField K - ofNat K (const_hb_2block_q_m1.alphas.length - 1) * const_hb_2block_q_m1.c1.toField K) + const_hb_2block_q_m1.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, const_hb_3block_q_m1.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + const_hb_3block_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_3block_q_m1.q.toField K) h * ofNat K N < const_hb_3block_q_m1.c0Lb.toField K + const_hb_3block_q_m1.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, const_hb_3block_q_m1.N0All ≤ N → ∀ h : K, 0 < h → (1 + const_hb_3block_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_3block_q_m1.q.toField K) h * ofNat K N < (const_hb_3block_q_m1.c0Lb.toField K - ofNat K (const_hb_3block_q_m1.alphas.length - 1) * const_hb_3block_q_m1.c1.toField K) + const_hb_3block_q_m1.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T3_q_m1.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1.c0Lb.toField K + periodic_hb_T3_q_m1.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T3_q_m1.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1.q.toField K) h * ofNat K N < (periodic_hb_T3_q_m1.c0Lb.toField K - ofNat K (periodic_hb_T3_q_m1.alphas.length - 1) * periodic_hb_T3_q_m1.c1.toField K) + periodic_hb_T3_q_m1.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, const_hb_2block_q_m1_2.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_2.q.toField K) h * ofNat K N < const_hb_2block_q_m1_2.c0Lb.toField K + const_hb_2block_q_m1_2.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, const_hb_2block_q_m1_2.N0All ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_2.q.toField K) h * ofNat K N < (const_hb_2block_q_m1_2.c0Lb.toField K - ofNat K (const_hb_2block_q_m1_2.alphas.length - 1) * const_hb_2block_q_m1_2.c1.toField K) + const_hb_2block_q_m1_2.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T2_q_m1_2.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_2.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_2.c0Lb.toField K + periodic_hb_T2_q_m1_2.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T2_q_m1_2.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_2.q.toField K) h * ofNat K N < (periodic_hb_T2_q_m1_2.c0Lb.toField K - ofNat K (periodic_hb_T2_q_m1_2.alphas.length - 1) * periodic_hb_T2_q_m1_2.c1.toField K) + periodic_hb_T2_q_m1_2.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T3_q_m1_2.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_2.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_2.c0Lb.toField K + periodic_hb_T3_q_m1_2.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T3_q_m1_2.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_2.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_2.q.toField K) h * ofNat K N < (periodic_hb_T3_q_m1_2.c0Lb.toField K - ofNat K (periodic_hb_T3_q_m1_2.alphas.length - 1) * periodic_hb_T3_q_m1_2.c1.toField K) + periodic_hb_T3_q_m1_2.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, const_hb_2block_q_m1_4.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_4.q.toField K) h * ofNat K N < const_hb_2block_q_m1_4.c0Lb.toField K + const_hb_2block_q_m1_4.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, const_hb_2block_q_m1_4.N0All ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_4.q.toField K) h * ofNat K N < (const_hb_2block_q_m1_4.c0Lb.toField K - ofNat K (const_hb_2block_q_m1_4.alphas.length - 1) * const_hb_2block_q_m1_4.c1.toField K) + const_hb_2block_q_m1_4.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T2_q_m1_4.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_4.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_4.c0Lb.toField K + periodic_hb_T2_q_m1_4.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T2_q_m1_4.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_4.q.toField K) h * ofNat K N < (periodic_hb_T2_q_m1_4.c0Lb.toField K - ofNat K (periodic_hb_T2_q_m1_4.alphas.length - 1) * periodic_hb_T2_q_m1_4.c1.toField K) + periodic_hb_T2_q_m1_4.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T3_q_m1_4.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_4.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_4.c0Lb.toField K + periodic_hb_T3_q_m1_4.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T3_q_m1_4.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_4.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_4.q.toField K) h * ofNat K N < (periodic_hb_T3_q_m1_4.c0Lb.toField K - ofNat K (periodic_hb_T3_q_m1_4.alphas.length - 1) * periodic_hb_T3_q_m1_4.c1.toField K) + periodic_hb_T3_q_m1_4.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, const_hb_2block_q_m1_10.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_10.q.toField K) h * ofNat K N < const_hb_2block_q_m1_10.c0Lb.toField K + const_hb_2block_q_m1_10.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, const_hb_2block_q_m1_10.N0All ≤ N → ∀ h : K, 0 < h → (1 + const_hb_2block_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (const_hb_2block_q_m1_10.q.toField K) h * ofNat K N < (const_hb_2block_q_m1_10.c0Lb.toField K - ofNat K (const_hb_2block_q_m1_10.alphas.length - 1) * const_hb_2block_q_m1_10.c1.toField K) + const_hb_2block_q_m1_10.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T2_q_m1_10.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_10.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_10.c0Lb.toField K + periodic_hb_T2_q_m1_10.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T2_q_m1_10.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_10.q.toField K) h * ofNat K N < (periodic_hb_T2_q_m1_10.c0Lb.toField K - ofNat K (periodic_hb_T2_q_m1_10.alphas.length - 1) * periodic_hb_T2_q_m1_10.c1.toField K) + periodic_hb_T2_q_m1_10.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T3_q_m1_10.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_10.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_10.c0Lb.toField K + periodic_hb_T3_q_m1_10.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T3_q_m1_10.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_10.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_10.q.toField K) h * ofNat K N < (periodic_hb_T3_q_m1_10.c0Lb.toField K - ofNat K (periodic_hb_T3_q_m1_10.alphas.length - 1) * periodic_hb_T3_q_m1_10.c1.toField K) + periodic_hb_T3_q_m1_10.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T2_q_m1_20.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_20.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_20.q.toField K) h * ofNat K N < periodic_hb_T2_q_m1_20.c0Lb.toField K + periodic_hb_T2_q_m1_20.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T2_q_m1_20.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T2_q_m1_20.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T2_q_m1_20.q.toField K) h * ofNat K N < (periodic_hb_T2_q_m1_20.c0Lb.toField K - ofNat K (periodic_hb_T2_q_m1_20.alphas.length - 1) * periodic_hb_T2_q_m1_20.c1.toField K) + periodic_hb_T2_q_m1_20.c1.toField K * ofNat K N)) ∧
    ((∀ N : Nat, periodic_hb_T3_q_m1_20.N0Aligned ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_20.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_20.q.toField K) h * ofNat K N < periodic_hb_T3_q_m1_20.c0Lb.toField K + periodic_hb_T3_q_m1_20.c1.toField K * ofNat K N) ∧
     (∀ N : Nat, periodic_hb_T3_q_m1_20.N0All ≤ N → ∀ h : K, 0 < h → (1 + periodic_hb_T3_q_m1_20.q.toField K) * h < twoK K → 1 + gdOptSlope (periodic_hb_T3_q_m1_20.q.toField K) h * ofNat K N < (periodic_hb_T3_q_m1_20.c0Lb.toField K - ofNat K (periodic_hb_T3_q_m1_20.alphas.length - 1) * periodic_hb_T3_q_m1_20.c1.toField K) + periodic_hb_T3_q_m1_20.c1.toField K * ofNat K N)) :=
  ⟨⟨const_hb_2block_q_m1.beats_gd_from_N0_aligned, const_hb_2block_q_m1.beats_gd_all_N_from_N0_all⟩,
   ⟨const_hb_3block_q_m1.beats_gd_from_N0_aligned, const_hb_3block_q_m1.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T3_q_m1.beats_gd_from_N0_aligned, periodic_hb_T3_q_m1.beats_gd_all_N_from_N0_all⟩,
   ⟨const_hb_2block_q_m1_2.beats_gd_from_N0_aligned, const_hb_2block_q_m1_2.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T2_q_m1_2.beats_gd_from_N0_aligned, periodic_hb_T2_q_m1_2.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T3_q_m1_2.beats_gd_from_N0_aligned, periodic_hb_T3_q_m1_2.beats_gd_all_N_from_N0_all⟩,
   ⟨const_hb_2block_q_m1_4.beats_gd_from_N0_aligned, const_hb_2block_q_m1_4.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T2_q_m1_4.beats_gd_from_N0_aligned, periodic_hb_T2_q_m1_4.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T3_q_m1_4.beats_gd_from_N0_aligned, periodic_hb_T3_q_m1_4.beats_gd_all_N_from_N0_all⟩,
   ⟨const_hb_2block_q_m1_10.beats_gd_from_N0_aligned, const_hb_2block_q_m1_10.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T2_q_m1_10.beats_gd_from_N0_aligned, periodic_hb_T2_q_m1_10.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T3_q_m1_10.beats_gd_from_N0_aligned, periodic_hb_T3_q_m1_10.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T2_q_m1_20.beats_gd_from_N0_aligned, periodic_hb_T2_q_m1_20.beats_gd_all_N_from_N0_all⟩,
   ⟨periodic_hb_T3_q_m1_20.beats_gd_from_N0_aligned, periodic_hb_T3_q_m1_20.beats_gd_all_N_from_N0_all⟩⟩

/-- **Master Theorem 12 (Explicit `finMin` Discrete Periodic GD Trajectories — All 6/6 Certs)**:
    Directly bounds `finMin (fun k => nsq (g (x k))) (M_blk * T)` for all 6 Periodic GD certificates. -/
theorem main_all_6_periodic_gd_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E] :
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (cyclic_gd_T2_q_m1_100.q.toField K) f g (x a) (x b)) →
      (∀ (m : Nat) (k : Fin cyclic_gd_T2_q_m1_100.steps.length),
        x (m * cyclic_gd_T2_q_m1_100.steps.length + k.val + 1) =
          x (m * cyclic_gd_T2_q_m1_100.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T2_q_m1_100.steps k.val))
              (g (x (m * cyclic_gd_T2_q_m1_100.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T2_q_m1_100.pVal.toField K +
        cyclic_gd_T2_q_m1_100.c1.toField K * ofNat K (M_blk * cyclic_gd_T2_q_m1_100.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T2_q_m1_100.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T2_q_m1_100.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (cyclic_gd_T2_q_m1_20.q.toField K) f g (x a) (x b)) →
      (∀ (m : Nat) (k : Fin cyclic_gd_T2_q_m1_20.steps.length),
        x (m * cyclic_gd_T2_q_m1_20.steps.length + k.val + 1) =
          x (m * cyclic_gd_T2_q_m1_20.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T2_q_m1_20.steps k.val))
              (g (x (m * cyclic_gd_T2_q_m1_20.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T2_q_m1_20.pVal.toField K +
        cyclic_gd_T2_q_m1_20.c1.toField K * ofNat K (M_blk * cyclic_gd_T2_q_m1_20.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T2_q_m1_20.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T2_q_m1_20.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (cyclic_gd_T2_q_m1_50.q.toField K) f g (x a) (x b)) →
      (∀ (m : Nat) (k : Fin cyclic_gd_T2_q_m1_50.steps.length),
        x (m * cyclic_gd_T2_q_m1_50.steps.length + k.val + 1) =
          x (m * cyclic_gd_T2_q_m1_50.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T2_q_m1_50.steps k.val))
              (g (x (m * cyclic_gd_T2_q_m1_50.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T2_q_m1_50.pVal.toField K +
        cyclic_gd_T2_q_m1_50.c1.toField K * ofNat K (M_blk * cyclic_gd_T2_q_m1_50.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T2_q_m1_50.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T2_q_m1_50.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (cyclic_gd_T3_q_m1_100.q.toField K) f g (x a) (x b)) →
      (∀ (m : Nat) (k : Fin cyclic_gd_T3_q_m1_100.steps.length),
        x (m * cyclic_gd_T3_q_m1_100.steps.length + k.val + 1) =
          x (m * cyclic_gd_T3_q_m1_100.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T3_q_m1_100.steps k.val))
              (g (x (m * cyclic_gd_T3_q_m1_100.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T3_q_m1_100.pVal.toField K +
        cyclic_gd_T3_q_m1_100.c1.toField K * ofNat K (M_blk * cyclic_gd_T3_q_m1_100.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T3_q_m1_100.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T3_q_m1_100.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (cyclic_gd_T3_q_m1_50.q.toField K) f g (x a) (x b)) →
      (∀ (m : Nat) (k : Fin cyclic_gd_T3_q_m1_50.steps.length),
        x (m * cyclic_gd_T3_q_m1_50.steps.length + k.val + 1) =
          x (m * cyclic_gd_T3_q_m1_50.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T3_q_m1_50.steps k.val))
              (g (x (m * cyclic_gd_T3_q_m1_50.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T3_q_m1_50.pVal.toField K +
        cyclic_gd_T3_q_m1_50.c1.toField K * ofNat K (M_blk * cyclic_gd_T3_q_m1_50.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T3_q_m1_50.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T3_q_m1_50.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (cyclic_gd_T4_q_m1_100.q.toField K) f g (x a) (x b)) →
      (∀ (m : Nat) (k : Fin cyclic_gd_T4_q_m1_100.steps.length),
        x (m * cyclic_gd_T4_q_m1_100.steps.length + k.val + 1) =
          x (m * cyclic_gd_T4_q_m1_100.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T4_q_m1_100.steps k.val))
              (g (x (m * cyclic_gd_T4_q_m1_100.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T4_q_m1_100.pVal.toField K +
        cyclic_gd_T4_q_m1_100.c1.toField K * ofNat K (M_blk * cyclic_gd_T4_q_m1_100.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T4_q_m1_100.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T4_q_m1_100.pVal.toField K * nsq (g (x 0)))) :=
  ⟨fun _ _ _ _ M hlb hi hgd => cyclic_gd_T2_q_m1_100.trajectory_finMin hlb hi hgd M,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T2_q_m1_20.trajectory_finMin hlb hi hgd M,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T2_q_m1_50.trajectory_finMin hlb hi hgd M,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T3_q_m1_100.trajectory_finMin hlb hi hgd M,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T3_q_m1_50.trajectory_finMin hlb hi hgd M,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T4_q_m1_100.trajectory_finMin hlb hi hgd M⟩

/-- **Master Theorem 13 (Explicit `finMin` Headline Periodic Heavy-Ball Steady & Direct-Init Aligned / All-`N` Synthesis)**:
    Directly bounds `finMin (fun k => nsq (g (x k))) N` on the flagship `T = 3` Periodic Heavy-Ball
    benchmarks (`q = -1` direct-init aligned & all-integer + `q = -1/100` steady-state), while
    all 16 steady-state and all 14 aligned/all-`N` `finMin` theorems are individually certified in
    `DiscreteHB.lean` and audited in `Audit.lean`! -/
theorem main_flagship_heavy_ball_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E] :
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (periodic_hb_T3_q_m1_100.q.toField K) f g (x a) (x b)) →
      (∀ (m : Nat) (k : Fin periodic_hb_T3_q_m1_100.alphas.length),
        x (m * periodic_hb_T3_q_m1_100.alphas.length + k.val + 2) -
          x (m * periodic_hb_T3_q_m1_100.alphas.length + k.val + 1) =
          InnerSpace.smul (-(QRat.toField K (qVecGet periodic_hb_T3_q_m1_100.alphas k.val)))
            (g (x (m * periodic_hb_T3_q_m1_100.alphas.length + k.val + 1))) +
          InnerSpace.smul (QRat.toField K (qVecGet periodic_hb_T3_q_m1_100.betas k.val))
            (x (m * periodic_hb_T3_q_m1_100.alphas.length + k.val + 1) -
              x (m * periodic_hb_T3_q_m1_100.alphas.length + k.val))) →
      (1 + periodic_hb_T3_q_m1_100.c1.toField K * ofNat K (M_blk * periodic_hb_T3_q_m1_100.alphas.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * periodic_hb_T3_q_m1_100.alphas.length + 1) ≤
        twoK K * hbBlockPot periodic_hb_T3_q_m1_100.alphas.length periodic_hb_T3_q_m1_100.cf
          periodic_hb_T3_q_m1_100.P_up f g x f_star 0) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) {M : Nat}, 1 ≤ M →
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (periodic_hb_T3_q_m1.q.toField K) f g (x a) (x b)) →
      (x 1 = x 0 - InnerSpace.smul ((⟨5753, 5000⟩ : QRat).toField K) (g (x 0))) →
      (∀ (m : Nat) (k : Fin periodic_hb_T3_q_m1.alphas.length),
        x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 2) -
          x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 1) =
          InnerSpace.smul (-(QRat.toField K (qVecGet periodic_hb_T3_q_m1.alphas k.val)))
            (g (x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 1))) +
          InnerSpace.smul (QRat.toField K (qVecGet periodic_hb_T3_q_m1.betas k.val))
            (x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 1) -
              x (m * periodic_hb_T3_q_m1.alphas.length + k.val))) →
      (periodic_hb_T3_q_m1.c0Lb.toField K +
        periodic_hb_T3_q_m1.c1.toField K * ofNat K (M * periodic_hb_T3_q_m1.alphas.length + 1)) *
          finMin (fun k => nsq (g (x k))) (M * periodic_hb_T3_q_m1.alphas.length + 1) ≤
        twoK K * (f (x 0) - f_star)) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) {N : Nat},
      periodic_hb_T3_q_m1.alphas.length + 1 ≤ N →
      DescentLB f g f_star →
      (∀ a b : Nat, SmoothHypoconvexInterp (periodic_hb_T3_q_m1.q.toField K) f g (x a) (x b)) →
      (x 1 = x 0 - InnerSpace.smul ((⟨5753, 5000⟩ : QRat).toField K) (g (x 0))) →
      (∀ (m : Nat) (k : Fin periodic_hb_T3_q_m1.alphas.length),
        x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 2) -
          x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 1) =
          InnerSpace.smul (-(QRat.toField K (qVecGet periodic_hb_T3_q_m1.alphas k.val)))
            (g (x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 1))) +
          InnerSpace.smul (QRat.toField K (qVecGet periodic_hb_T3_q_m1.betas k.val))
            (x (m * periodic_hb_T3_q_m1.alphas.length + k.val + 1) -
              x (m * periodic_hb_T3_q_m1.alphas.length + k.val))) →
      ((periodic_hb_T3_q_m1.c0Lb.toField K -
          ofNat K (periodic_hb_T3_q_m1.alphas.length - 1) * periodic_hb_T3_q_m1.c1.toField K) +
        periodic_hb_T3_q_m1.c1.toField K * ofNat K N) *
          finMin (fun k => nsq (g (x k))) N ≤
        twoK K * (f (x 0) - f_star)) :=
  ⟨fun _ _ _ _ M hlb hi hhb => periodic_hb_T3_q_m1_100.steady_trajectory_finMin hlb hi hhb M,
   fun _ _ _ _ _ hM hlb hi hx1 hhb => periodic_hb_T3_q_m1.direct_aligned_trajectory_finMin hlb hi hx1 hhb hM,
   fun _ _ _ _ _ hN hlb hi hx1 hhb => periodic_hb_T3_q_m1.direct_all_N_trajectory_finMin hlb hi hx1 hhb hN⟩

end NonconvexCyclicPEP.Main
