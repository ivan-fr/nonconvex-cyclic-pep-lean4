import NonconvexCyclicPEP.ExactField
import NonconvexCyclicPEP.SmoothClass
import NonconvexCyclicPEP.Genus0Period2
import NonconvexCyclicPEP.ContinuumPeriod2GD
import NonconvexCyclicPEP.ContinuumHeavyBall
import NonconvexCyclicPEP.DiscreteEngine
import NonconvexCyclicPEP.DiscreteGD
import NonconvexCyclicPEP.DiscreteHB

/-!
# Master Synthesis Theorems for `NonconvexCyclicPEP` (v1.2.1)

Unifies all formal results in pure-kernel Lean 4.37.0 (zero Mathlib, zero `native_decide`,
zero `sorry`, zero custom axioms):
1. **Exact Genus-0 Period-2 Curve, Cubic Number-Field Separation, Certified Phase-Transition
   Enclosure, Bidirectional Crossing Bridge & Converse Global-Maxima Equality** (`Genus0Period2`:
   `q_crit^(2) ∈ (-50701/1000000, -507/10000)` via forward Bézout elimination `P_cross(h1)`,
   converse rational common-root formula `c*(h1) = N_c(h1)/D_c(h1)` with certified `D_c > 0`,
   exact global-maxima equality `period2C1(q*, h0*, h1*) = c* = gdOptSlope(q*, hGD*)` with strict
   admissibility and uniqueness, 1-leaf Bernstein `P_cross' > 0`, pure-algebraic strict monotonicity,
   and `∃!` under `IVTProperty K`).
2. **Exact Finite-Horizon GD Counterexample & Divergence Threshold** (`SmoothClass`:
   `f(x) = x²/2` at `q = -1, h = 19/10, N = 1` violates `1 + N c_GD` from below, proving the
   piecewise linear envelope `1 + N c_GD*(q)` is an upper envelope on finite-horizon GD!).
3. **End-to-End Strictly Finite-Horizon (`0..2*M`) & `finMin` Continuum Theorem I**: Period-2
   Cyclic GD strictly beats optimal constant-stepsize GD AND yields concrete finite-horizon
   (`SmoothHypoconvexInterpUpTo`, `DescentLBUpTo`, finite recurrence, & `finMin` on `0..2*M`)
   stationarity trajectory bounds for EVERY `q ∈ [-0.050176, 0)` (all 13/13 polynomials + `p_num`
   kernel-reconstructed from `(h0(s), h1(s), t0(s))`).
4. **End-to-End Strictly Finite-Horizon (`0..M+1`) & `finMin` Continuum Theorem II**: Heavy-Ball
   strictly beats optimal constant-stepsize GD AND yields concrete finite-horizon
   (`SmoothHypoconvexInterpUpTo`, `DescentLBUpTo`, finite recurrence, & `finMin` on `0..M+1`)
   stationarity trajectory bounds for EVERY `q ∈ [-1, 0)` with ZERO GAP via 4 abutting patches
   `(0, 1/7] ∪ [1/7, 1/3] ∪ [1/3, 7/10] ∪ [7/10, 1]` (all 84/84 polynomials including all 4×4
   `S_sc` leading minors kernel-reconstructed from `(α(u), β(u), P(u), λ(u), v(u))`).
5. **All 22/22 Discrete Periodic & Multi-Block Strictly Finite-Horizon (`0..N`) & `finMin`
   Trajectory & Crossover Certificates, plus Exact `q = -1` Periodic vs. Constant HB Comparison**:
   - 6 Periodic GD strictly finite-horizon (`0..M_blk*T`) & explicit `finMin` trajectory + slope dominance theorems (`T = 2, 3, 4`).
   - 16 Heavy-Ball steady-state strictly finite-horizon (`0..M_blk*T + 1`) & explicit `finMin` trajectory + slope dominance theorems.
   - 14 Direct-Init Heavy-Ball certificates with BOTH aligned (`N = MT+1 ≥ N0_aligned`, `0..MT+1`) AND
     unconditional all-integer (`∀ N ∈ ℕ, N ≥ N0_all`, `0..N`, all residue classes mod `T`) strictly
     finite-horizon & explicit `finMin` trajectory bounds and finite-horizon crossovers!
   - Exact `q = -1` Periodic HB (`T=3`) vs. Constant HB (`2-block` & `3-block`) aligned and
     all-integer envelope comparison (`N = 4974`, `N = 54545`, overtaking at `N ≥ 54546`).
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
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M * 2))
    (hstep0 : ∀ m : Nat, m < M → x (m * 2 + 1) = x (m * 2) - InnerSpace.smul (ContinuumPeriod2GD.h0Eval s) (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, m < M → x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul (ContinuumPeriod2GD.h1Eval s) (g (x (m * 2 + 1))))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M * 2))
    (hgmin : ∀ k : Nat, k ≤ M * 2 → gmin ≤ nsq (g (x k))) :
    let q := -(s * s)
    let p := period2P q (ContinuumPeriod2GD.h0Eval s) (ContinuumPeriod2GD.h1Eval s)
    (0 < p) ∧
    (1 + twoK K * p + ofNat K (M * 2) * ContinuumPeriod2GD.c1Eval s) * gmin ≤
      twoK K * (f (x 0) - f_star) + twoK K * p * nsq (g (x 0)) ∧
    (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h < ContinuumPeriod2GD.c1Eval s) :=
  ContinuumPeriod2GD.continuum_period2_cyclic_gd_trajectory_with_lb hs0 hsB M hlb hstep0 hstep1 hinterp hgmin

/-- **Master Theorem 9b (Explicit `finMin` Continuum Theorem I — Period-2 GD)**:
    Directly bounds `min_{0 ≤ k ≤ 2*M} ‖g(x_k)‖²` with strictly finite-horizon hypotheses on `0..2*M`! -/
theorem main_continuum_period2_gd_trajectory_finMin {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 28 / ofInt K 125)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M * 2))
    (hstep0 : ∀ m : Nat, m < M → x (m * 2 + 1) = x (m * 2) - InnerSpace.smul (ContinuumPeriod2GD.h0Eval s) (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, m < M → x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul (ContinuumPeriod2GD.h1Eval s) (g (x (m * 2 + 1))))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M * 2)) :
    let q := -(s * s)
    let p := period2P q (ContinuumPeriod2GD.h0Eval s) (ContinuumPeriod2GD.h1Eval s)
    (0 < p) ∧
    (1 + twoK K * p + ofNat K (M * 2) * ContinuumPeriod2GD.c1Eval s) *
        finMin (fun k => nsq (g (x k))) (M * 2) ≤
      twoK K * (f (x 0) - f_star) + twoK K * p * nsq (g (x 0)) ∧
    (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h < ContinuumPeriod2GD.c1Eval s) :=
  ContinuumPeriod2GD.continuum_period2_cyclic_gd_trajectory_finMin hs0 hsB M hlb hstep0 hstep1 hinterp

/-- **Master Theorem 10 (End-to-End Continuum Theorem II — Concrete Zero-Gap Heavy-Ball Trajectory Bound on `q ∈ [-1, 0)`)**:
    Connects the 4-patch kernel-reconstructed 4×4 Lyapunov certificates (`P ≻ 0`, `S_step ≻ 0`)
    directly to ANY Heavy-Ball trajectory `(x_k, g_k, f_k)` on `ℱ_{-s², 1}`, requiring `DescentLBUpTo`,
    `SmoothHypoconvexInterpUpTo`, recurrence, AND `hgmin` STRICTLY on the finite horizon `0 ≤ k ≤ M + 1`! -/
theorem main_continuum_heavy_ball_zero_gap_trajectory {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (α β c1 cf P0 P1 P2 P3 P4 P5 : K),
      (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1) ∧
      (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star gmin : K) (M : Nat),
        DescentLBUpTo f g x f_star (M + 1) →
        SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1) →
        (∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
          InnerSpace.smul (-α) (g (x (k + 1))) + InnerSpace.smul β (x (k + 1) - x k)) →
        (∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) →
        (1 + c1 * ofNat K M) * gmin ≤
          twoK K * ContinuumHeavyBall.hb1ContPot cf P0 P1 P2 P3 P4 P5 f g x f_star 0) :=
  ContinuumHeavyBall.continuum_all_q_heavy_ball_trajectory hs0 hs1

/-- **Master Theorem 10b (Explicit `finMin` Continuum Theorem II — Zero-Gap Heavy-Ball on `q ∈ [-1, 0)`)**:
    Directly bounds `min_{0 ≤ k ≤ M+1} ‖g(x_k)‖²` with strictly finite-horizon hypotheses on `0..M+1`! -/
theorem main_continuum_heavy_ball_zero_gap_trajectory_finMin {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (α β c1 cf P0 P1 P2 P3 P4 P5 : K),
      (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1) ∧
      (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M : Nat),
        DescentLBUpTo f g x f_star (M + 1) →
        SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1) →
        (∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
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
    Directly bounds `finMin (fun k => nsq (g (x k))) (M_blk * T)` for all 6 Periodic GD certificates
    with strictly finite-horizon hypotheses on `0..M_blk*T`. -/
theorem main_all_6_periodic_gd_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E] :
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLBUpTo f g x f_star (M_blk * cyclic_gd_T2_q_m1_100.steps.length) →
      SmoothHypoconvexInterpUpTo (cyclic_gd_T2_q_m1_100.q.toField K) f g x (M_blk * cyclic_gd_T2_q_m1_100.steps.length) →
      (∀ (m : Nat), m < M_blk → ∀ (k : Fin cyclic_gd_T2_q_m1_100.steps.length),
        x (m * cyclic_gd_T2_q_m1_100.steps.length + k.val + 1) =
          x (m * cyclic_gd_T2_q_m1_100.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T2_q_m1_100.steps k.val))
              (g (x (m * cyclic_gd_T2_q_m1_100.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T2_q_m1_100.pVal.toField K +
        cyclic_gd_T2_q_m1_100.c1.toField K * ofNat K (M_blk * cyclic_gd_T2_q_m1_100.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T2_q_m1_100.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T2_q_m1_100.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLBUpTo f g x f_star (M_blk * cyclic_gd_T2_q_m1_20.steps.length) →
      SmoothHypoconvexInterpUpTo (cyclic_gd_T2_q_m1_20.q.toField K) f g x (M_blk * cyclic_gd_T2_q_m1_20.steps.length) →
      (∀ (m : Nat), m < M_blk → ∀ (k : Fin cyclic_gd_T2_q_m1_20.steps.length),
        x (m * cyclic_gd_T2_q_m1_20.steps.length + k.val + 1) =
          x (m * cyclic_gd_T2_q_m1_20.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T2_q_m1_20.steps k.val))
              (g (x (m * cyclic_gd_T2_q_m1_20.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T2_q_m1_20.pVal.toField K +
        cyclic_gd_T2_q_m1_20.c1.toField K * ofNat K (M_blk * cyclic_gd_T2_q_m1_20.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T2_q_m1_20.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T2_q_m1_20.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLBUpTo f g x f_star (M_blk * cyclic_gd_T2_q_m1_50.steps.length) →
      SmoothHypoconvexInterpUpTo (cyclic_gd_T2_q_m1_50.q.toField K) f g x (M_blk * cyclic_gd_T2_q_m1_50.steps.length) →
      (∀ (m : Nat), m < M_blk → ∀ (k : Fin cyclic_gd_T2_q_m1_50.steps.length),
        x (m * cyclic_gd_T2_q_m1_50.steps.length + k.val + 1) =
          x (m * cyclic_gd_T2_q_m1_50.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T2_q_m1_50.steps k.val))
              (g (x (m * cyclic_gd_T2_q_m1_50.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T2_q_m1_50.pVal.toField K +
        cyclic_gd_T2_q_m1_50.c1.toField K * ofNat K (M_blk * cyclic_gd_T2_q_m1_50.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T2_q_m1_50.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T2_q_m1_50.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLBUpTo f g x f_star (M_blk * cyclic_gd_T3_q_m1_100.steps.length) →
      SmoothHypoconvexInterpUpTo (cyclic_gd_T3_q_m1_100.q.toField K) f g x (M_blk * cyclic_gd_T3_q_m1_100.steps.length) →
      (∀ (m : Nat), m < M_blk → ∀ (k : Fin cyclic_gd_T3_q_m1_100.steps.length),
        x (m * cyclic_gd_T3_q_m1_100.steps.length + k.val + 1) =
          x (m * cyclic_gd_T3_q_m1_100.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T3_q_m1_100.steps k.val))
              (g (x (m * cyclic_gd_T3_q_m1_100.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T3_q_m1_100.pVal.toField K +
        cyclic_gd_T3_q_m1_100.c1.toField K * ofNat K (M_blk * cyclic_gd_T3_q_m1_100.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T3_q_m1_100.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T3_q_m1_100.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLBUpTo f g x f_star (M_blk * cyclic_gd_T3_q_m1_50.steps.length) →
      SmoothHypoconvexInterpUpTo (cyclic_gd_T3_q_m1_50.q.toField K) f g x (M_blk * cyclic_gd_T3_q_m1_50.steps.length) →
      (∀ (m : Nat), m < M_blk → ∀ (k : Fin cyclic_gd_T3_q_m1_50.steps.length),
        x (m * cyclic_gd_T3_q_m1_50.steps.length + k.val + 1) =
          x (m * cyclic_gd_T3_q_m1_50.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T3_q_m1_50.steps k.val))
              (g (x (m * cyclic_gd_T3_q_m1_50.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T3_q_m1_50.pVal.toField K +
        cyclic_gd_T3_q_m1_50.c1.toField K * ofNat K (M_blk * cyclic_gd_T3_q_m1_50.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T3_q_m1_50.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T3_q_m1_50.pVal.toField K * nsq (g (x 0)))) ∧
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLBUpTo f g x f_star (M_blk * cyclic_gd_T4_q_m1_100.steps.length) →
      SmoothHypoconvexInterpUpTo (cyclic_gd_T4_q_m1_100.q.toField K) f g x (M_blk * cyclic_gd_T4_q_m1_100.steps.length) →
      (∀ (m : Nat), m < M_blk → ∀ (k : Fin cyclic_gd_T4_q_m1_100.steps.length),
        x (m * cyclic_gd_T4_q_m1_100.steps.length + k.val + 1) =
          x (m * cyclic_gd_T4_q_m1_100.steps.length + k.val) -
            InnerSpace.smul (QRat.toField K (qVecGet cyclic_gd_T4_q_m1_100.steps k.val))
              (g (x (m * cyclic_gd_T4_q_m1_100.steps.length + k.val)))) →
      (1 + twoK K * cyclic_gd_T4_q_m1_100.pVal.toField K +
        cyclic_gd_T4_q_m1_100.c1.toField K * ofNat K (M_blk * cyclic_gd_T4_q_m1_100.steps.length)) *
          finMin (fun k => nsq (g (x k))) (M_blk * cyclic_gd_T4_q_m1_100.steps.length) ≤
        twoK K * ((f (x 0) - f_star) + cyclic_gd_T4_q_m1_100.pVal.toField K * nsq (g (x 0)))) :=
  ⟨fun _ _ _ _ M hlb hi hgd => cyclic_gd_T2_q_m1_100.trajectory_finMin M hlb hi hgd,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T2_q_m1_20.trajectory_finMin M hlb hi hgd,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T2_q_m1_50.trajectory_finMin M hlb hi hgd,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T3_q_m1_100.trajectory_finMin M hlb hi hgd,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T3_q_m1_50.trajectory_finMin M hlb hi hgd,
   fun _ _ _ _ M hlb hi hgd => cyclic_gd_T4_q_m1_100.trajectory_finMin M hlb hi hgd⟩

/-- **Master Theorem 13 (Explicit `finMin` Headline Periodic Heavy-Ball Steady & Direct-Init Aligned / All-`N` Synthesis)**:
    Directly bounds `finMin (fun k => nsq (g (x k))) N` on the flagship `T = 3` Periodic Heavy-Ball
    benchmarks (`q = -1` direct-init aligned & all-integer + `q = -1/100` steady-state) with strictly
    finite-horizon hypotheses on `0..N`, while all 16 steady-state and all 14 aligned/all-`N` `finMin`
    theorems are individually certified in `DiscreteHB.lean` and audited in `Audit.lean`! -/
theorem main_flagship_heavy_ball_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E] :
    (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M_blk : Nat),
      DescentLBUpTo f g x f_star (M_blk * periodic_hb_T3_q_m1_100.alphas.length + 1) →
      SmoothHypoconvexInterpUpTo (periodic_hb_T3_q_m1_100.q.toField K) f g x (M_blk * periodic_hb_T3_q_m1_100.alphas.length + 1) →
      (∀ (m : Nat), m < M_blk → ∀ (k : Fin periodic_hb_T3_q_m1_100.alphas.length),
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
      DescentLBUpTo f g x f_star (M * periodic_hb_T3_q_m1.alphas.length + 1) →
      SmoothHypoconvexInterpUpTo (periodic_hb_T3_q_m1.q.toField K) f g x (M * periodic_hb_T3_q_m1.alphas.length + 1) →
      (x 1 = x 0 - InnerSpace.smul ((⟨5753, 5000⟩ : QRat).toField K) (g (x 0))) →
      (∀ (m : Nat), m < M → ∀ (k : Fin periodic_hb_T3_q_m1.alphas.length),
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
      DescentLBUpTo f g x f_star N →
      SmoothHypoconvexInterpUpTo (periodic_hb_T3_q_m1.q.toField K) f g x N →
      (x 1 = x 0 - InnerSpace.smul ((⟨5753, 5000⟩ : QRat).toField K) (g (x 0))) →
      (∀ (m : Nat) (k : Fin periodic_hb_T3_q_m1.alphas.length),
        m * periodic_hb_T3_q_m1.alphas.length + k.val + 2 ≤ N →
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
  ⟨fun _ _ _ _ M hlb hi hhb => periodic_hb_T3_q_m1_100.steady_trajectory_finMin M hlb hi hhb,
   fun _ _ _ _ _ hM hlb hi hx1 hhb => periodic_hb_T3_q_m1.direct_aligned_trajectory_finMin hM hlb hi hx1 hhb,
   fun _ _ _ _ _ hN hlb hi hx1 hhb => periodic_hb_T3_q_m1.direct_all_N_trajectory_finMin hN hlb hi hx1 hhb⟩

/-- **Master Theorem 14 (Bidirectional Phase-Transition Crossing & Converse Global-Maxima Equality)**:
    Completes the pure-kernel bidirectional equivalence on `[10/7, 143/100]` over EVERY `[OrderedField K]`:
    (a) Forward Bézout bridge: any common root `c` of `F_p2(h1, c) = 0` and `F_gd(q(h1), c) = 0`
        forces `P_cross(h1) = 0`.
    (b) Converse common-root & exact global-maxima equality: EVERY root `h1 ∈ [10/7, 143/100]` of
        `P_cross(h1) = 0` satisfies `D_c(h1) > 0`, produces the exact common root
        `c* = phaseCStar h1 = N_c(h1) / D_c(h1)` of BOTH `F_p2` and `F_gd`, and yields strictly
        admissible stepsizes `h0* ∈ (2.157, 2.158)` and `hGD* ∈ (1.639, 1.640)` that are the
        **UNIQUE STRICT GLOBAL MAXIMA** of `period2C1(q(h1), ·, h1)` and `gdOptSlope(q(h1), ·)`
        with exact equality `period2C1(q(h1), h0*, h1) = c* = gdOptSlope(q(h1), hGD*)`!
    (c) Under `IVTProperty K`, there exists a UNIQUE `h1* ∈ [10/7, 143/100]` with `P_cross(h1*) = 0`
        attaining that exact global-maxima equality! -/
theorem main_period2_phase_transition_converse_maxima_eq {K : Type u} [OrderedField K]
    (hivt : IVTProperty K) :
    (∀ h1 c : K, ofInt K 1000 / ofInt K 700 ≤ h1 → h1 ≤ ofInt K 1001 / ofInt K 700 →
      evalPhaseFp2 h1 c = 0 → evalPhaseFgd h1 c = 0 → evalIPoly K poly_P_cross h1 = 0) ∧
    (∀ h1 : K, ofInt K 1000 / ofInt K 700 ≤ h1 → h1 ≤ ofInt K 1001 / ofInt K 700 →
      evalIPoly K poly_P_cross h1 = 0 →
      let q := genus0Q h1
      let cstar := phaseCStar h1
      let h0star := phaseH0Star h1 cstar
      let hgdstar := phaseHGDStar h1 cstar
      (0 < evalIPoly K poly_phase_Dc h1 ∧ evalPhaseFp2 h1 cstar = 0 ∧ evalPhaseFgd h1 cstar = 0) ∧
      (0 < twoK K - (1 + q) * h1 ∧ 0 < period2D q h0star h1 ∧ period2S11 q h0star h1 = 0 ∧
       0 < period2Lam01 q h0star h1 ∧ 0 < period2Lam02 q h0star h1 ∧ 0 < period2Lam12 q h0star h1 ∧
       0 < period2Lam20 q h0star h1 ∧ 0 < period2Lam21 q h0star h1) ∧
      (period2C1 q h0star h1 = cstar ∧
       (∀ h0 : K, 0 < h0 → 0 < period2D q h0 h1 → period2C1 q h0 h1 ≤ cstar) ∧
       (∀ h0 : K, 0 < h0 → 0 < period2D q h0 h1 → h0 ≠ h0star → period2C1 q h0 h1 < cstar)) ∧
      (1 < hgdstar ∧ (1 + q) * hgdstar < twoK K ∧
       gdOptSlope q hgdstar = cstar ∧
       (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h ≤ cstar) ∧
       (∀ h : K, 0 < h → (1 + q) * h < twoK K → h ≠ hgdstar → gdOptSlope q h < cstar))) ∧
    (∃ h1 : K,
      ofInt K 1000 / ofInt K 700 ≤ h1 ∧
      h1 ≤ ofInt K 1001 / ofInt K 700 ∧
      evalIPoly K poly_P_cross h1 = 0 ∧
      (∀ x : K, ofInt K 1000 / ofInt K 700 ≤ x → x ≤ ofInt K 1001 / ofInt K 700 →
        evalIPoly K poly_P_cross x = 0 → x = h1) ∧
      (let q := genus0Q h1
       let cstar := phaseCStar h1
       let h0star := phaseH0Star h1 cstar
       let hgdstar := phaseHGDStar h1 cstar
       (0 < twoK K - (1 + q) * h1 ∧ 0 < period2D q h0star h1 ∧ period2S11 q h0star h1 = 0 ∧
        0 < period2Lam01 q h0star h1 ∧ 0 < period2Lam02 q h0star h1 ∧ 0 < period2Lam12 q h0star h1 ∧
        0 < period2Lam20 q h0star h1 ∧ 0 < period2Lam21 q h0star h1) ∧
       (period2C1 q h0star h1 = cstar ∧
        (∀ h0 : K, 0 < h0 → 0 < period2D q h0 h1 → period2C1 q h0 h1 ≤ cstar) ∧
        (∀ h0 : K, 0 < h0 → 0 < period2D q h0 h1 → h0 ≠ h0star → period2C1 q h0 h1 < cstar)) ∧
       (1 < hgdstar ∧ (1 + q) * hgdstar < twoK K ∧
        gdOptSlope q hgdstar = cstar ∧
        (∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h ≤ cstar) ∧
        (∀ h : K, 0 < h → (1 + q) * h < twoK K → h ≠ hgdstar → gdOptSlope q h < cstar)))) :=
  ⟨fun _ _ hlo hhi h1 h2 => phase_crossing_algebraic_bridge hlo hhi h1 h2,
   fun _ hlo hhi hz =>
     let hcr := phase_crossing_converse_common_root hlo hhi hz
     let hgm := phase_transition_converse_global_maxima_eq hlo hhi hz
     ⟨hcr, hgm.2.2.2.1, hgm.2.2.2.2.1, hgm.2.2.2.2.2⟩,
   phase_transition_crossing_exists_unique_with_maxima hivt⟩

private theorem qratMulDenPos {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (QRat.mul a b).den := QRat.norm_den_pos _ (Nat.mul_pos ha hb)

private theorem qrat_linear_gt_from {K : Type u} [OrderedField K]
    (a0 a1 b0 b1 : QRat) (N0 : Nat)
    (ha0 : 0 < a0.den) (ha1 : 0 < a1.den) (hb0 : 0 < b0.den) (hb1 : 0 < b1.den)
    (hslope : QRat.blt a1 b1 = true)
    (hbase : QRat.blt (QRat.add a0 (QRat.mul a1 (QRat.ofInt (Int.ofNat N0))))
                      (QRat.add b0 (QRat.mul b1 (QRat.ofInt (Int.ofNat N0)))) = true) :
    ∀ N : Nat, N0 ≤ N →
      a0.toField K + a1.toField K * ofNat K N < b0.toField K + b1.toField K * ofNat K N := by
  have hsl : a1.toField K < b1.toField K := QRat.toField_lt_of_blt hslope
  have hN0d : (0 : Nat) < (QRat.ofInt (Int.ofNat N0)).den := Nat.zero_lt_one
  have hb := QRat.toField_lt_of_blt (K := K) hbase
  rw [QRat.toField_add ha0 (qratMulDenPos ha1 hN0d),
      QRat.toField_add hb0 (qratMulDenPos hb1 hN0d),
      QRat.toField_mul ha1 hN0d, QRat.toField_mul hb1 hN0d,
      QRat.toField_ofInt] at hb
  change a0.toField K + a1.toField K * ofNat K N0 < b0.toField K + b1.toField K * ofNat K N0 at hb
  intro N hN
  have hdiff : ofNat K N0 ≤ ofNat K N := ofInt_le_of_le (Int.ofNat_le.mpr hN)
  have hdn : (0 : K) ≤ ofNat K N - ofNat K N0 := sub_nonneg.mpr hdiff
  have hstep : 0 ≤ (b1.toField K - a1.toField K) * (ofNat K N - ofNat K N0) :=
    OrderedField.mul_nonneg (le_of_lt (sub_pos.mpr hsl)) hdn
  have hgap : 0 < (b0.toField K + b1.toField K * ofNat K N0) - (a0.toField K + a1.toField K * ofNat K N0) :=
    sub_pos.mpr hb
  have htot := add_pos_of_pos_of_nonneg hgap hstep
  have hre : ((b0.toField K + b1.toField K * ofNat K N0) - (a0.toField K + a1.toField K * ofNat K N0)) +
      (b1.toField K - a1.toField K) * (ofNat K N - ofNat K N0) =
      (b0.toField K + b1.toField K * ofNat K N) - (a0.toField K + a1.toField K * ofNat K N) := by
    have hsplit : ∀ u : K, u * ofNat K N0 + u * (ofNat K N - ofNat K N0) = u * ofNat K N := fun u => by
      rw [← OrderedField.left_distrib, OrderedField.add_comm (ofNat K N0), sub_add_cancel]
    have h1 : (b1.toField K - a1.toField K) * (ofNat K N - ofNat K N0) =
        b1.toField K * (ofNat K N - ofNat K N0) - a1.toField K * (ofNat K N - ofNat K N0) :=
      right_distrib_sub _ _ _
    rw [h1]
    have h2 : ((b0.toField K + b1.toField K * ofNat K N0) - (a0.toField K + a1.toField K * ofNat K N0)) +
        (b1.toField K * (ofNat K N - ofNat K N0) - a1.toField K * (ofNat K N - ofNat K N0)) =
        (b0.toField K + (b1.toField K * ofNat K N0 + b1.toField K * (ofNat K N - ofNat K N0))) -
        (a0.toField K + (a1.toField K * ofNat K N0 + a1.toField K * (ofNat K N - ofNat K N0))) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    rw [h2, hsplit, hsplit]
  rw [hre] at htot
  exact sub_pos.mp htot

/-- **Master Theorem 15 (Exact `q = -1` Periodic HB vs. Constant HB Aligned & All-Integer Comparison)**:
    Certifies the exact rational comparison between `periodic_hb_T3_q_m1` (`T = 3`, drop-remainder
    penalty `-2 c_1`), `const_hb_2block_q_m1` (`T = 2`, penalty `-c_1`), and `const_hb_3block_q_m1`
    (`T = 3`, penalty `-2 c_1`) over EVERY `[OrderedField K]`:
    1. Asymptotic slopes strictly satisfy `c_1(2-block const) < c_1(3-block const) < c_1(T=3 periodic)`.
    2. On aligned horizons (`c0_lb + c1 * N`), `periodic_hb_T3_q_m1` strictly exceeds
       `const_hb_2block_q_m1` for ALL `N ≥ 14`, and strictly exceeds `const_hb_3block_q_m1` for ALL `N ≥ 136`.
    3. On coarse drop-remainder all-integer envelopes (`(c0_lb - (T-1) c1) + c1 * N`),
       `const_hb_2block_q_m1` strictly exceeds `periodic_hb_T3_q_m1` at `N = 4974` (`7660.38` vs. `7658.98`)
       and up to `N = 54545`, whereas `periodic_hb_T3_q_m1` strictly overtakes `const_hb_2block_q_m1`
       for ALL `N ≥ 54546` (and strictly exceeds `const_hb_3block_q_m1` for ALL `N ≥ 138`)! -/
theorem main_hb_q_m1_all_integer_comparison {K : Type u} [OrderedField K] :
    let c2_c1 := const_hb_2block_q_m1.c1.toField K
    let c2_al := const_hb_2block_q_m1.c0Lb.toField K
    let c2_all := c2_al - c2_c1
    let c3_c1 := const_hb_3block_q_m1.c1.toField K
    let c3_al := const_hb_3block_q_m1.c0Lb.toField K
    let c3_all := c3_al - twoK K * c3_c1
    let p3_c1 := periodic_hb_T3_q_m1.c1.toField K
    let p3_al := periodic_hb_T3_q_m1.c0Lb.toField K
    let p3_all := p3_al - twoK K * p3_c1
    (c2_c1 < c3_c1 ∧ c3_c1 < p3_c1) ∧
    (p3_all + p3_c1 * ofNat K 4974 < c2_all + c2_c1 * ofNat K 4974) ∧
    (p3_all + p3_c1 * ofNat K 54545 < c2_all + c2_c1 * ofNat K 54545) ∧
    (∀ N : Nat, 54546 ≤ N → c2_all + c2_c1 * ofNat K N < p3_all + p3_c1 * ofNat K N) ∧
    (∀ N : Nat, 14 ≤ N → c2_al + c2_c1 * ofNat K N < p3_al + p3_c1 * ofNat K N) ∧
    (∀ N : Nat, 136 ≤ N → c3_al + c3_c1 * ofNat K N < p3_al + p3_c1 * ofNat K N) ∧
    (∀ N : Nat, 138 ≤ N → c3_all + c3_c1 * ofNat K N < p3_all + p3_c1 * ofNat K N) := by
  intro c2_c1 c2_al c2_all c3_c1 c3_al c3_all p3_c1 p3_al p3_all
  let q2_all : QRat := QRat.sub const_hb_2block_q_m1.c0Lb const_hb_2block_q_m1.c1
  let q3_all : QRat := QRat.sub const_hb_3block_q_m1.c0Lb (QRat.mul (QRat.ofInt 2) const_hb_3block_q_m1.c1)
  let qp_all : QRat := QRat.sub periodic_hb_T3_q_m1.c0Lb (QRat.mul (QRat.ofInt 2) periodic_hb_T3_q_m1.c1)
  have h2d0 : 0 < const_hb_2block_q_m1.c0Lb.den := by decide
  have h2d1 : 0 < const_hb_2block_q_m1.c1.den := by decide
  have h3d0 : 0 < const_hb_3block_q_m1.c0Lb.den := by decide
  have h3d1 : 0 < const_hb_3block_q_m1.c1.den := by decide
  have hpd0 : 0 < periodic_hb_T3_q_m1.c0Lb.den := by decide
  have hpd1 : 0 < periodic_hb_T3_q_m1.c1.den := by decide
  have h2K : (QRat.ofInt 2).toField K = twoK K := by
    rw [QRat.toField_ofInt, ← ofNat_two_eq_twoK]; rfl
  have hq2_eq : q2_all.toField K = c2_all := QRat.toField_sub h2d0 h2d1
  have hq3_eq : q3_all.toField K = c3_all := by
    dsimp only [q3_all, c3_all, c3_al, c3_c1]
    rw [QRat.toField_sub h3d0 (qratMulDenPos (by decide) h3d1), QRat.toField_mul (by decide) h3d1, h2K]
  have hqp_eq : qp_all.toField K = p3_all := by
    dsimp only [qp_all, p3_all, p3_al, p3_c1]
    rw [QRat.toField_sub hpd0 (qratMulDenPos (by decide) hpd1), QRat.toField_mul (by decide) hpd1, h2K]
  have hq2d : 0 < q2_all.den := by decide
  have hq3d : 0 < q3_all.den := by decide
  have hqpd : 0 < qp_all.den := by decide
  have h4974 : p3_all + p3_c1 * ofNat K 4974 < c2_all + c2_c1 * ofNat K 4974 := by
    have h := QRat.toField_lt_of_blt (K := K) (a := QRat.add qp_all (QRat.mul periodic_hb_T3_q_m1.c1 (QRat.ofInt 4974)))
      (b := QRat.add q2_all (QRat.mul const_hb_2block_q_m1.c1 (QRat.ofInt 4974))) (by decide)
    rw [QRat.toField_add hqpd (qratMulDenPos hpd1 (by decide)),
        QRat.toField_add hq2d (qratMulDenPos h2d1 (by decide)),
        QRat.toField_mul hpd1 (by decide), QRat.toField_mul h2d1 (by decide),
        hq2_eq, hqp_eq, QRat.toField_ofInt] at h
    exact h
  have h54545 : p3_all + p3_c1 * ofNat K 54545 < c2_all + c2_c1 * ofNat K 54545 := by
    have h := QRat.toField_lt_of_blt (K := K) (a := QRat.add qp_all (QRat.mul periodic_hb_T3_q_m1.c1 (QRat.ofInt 54545)))
      (b := QRat.add q2_all (QRat.mul const_hb_2block_q_m1.c1 (QRat.ofInt 54545))) (by decide)
    rw [QRat.toField_add hqpd (qratMulDenPos hpd1 (by decide)),
        QRat.toField_add hq2d (qratMulDenPos h2d1 (by decide)),
        QRat.toField_mul hpd1 (by decide), QRat.toField_mul h2d1 (by decide),
        hq2_eq, hqp_eq, QRat.toField_ofInt] at h
    exact h
  refine ⟨⟨QRat.toField_lt_of_blt (by decide), QRat.toField_lt_of_blt (by decide)⟩,
    h4974, h54545, ?_, ?_, ?_, ?_⟩
  · intro N hN
    rw [← hq2_eq, ← hqp_eq]
    exact qrat_linear_gt_from q2_all const_hb_2block_q_m1.c1 qp_all periodic_hb_T3_q_m1.c1 54546
      hq2d h2d1 hqpd hpd1 (by decide) (by decide) N hN
  · exact qrat_linear_gt_from const_hb_2block_q_m1.c0Lb const_hb_2block_q_m1.c1
      periodic_hb_T3_q_m1.c0Lb periodic_hb_T3_q_m1.c1 14
      h2d0 h2d1 hpd0 hpd1 (by decide) (by decide)
  · exact qrat_linear_gt_from const_hb_3block_q_m1.c0Lb const_hb_3block_q_m1.c1
      periodic_hb_T3_q_m1.c0Lb periodic_hb_T3_q_m1.c1 136
      h3d0 h3d1 hpd0 hpd1 (by decide) (by decide)
  · intro N hN
    rw [← hq3_eq, ← hqp_eq]
    exact qrat_linear_gt_from q3_all const_hb_3block_q_m1.c1 qp_all periodic_hb_T3_q_m1.c1 138
      hq3d h3d1 hqpd hpd1 (by decide) (by decide) N hN

end NonconvexCyclicPEP.Main
