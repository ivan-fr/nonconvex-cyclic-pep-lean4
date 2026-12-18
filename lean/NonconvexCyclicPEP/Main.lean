import NonconvexCyclicPEP.ExactField
import NonconvexCyclicPEP.SmoothClass
import NonconvexCyclicPEP.Genus0Period2
import NonconvexCyclicPEP.ContinuumPeriod2GD
import NonconvexCyclicPEP.ContinuumHeavyBall
import NonconvexCyclicPEP.DiscreteEngine
import NonconvexCyclicPEP.DiscreteGD
import NonconvexCyclicPEP.DiscreteHB

/-!
# Master Synthesis Theorems for `NonconvexCyclicPEP` (v1.0.0)

Unifies all formal results in pure-kernel Lean 4.37.0 (zero Mathlib, zero `native_decide`,
zero `sorry`, zero custom axioms):
1. **Exact Genus-0 Period-2 Curve & Cubic Number-Field Separation** (`Genus0Period2`).
2. **Continuum Theorem I**: Period-2 Cyclic GD strictly beats optimal constant-stepsize GD
   for EVERY `q ∈ [-0.050176, 0)` (all 13/13 exact polynomials including the degree-24
   order-2 vanishing-margin two-regime certificate).
3. **Continuum Theorem II**: Heavy-Ball strictly beats optimal constant-stepsize GD for
   EVERY `q ∈ [-1, 0)` with ZERO GAP via 4 abutting patches `(0, 1/7] ∪ [1/7, 1/3] ∪
   [1/3, 7/10] ∪ [7/10, 1]` (all 84/84 exact polynomials including the origin order-2
   vanishing-margin certificate at `(α, β) = (19/10, 4/25)`).
4. **All 22/22 Discrete Periodic & Multi-Block SOS Certificates**:
   - 6 Periodic GD certificates (`T = 2, 3, 4` across `q ∈ {-1/20, -1/50, -1/100}`).
   - 5 Multi-Block Constant Heavy-Ball ablations (`2`-block & `3`-block).
   - 11 Periodic Heavy-Ball certificates (`T = 2, 3` across `q ∈ {-1, -1/2, -1/4, -1/10, -1/20, -1/100}`),
     including exact direct-init `S_init ≻ 0`, strict zero-weight-slack telescoping, and
     exact finite-horizon crossover thresholds `N0` for all 14 direct-init certificates.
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

end NonconvexCyclicPEP.Main
