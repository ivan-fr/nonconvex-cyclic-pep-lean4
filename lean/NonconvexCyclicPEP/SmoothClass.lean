import NonconvexCyclicPEP.ExactField

/-!
# Smooth Hypoconvex Interpolation Class, Piecewise Constant-GD Formula & Periodic Block Telescoping

Provides:
1. Exact `(q, 1)`-smooth interpolation inequality `SmoothHypoconvexInterp` (normalized `L = 1`,
   `q = μ/L < 1`), global lower bound (`NoLB`), and global descent lower bound (`WithLB`).
2. Exact Rotaru–Glineur–Patrinos (2026, Thm 2.4 & Prop 2.15) two-branch constant-GD optimal
   slope `gdOptSlope K q h` distinguishing `0 < h ≤ 1` and `1 < h < 2/(1 + q)`.
3. Sound algebraic GD-dominance theorems (`gd_all_h_dom_cubic`, `gd_all_h_dom_t`) proving
   strict superiority over EVERY admissible constant GD stepsize `h ∈ (0, 2/(1 + q))`.
4. Abstract all-`M` periodic block telescoping theorems for Periodic GD and Periodic Heavy-Ball
   (both steady-state Lyapunov and direct `S_init` zero-weight-slack `WithLB` / `NoLB` bounds +
   exact finite-horizon crossover theorem `crossover_beats_gd`).
-/

namespace NonconvexCyclicPEP

section SmoothInterp

variable {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]

/-- Quadratic part `A_{x,y}^{q,1}` of the exact `(q, 1)`-smooth interpolation inequality (`L = 1`, `q < 1`). -/
def interpQuad (q : K) (x y gx gy : E) : K :=
  -(InnerSpace.ip gy (x - y))
  - (1 / (twoK K * (1 - q))) * nsq (gx - gy)
  - (q / (twoK K * (1 - q))) * nsq (x - y)
  + (q / (1 - q)) * InnerSpace.ip (gx - gy) (x - y)

/-- Exact `(q, 1)`-smooth hypoconvex/nonconvex interpolation inequality (`Q_{x,y}^{q,1} ≥ 0`). -/
def SmoothHypoconvexInterp (q : K) (f : E → K) (g : E → E) (x y : E) : Prop :=
  0 ≤ f x - f y + interpQuad q x y (g x) (g y)

/-- Finite-horizon `(q, 1)`-smooth interpolation on iterates `0 ≤ i, j ≤ N`. -/
def SmoothHypoconvexInterpUpTo (q : K) (f : E → K) (g : E → E) (x : Nat → E) (N : Nat) : Prop :=
  ∀ i j : Nat, i ≤ N → j ≤ N → SmoothHypoconvexInterp q f g (x i) (x j)

/-- Global lower bound convention (`NoLB`): `f_star ≤ f x` for all `x`. -/
def GlobalLB (f : E → K) (f_star : K) : Prop :=
  ∀ x : E, f_star ≤ f x

/-- Finite-horizon global lower bound (`NoLB`) on iterates `0 ≤ k ≤ N`. -/
def GlobalLBUpTo (f : E → K) (x : Nat → E) (f_star : K) (N : Nat) : Prop :=
  ∀ k : Nat, k ≤ N → f_star ≤ f (x k)

/-- Global descent lower bound convention (`WithLB`, `L = 1`): `(1/2)‖g(x)‖² ≤ f(x) - f_star`. -/
def DescentLB (f : E → K) (g : E → E) (f_star : K) : Prop :=
  ∀ x : E, (1 / twoK K) * nsq (g x) ≤ f x - f_star

/-- Finite-horizon descent lower bound (`WithLB`, `L = 1`) on iterates `0 ≤ k ≤ N`. -/
def DescentLBUpTo (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (N : Nat) : Prop :=
  ∀ k : Nat, k ≤ N → (1 / twoK K) * nsq (g (x k)) ≤ f (x k) - f_star

theorem twoK_pos : (0 : K) < twoK K :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

theorem globalLB_of_descentLB {f : E → K} {g : E → E} {f_star : K}
    (h : DescentLB f g f_star) : GlobalLB f f_star := by
  intro x
  have h1 : 0 ≤ (1 / twoK K) * nsq (g x) :=
    OrderedField.mul_nonneg (div_nonneg (le_of_lt OrderedField.zero_lt_one) twoK_pos) (nsq_nonneg (g x))
  exact sub_nonneg.mp (OrderedField.le_trans h1 (h x))

theorem globalLBUpTo_of_descentLBUpTo {f : E → K} {g : E → E} {x : Nat → E} {f_star : K} {N : Nat}
    (h : DescentLBUpTo f g x f_star N) : GlobalLBUpTo f x f_star N := by
  intro k hk
  have h1 : 0 ≤ (1 / twoK K) * nsq (g (x k)) :=
    OrderedField.mul_nonneg (div_nonneg (le_of_lt OrderedField.zero_lt_one) twoK_pos) (nsq_nonneg (g (x k)))
  exact sub_nonneg.mp (OrderedField.le_trans h1 (h k hk))

theorem smoothHypoconvexInterpUpTo_mono {q : K} {f : E → K} {g : E → E} {x : Nat → E} {N1 N2 : Nat}
    (hle : N1 ≤ N2) (h : SmoothHypoconvexInterpUpTo q f g x N2) :
    SmoothHypoconvexInterpUpTo q f g x N1 :=
  fun i j hi hj => h i j (Nat.le_trans hi hle) (Nat.le_trans hj hle)

theorem descentLBUpTo_mono {f : E → K} {g : E → E} {x : Nat → E} {f_star : K} {N1 N2 : Nat}
    (hle : N1 ≤ N2) (h : DescentLBUpTo f g x f_star N2) :
    DescentLBUpTo f g x f_star N1 :=
  fun k hk => h k (Nat.le_trans hk hle)

end SmoothInterp

/-! ## Section 2: Exact Two-Branch Constant-GD Optimal Slope & Algebraic Dominance -/

section ConstantGD

variable {K : Type u} [OrderedField K]

/-- Exact Rotaru–Glineur–Patrinos (2026, Thm 2.4 & Prop 2.15) piecewise constant-GD asymptotic slope
    on `F_{q,1}` (`0 < h < 2` is the effective convergent domain; `h ≥ 2` diverges/oscillates on
    `f(x) = (1/2)‖x‖²` with denominator stuck at `1`):
    - Branch 1 (`0 < h ≤ 1`): `2*h + q*h^2 / (1 - q)` (exact finite-horizon denominator `1 + N*c_GD(q,h)` ∀ `N ≥ 1`)
    - Branch 2 (`1 < h < 2/(1 + q)`): `h*(4 - 2*(1 + q)*h + q*h^2) / (2 - (1 + q)*h)`.
    For `1 < h < 2`, the exact finite-horizon worst-case denominator `D_N^{GD}(q, h)` under `WithLB`
    equals `1 + N*c_GD(q, h)` when `A(q, h) ≥ 0` (`1 < h ≤ h_lin(q)`), and is STRICTLY SMALLER than
    `1 + N*c_GD(q, h)` when `A(q, h) < 0` (`h_lin(q) < h < 2`). Thus `1 + N*c_GD(q, h)` is ALWAYS a
    valid upper envelope on `D_N^{GD}(q, h)`, making superiority over `1 + N*gdOptSlope q h` strictly
    stronger than beating the exact finite-horizon constant-GD rate! -/
noncomputable def gdOptSlope (q h : K) : K :=
  let _ := Classical.propDecidable (h ≤ 1)
  if h ≤ 1 then
    twoK K * h + q * (h * h) / (1 - q)
  else
    h * (ofNat K 4 - twoK K * (1 + q) * h + q * (h * h)) / (twoK K - (1 + q) * h)

/-- One-step Branch-2 gradient weight `A(q, h)` on `‖g_k‖²` from `(1+λ)Q_{k,k+1} + λQ_{k+1,k} ≥ 0`. -/
def gdStepCoeffA (q h : K) : K :=
  h * (ofNat K 3 - twoK K * (1 + q) * h + q * (h * h)) / (twoK K - (1 + q) * h)

/-- One-step Branch-2 gradient weight `B(q, h)` on `‖g_{k+1}‖²` from `(1+λ)Q_{k,k+1} + λQ_{k+1,k} ≥ 0`. -/
def gdStepCoeffB (q h : K) : K :=
  h / (twoK K - (1 + q) * h)

/-- Exact identity `A(q, h) + B(q, h) = c_GD^{(2)}(q, h)`: when `A(q, h) ≥ 0`, telescoping directly
    yields `1 + N*c_GD(q, h)`; when `A(q, h) < 0` (e.g. `q = -1, h = 19/10`), the exact finite-horizon
    constant-GD denominator is strictly smaller than `1 + N*c_GD(q, h)`. -/
theorem gdStepCoeff_sum {q h : K} (hden : twoK K - (1 + q) * h ≠ 0) :
    gdStepCoeffA q h + gdStepCoeffB q h =
      h * (ofNat K 4 - twoK K * (1 + q) * h + q * (h * h)) / (twoK K - (1 + q) * h) := by
  unfold gdStepCoeffA gdStepCoeffB
  apply mul_right_cancel hden
  rw [right_distrib, div_mul_cancel _ hden, div_mul_cancel _ hden, div_mul_cancel _ hden]
  have h4 : ofNat K 4 = ofNat K 3 + 1 := rfl
  rw [h4]
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_one, mul_neg]
  ac_rfl

/-- Concrete finite-horizon quadratic counterexample (`f(x) = (1/2)‖x‖² ∈ F_{-1,1}`, `h = 19/10`, `N = 1`):
    `2(f_0 - f_star)/min_{k≤1}‖g_k‖² = 1/(1 - 19/10)² = 100/81 < 2741/2000 = 1 + c_GD(-1, 19/10)`. -/
theorem gd_finite_horizon_counterexample_q_m1_h19 :
    let q : K := -(1 : K)
    let h : K := ofNat K 19 / ofNat K 10
    1 / ((1 - h) * (1 - h)) < 1 + gdOptSlope q h := by
  intro q h
  have h10 : (0 : K) < ofNat K 10 := ofNat_pos (by omega)
  have hnot1 : ¬ h ≤ 1 := by
    intro hle
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt h10)
    rw [div_mul_cancel _ (ne_of_gt h10), OrderedField.one_mul] at hm
    exact not_le_of_lt (ofInt_lt_of_lt (K := K) (by decide : (10 : Int) < 19)) hm
  unfold gdOptSlope
  simp only [hnot1, ↓reduceIte]
  have h1mh : 1 - h = -(ofNat K 9 / ofNat K 10) := by
    apply mul_right_cancel (ne_of_gt h10)
    rw [right_distrib_sub, OrderedField.one_mul, div_mul_cancel _ (ne_of_gt h10),
        neg_mul, div_mul_cancel _ (ne_of_gt h10)]
    have h19 : ofNat K 19 = ofNat K 10 + ofNat K 9 := by rw [← ofNat_add]
    rw [h19, OrderedField.sub_eq_add_neg, neg_add, ← OrderedField.add_assoc,
        OrderedField.add_neg_cancel, OrderedField.zero_add]
  have hsq : (1 - h) * (1 - h) = ofNat K 81 / ofNat K 100 := by
    rw [h1mh, neg_mul_neg, div_mul_div (ne_of_gt h10) (ne_of_gt h10), ← ofNat_mul, ← ofNat_mul]
  have h1pq : 1 + q = 0 := OrderedField.add_neg_cancel 1
  have h2den : twoK K - (1 + q) * h = twoK K := by rw [h1pq, zero_mul, sub_zero]
  rw [hsq, h2den, h1pq, mul_zero, zero_mul, sub_zero]
  have h81 : (0 : K) < ofNat K 81 := ofNat_pos (by omega)
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h2000 : (0 : K) < ofNat K 2000 := ofNat_pos (by omega)
  have hL : 1 / (ofNat K 81 / ofNat K 100) = ofNat K 100 / ofNat K 81 := by
    have hpos : (0 : K) < ofNat K 81 / ofNat K 100 := div_pos h81 h100
    apply mul_right_cancel (ne_of_gt hpos)
    rw [div_mul_cancel 1 (ne_of_gt hpos), div_mul_div (ne_of_gt h81) (ne_of_gt h100),
        OrderedField.mul_comm (ofNat K 100) (ofNat K 81)]
    have hne := ne_of_gt (OrderedField.mul_pos h81 h100)
    apply mul_right_cancel hne; rw [div_mul_cancel _ hne, OrderedField.one_mul]
  have hR : 1 + h * (ofNat K 4 + q * (h * h)) / twoK K = ofNat K 2741 / ofNat K 2000 := by
    apply mul_right_cancel (ne_of_gt h2000)
    rw [div_mul_cancel _ (ne_of_gt h2000), right_distrib, OrderedField.one_mul]
    have h2k : ofNat K 2000 = twoK K * (ofNat K 10 * (ofNat K 10 * ofNat K 10)) := by
      have h2t : ofNat K 2 = twoK K := by show (0 + 1) + 1 = 1 + 1; rw [OrderedField.zero_add]
      rw [← h2t]; simp only [← ofNat_mul]
    have hterm : h * (ofNat K 4 + q * (h * h)) / twoK K * ofNat K 2000 =
        ofNat K 19 * (ofNat K 4 * (ofNat K 10 * ofNat K 10) - ofNat K 19 * ofNat K 19) := by
      rw [h2k, OrderedField.mul_comm (twoK K), ← OrderedField.mul_assoc,
          OrderedField.mul_comm _ (ofNat K 10 * (ofNat K 10 * ofNat K 10)),
          OrderedField.mul_assoc (ofNat K 10 * (ofNat K 10 * ofNat K 10)),
          div_mul_cancel _ (ne_of_gt twoK_pos)]
      simp only [h, q, neg_mul, OrderedField.one_mul, OrderedField.left_distrib, mul_neg,
                 OrderedField.sub_eq_add_neg]
      have ha : (ofNat K 10 * (ofNat K 10 * ofNat K 10)) * (ofNat K 19 / ofNat K 10 * ofNat K 4) =
          ofNat K 19 * (ofNat K 4 * (ofNat K 10 * ofNat K 10)) := by
        have r : (ofNat K 10 * (ofNat K 10 * ofNat K 10)) * (ofNat K 19 / ofNat K 10 * ofNat K 4) =
            ((ofNat K 19 / ofNat K 10) * ofNat K 10) * (ofNat K 4 * (ofNat K 10 * ofNat K 10)) := by ac_rfl
        rw [r, div_mul_cancel _ (ne_of_gt h10)]
      have hb : (ofNat K 10 * (ofNat K 10 * ofNat K 10)) *
            (ofNat K 19 / ofNat K 10 * (ofNat K 19 / ofNat K 10 * (ofNat K 19 / ofNat K 10))) =
          ofNat K 19 * (ofNat K 19 * ofNat K 19) := by
        have r : (ofNat K 10 * (ofNat K 10 * ofNat K 10)) *
              (ofNat K 19 / ofNat K 10 * (ofNat K 19 / ofNat K 10 * (ofNat K 19 / ofNat K 10))) =
            ((ofNat K 19 / ofNat K 10) * ofNat K 10) *
            (((ofNat K 19 / ofNat K 10) * ofNat K 10) *
             ((ofNat K 19 / ofNat K 10) * ofNat K 10)) := by ac_rfl
        rw [r, div_mul_cancel _ (ne_of_gt h10)]
      rw [ha, hb]
    rw [hterm]
    have h400 : ofNat K 4 * (ofNat K 10 * ofNat K 10) - ofNat K 19 * ofNat K 19 = ofNat K 39 := by
      simp only [← ofNat_mul]
      have : (4 * (10 * 10) : Nat) = 39 + 19 * 19 := rfl
      rw [this, ofNat_add, add_sub_cancel]
    rw [h400, ← ofNat_mul, ← ofNat_add]
  rw [hL, hR, div_lt_div_iff h81 h2000, ← ofNat_mul, ← ofNat_mul]
  exact ofInt_lt_of_lt (K := K) (by decide : (100 * 2000 : Int) < 2741 * 81)

/-- For `h ≥ 2`, constant GD on the 1-smooth quadratic `f(x) = (1/2)‖x‖²` gives
    `‖g_k‖² = (1 - h)^(2k) ‖g_0‖² ≥ ‖g_0‖²` for every `k`, so the denominator never exceeds `1`. -/
theorem gd_quadratic_ge2_no_decrease {h g0_sq : K} (hh : twoK K ≤ h) (hg0 : 0 ≤ g0_sq) (k : Nat) :
    g0_sq ≤ kpow ((1 - h) * (1 - h)) k * g0_sq := by
  have h1le : (1 : K) ≤ (1 - h) * (1 - h) := by
    have hhm1 : 1 ≤ h - 1 := by
      have h1 := add_le_add_right hh (-1)
      have hl : twoK K + -1 = 1 := by unfold twoK; rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
      rw [hl, ← OrderedField.sub_eq_add_neg] at h1; exact h1
    have hsq : (1 - h) * (1 - h) = (h - 1) * (h - 1) := by
      have heq : 1 - h = -(h - 1) := by
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
      rw [heq, neg_mul_neg]
    rw [hsq]
    have h1 := OrderedField.le_trans
      (mul_le_mul_of_nonneg_right hhm1 (le_of_lt OrderedField.zero_lt_one))
      (mul_le_mul_of_nonneg_left hhm1 (OrderedField.le_trans (le_of_lt OrderedField.zero_lt_one) hhm1))
    rw [OrderedField.one_mul] at h1; exact h1
  have hpow : (1 : K) ≤ kpow ((1 - h) * (1 - h)) k := by
    induction k with
    | zero => exact OrderedField.le_refl 1
    | succ m ih =>
      rw [kpow_succ]
      have hm := mul_le_mul_of_nonneg_right h1le (OrderedField.le_trans (le_of_lt OrderedField.zero_lt_one) ih)
      rw [OrderedField.one_mul] at hm
      exact OrderedField.le_trans ih hm
  have hm := mul_le_mul_of_nonneg_right hpow hg0
  rw [OrderedField.one_mul] at hm
  exact hm

theorem ofNat_two_eq_twoK : ofNat K 2 = twoK K := by
  show (0 + 1) + 1 = 1 + 1
  rw [OrderedField.zero_add]

theorem ofNat_four_eq : ofNat K 4 = twoK K * twoK K := by
  show (((0 + 1) + 1) + 1) + 1 = (1 + 1) * (1 + 1)
  rw [OrderedField.zero_add, OrderedField.left_distrib, mul_one, OrderedField.add_assoc]

/-- Branch 1 dominance (`0 < h ≤ 1`): if `2 - q < (1 - q) * c1` and `q ≤ 0`, then
    `2*h + q*h^2/(1 - q) < c1` for EVERY `h ∈ (0, 1]`. -/
theorem gd_branch1_dom {q c1 h : K}
    (hq0 : q ≤ 0) (hh1 : h ≤ 1)
    (hmargin : twoK K - q < (1 - q) * c1) :
    twoK K * h + q * (h * h) / (1 - q) < c1 := by
  have h1mq : 0 < 1 - q := by
    rw [OrderedField.sub_eq_add_neg]
    exact add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (neg_nonneg hq0)
  have h1mh : 0 ≤ 1 - h := sub_nonneg.mpr hh1
  have hfac : (twoK K - q) - ((1 - q) * (twoK K * h) + q * (h * h)) =
      (1 - h) * (twoK K + (-q) * (1 - h)) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               OrderedField.one_mul, mul_one, neg_add, neg_neg, mul_neg, neg_mul]
    have h1 : h * twoK K = twoK K * h := OrderedField.mul_comm _ _
    have h2 : q * (twoK K * h) = twoK K * (q * h) := by ac_rfl
    have h3 : q * (h * h) = h * (q * h) := by ac_rfl
    have h4 : twoK K * (q * h) = q * h + q * h := by
      unfold twoK; rw [right_distrib, OrderedField.one_mul]
    rw [h1, h2, h3, h4]
    ac_rfl
  have hnonneg : 0 ≤ (twoK K - q) - ((1 - q) * (twoK K * h) + q * (h * h)) := by
    rw [hfac]
    exact OrderedField.mul_nonneg h1mh
      (add_nonneg (le_of_lt twoK_pos) (OrderedField.mul_nonneg (neg_nonneg hq0) h1mh))
  have hle : (1 - q) * (twoK K * h) + q * (h * h) ≤ twoK K - q := sub_nonneg.mp hnonneg
  have hlt : (1 - q) * (twoK K * h) + q * (h * h) < (1 - q) * c1 := lt_of_le_of_lt hle hmargin
  have heq : (1 - q) * (twoK K * h + q * (h * h) / (1 - q)) = (1 - q) * (twoK K * h) + q * (h * h) := by
    rw [OrderedField.left_distrib, mul_div_cancel (q * (h * h)) (ne_of_gt h1mq)]
  rw [← heq] at hlt
  have hsub := sub_pos.mpr hlt
  rw [← left_distrib_sub] at hsub
  exact sub_pos.mp (pos_of_mul_pos_left h1mq hsub)

/-- Branch 2 cubic numerator `P_GD(h; q, c1) = c1*(2 - (1+q)*h) - h*(4 - 2*(1+q)*h + q*h^2)`. -/
def gdBranch2Poly (q c1 h : K) : K :=
  (-q) * (h * (h * h)) + twoK K * (1 + q) * (h * h) - (ofNat K 4 + c1 * (1 + q)) * h + twoK K * c1

theorem gdBranch2Poly_eq (q c1 h : K) :
    c1 * (twoK K - (1 + q) * h) - h * (ofNat K 4 - twoK K * (1 + q) * h + q * (h * h)) =
      gdBranch2Poly q c1 h := by
  unfold gdBranch2Poly
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
             OrderedField.one_mul, mul_one, neg_add, neg_neg, mul_neg, neg_mul]
  have h1 : c1 * twoK K = twoK K * c1 := OrderedField.mul_comm _ _
  have h2 : h * (twoK K * h) = twoK K * (h * h) := by ac_rfl
  have h3 : h * (twoK K * q * h) = twoK K * q * (h * h) := by ac_rfl
  have h4 : h * ofNat K 4 = ofNat K 4 * h := OrderedField.mul_comm _ _
  have h5 : c1 * (q * h) = c1 * q * h := (OrderedField.mul_assoc _ _ _).symm
  have h6 : h * (q * (h * h)) = q * (h * (h * h)) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6]
  ac_rfl

/-- Branch 2 dominance via exact cubic SOS on `h ≥ 0`:
    `gdBranch2Poly q c1 h = ((-q)*h + r)*(h - h0)^2 + sig*h + tau` with `r > 0, sig > 0, tau > 0`. -/
theorem gd_branch2_cubic_sos_dom {q c1 h h0 r sig tau : K}
    (hq : q ≤ 0) (hh0 : 0 < h) (hden : 0 < twoK K - (1 + q) * h)
    (hr : 0 < r) (hsig : 0 < sig) (htau : 0 < tau)
    (hr_eq : r = twoK K * (1 + q) + twoK K * (-q) * h0)
    (hsig_eq : sig = -(ofNat K 4 + c1 * (1 + q)) - (-q) * (h0 * h0) + twoK K * r * h0)
    (htau_eq : tau = twoK K * c1 - r * (h0 * h0)) :
    h * (ofNat K 4 - twoK K * (1 + q) * h + q * (h * h)) / (twoK K - (1 + q) * h) < c1 := by
  have hpoly_id :
      gdBranch2Poly q c1 h = ((-q) * h + r) * ((h - h0) * (h - h0)) + sig * h + tau := by
    unfold gdBranch2Poly
    rw [hsig_eq, htau_eq]
    have hsq : (h - h0) * (h - h0) = h * h - twoK K * h * h0 + h0 * h0 := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 mul_neg, neg_mul]
      rw [neg_add, neg_neg]
      have h2 : twoK K * h * h0 = h * h0 + h * h0 := by
        unfold twoK; rw [right_distrib, OrderedField.one_mul, right_distrib]
      have hcm : h0 * h = h * h0 := OrderedField.mul_comm _ _
      rw [h2, hcm, neg_add]; ac_rfl
    rw [hsq]
    have hcoeff_h2 : r - twoK K * (-q) * h0 = twoK K * (1 + q) := by
      rw [hr_eq, add_sub_cancel]
    have hid : ((-q) * h + r) * (h * h - twoK K * h * h0 + h0 * h0) +
        (-(ofNat K 4 + c1 * (1 + q)) - (-q) * (h0 * h0) + twoK K * r * h0) * h +
        (twoK K * c1 - r * (h0 * h0)) =
        (-q) * (h * (h * h)) + (r - twoK K * (-q) * h0) * (h * h) -
          (ofNat K 4 + c1 * (1 + q)) * h + twoK K * c1 := by
      let A := ofNat K 4 + c1 * (1 + q)
      change ((-q) * h + r) * (h * h - twoK K * h * h0 + h0 * h0) +
          (-A - (-q) * (h0 * h0) + twoK K * r * h0) * h +
          (twoK K * c1 - r * (h0 * h0)) =
          (-q) * (h * (h * h)) + (r - twoK K * (-q) * h0) * (h * h) - A * h + twoK K * c1
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 mul_neg, neg_mul, neg_add, neg_neg]
      have t1 : q * h * (h * h) = q * (h * (h * h)) := by ac_rfl
      have t2 : q * h * (twoK K * h * h0) = twoK K * q * h0 * (h * h) := by ac_rfl
      have t3 : q * h * (h0 * h0) = q * (h0 * h0) * h := by ac_rfl
      have t4 : r * (twoK K * h * h0) = twoK K * r * h0 * h := by ac_rfl
      rw [t1, t2, t3, t4]
      have c1' : -(q * (h0 * h0) * h) + q * (h0 * h0) * h = 0 := neg_add_cancel _
      have c2' : twoK K * r * h0 * h + -(twoK K * r * h0 * h) = 0 := OrderedField.add_neg_cancel _
      have c3' : r * (h0 * h0) + -(r * (h0 * h0)) = 0 := OrderedField.add_neg_cancel _
      have hrearr :
          (-(q * (h * (h * h))) + r * (h * h) + (twoK K * q * h0 * (h * h) + -(twoK K * r * h0 * h)) +
            (-(q * (h0 * h0) * h) + r * (h0 * h0)) +
            (-(A * h) + q * (h0 * h0) * h + twoK K * r * h0 * h) +
            (twoK K * c1 + -(r * (h0 * h0)))) =
          (-(q * (h * (h * h))) + (r * (h * h) + twoK K * q * h0 * (h * h)) +
            -(A * h) + twoK K * c1) +
          ((-(q * (h0 * h0) * h) + q * (h0 * h0) * h) +
            (twoK K * r * h0 * h + -(twoK K * r * h0 * h)) +
            (r * (h0 * h0) + -(r * (h0 * h0)))) := by ac_rfl
      rw [hrearr, c1', c2', c3', add_zero, add_zero, add_zero]
    rw [hid, hcoeff_h2]
  have hpoly_pos : 0 < gdBranch2Poly q c1 h := by
    rw [hpoly_id]
    have hlead : 0 ≤ ((-q) * h + r) * ((h - h0) * (h - h0)) :=
      OrderedField.mul_nonneg
        (add_nonneg (OrderedField.mul_nonneg (neg_nonneg hq) (le_of_lt hh0)) (le_of_lt hr))
        (sq_nonneg (h - h0))
    exact add_pos_of_nonneg_of_pos (add_nonneg hlead (le_of_lt (OrderedField.mul_pos hsig hh0))) htau
  rw [← gdBranch2Poly_eq] at hpoly_pos
  have hlt := sub_pos.mp hpoly_pos
  have hdiv : h * (ofNat K 4 - twoK K * (1 + q) * h + q * (h * h)) / (twoK K - (1 + q) * h) <
      c1 * (twoK K - (1 + q) * h) / (twoK K - (1 + q) * h) := by
    rw [div_lt_div_iff hden hden]
    exact mul_lt_mul_of_pos_right hlt hden
  have hc1 : c1 * (twoK K - (1 + q) * h) / (twoK K - (1 + q) * h) = c1 := by
    apply mul_right_cancel (ne_of_gt hden)
    rw [div_mul_cancel _ (ne_of_gt hden)]
  rw [hc1] at hdiv
  exact hdiv

/-- Combined all-`h` GD dominance theorem using exact Branch-1 margin + Branch-2 cubic SOS. -/
theorem gd_all_h_dom_cubic {q c1 h0 r sig tau : K}
    (hq : q ≤ 0)
    (hb1 : twoK K - q < (1 - q) * c1)
    (hr : 0 < r) (hsig : 0 < sig) (htau : 0 < tau)
    (hr_eq : r = twoK K * (1 + q) + twoK K * (-q) * h0)
    (hsig_eq : sig = -(ofNat K 4 + c1 * (1 + q)) - (-q) * (h0 * h0) + twoK K * r * h0)
    (htau_eq : tau = twoK K * c1 - r * (h0 * h0)) :
    ∀ h : K, 0 < h → (1 + q) * h < twoK K → gdOptSlope q h < c1 := by
  intro h hh0 hden_lt
  unfold gdOptSlope
  by_cases h1 : h ≤ 1
  · simp only [h1, ↓reduceIte]
    exact gd_branch1_dom hq h1 hb1
  · simp only [h1, ↓reduceIte]
    exact gd_branch2_cubic_sos_dom hq hh0 (sub_pos.mpr hden_lt) hr hsig htau hr_eq hsig_eq htau_eq

/-- Branch 2 dominance via boundary-transformed cubic SOS on `t ∈ (0, 1)` where `h = 2t/(1 - s^2)`,
    `q = -s^2`, `0 < s < 1`:
    `Q(t) = (8*s^2*t + a0)*(t - t0)^2 + u*t + v*(1 - t)` with `a0 > 0, u > 0, v > 0`. -/
theorem gd_branch2_t_sos_dom {s c1 h t0 a0 u v : K}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hh0 : 0 < h) (hden : 0 < twoK K - (1 - s * s) * h)
    (ha0 : 0 < a0) (hu : 0 < u) (hv : 0 < v)
    (hQ_id : ∀ t : K,
      ofNat K 8 * (s * s) * (t * (t * t)) +
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * (t * t) -
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * t +
        twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1 * (1 - t) =
      (ofNat K 8 * (s * s) * t + a0) * ((t - t0) * (t - t0)) + u * t + v * (1 - t)) :
    h * (ofNat K 4 - twoK K * (1 + -(s * s)) * h + (-(s * s)) * (h * h)) /
      (twoK K - (1 + -(s * s)) * h) < c1 := by
  have hs2_lt1 : s * s < 1 := by
    have h1 := mul_lt_mul_of_pos_right hs1 hs0
    rw [OrderedField.one_mul] at h1
    exact lt_trans h1 hs1
  have h1ms2 : 0 < 1 - s * s := sub_pos.mpr hs2_lt1
  have h1pq : 1 + -(s * s) = 1 - s * s := (OrderedField.sub_eq_add_neg 1 (s * s)).symm
  rw [h1pq]
  let t : K := (1 - s * s) * h / twoK K
  have ht0 : 0 < t := div_pos (OrderedField.mul_pos h1ms2 hh0) twoK_pos
  have ht1 : t < 1 := by
    have h1 : (1 - s * s) * h < twoK K := sub_pos.mp hden
    have h2 : (1 - s * s) * h / twoK K < twoK K / twoK K := by
      rw [div_lt_div_iff twoK_pos twoK_pos]
      exact mul_lt_mul_of_pos_right h1 twoK_pos
    have h3 : twoK K / twoK K = 1 := by
      apply mul_right_cancel (ne_of_gt twoK_pos)
      rw [div_mul_cancel _ (ne_of_gt twoK_pos), OrderedField.one_mul]
    rw [h3] at h2
    exact h2
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hQt_pos : 0 < (ofNat K 8 * (s * s) * t + a0) * ((t - t0) * (t - t0)) + u * t + v * (1 - t) := by
    have h8 : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
    have hlead : 0 ≤ (ofNat K 8 * (s * s) * t + a0) * ((t - t0) * (t - t0)) :=
      OrderedField.mul_nonneg
        (add_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (le_of_lt h8) (sq_nonneg s)) (le_of_lt ht0)) (le_of_lt ha0))
        (sq_nonneg (t - t0))
    exact add_pos_of_nonneg_of_pos
      (add_nonneg hlead (le_of_lt (OrderedField.mul_pos hu ht0)))
      (OrderedField.mul_pos hv h1mt)
  rw [← hQ_id t] at hQt_pos
  -- Relate Q(t) = (1 - s^2)^3 * gdBranch2Poly (-s^2) c1 h:
  have h2t : twoK K * t = (1 - s * s) * h := mul_div_cancel ((1 - s * s) * h) (ne_of_gt twoK_pos)
  have h8eq : ofNat K 8 = twoK K * (twoK K * twoK K) := by
    have h4 : ofNat K 4 = twoK K * twoK K := ofNat_four_eq
    have h8 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by
      have : (8 : Nat) = 4 + 4 := rfl
      rw [this, ofNat_add]
    rw [h8, h4]
    conv => rhs; unfold twoK; rw [right_distrib, OrderedField.one_mul]
    rfl
  have h4eq : ofNat K 4 = twoK K * twoK K := ofNat_four_eq
  have hscale :
      ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * gdBranch2Poly (-(s * s)) c1 h =
        ofNat K 8 * (s * s) * (t * (t * t)) +
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * (t * t) -
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * t +
        twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1 * (1 - t) := by
    unfold gdBranch2Poly
    rw [neg_neg, h1pq, h8eq, h4eq]
    let A := 1 - s * s
    change (A * (A * A)) * ((s * s) * (h * (h * h)) + twoK K * A * (h * h) - (twoK K * twoK K + c1 * A) * h + twoK K * c1) =
      twoK K * (twoK K * twoK K) * (s * s) * (t * (t * t)) +
      twoK K * (twoK K * twoK K) * (A * A) * (t * t) -
      twoK K * (twoK K * twoK K) * (A * A) * t +
      twoK K * (A * (A * A)) * c1 * (1 - t)
    have hA_h : A * h = twoK K * t := h2t.symm
    have term1 : (A * (A * A)) * ((s * s) * (h * (h * h))) =
        twoK K * (twoK K * twoK K) * (s * s) * (t * (t * t)) := by
      have ha1 : (A * (A * A)) * ((s * s) * (h * (h * h))) = (s * s) * ((A * h) * ((A * h) * (A * h))) := by ac_rfl
      rw [ha1, hA_h]; ac_rfl
    have term2 : (A * (A * A)) * (twoK K * A * (h * h)) =
        twoK K * (twoK K * twoK K) * (A * A) * (t * t) := by
      have ha2 : (A * (A * A)) * (twoK K * A * (h * h)) = twoK K * (A * A) * ((A * h) * (A * h)) := by ac_rfl
      rw [ha2, hA_h]; ac_rfl
    have term3 : (A * (A * A)) * ((twoK K * twoK K) * h) =
        twoK K * (twoK K * twoK K) * (A * A) * t := by
      have ha3 : (A * (A * A)) * ((twoK K * twoK K) * h) = (twoK K * twoK K) * (A * A) * (A * h) := by ac_rfl
      rw [ha3, hA_h]; ac_rfl
    have term4 : (A * (A * A)) * (c1 * A * h) =
        twoK K * (A * (A * A)) * c1 * t := by
      have ha4 : (A * (A * A)) * (c1 * A * h) = (A * (A * A)) * c1 * (A * h) := by ac_rfl
      rw [ha4, hA_h]; ac_rfl
    have term5 : (A * (A * A)) * (twoK K * c1) =
        twoK K * (A * (A * A)) * c1 := by ac_rfl
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               mul_one, neg_add, mul_neg]
    rw [term1, term2, term3, term4, term5]
    ac_rfl
  rw [← hscale] at hQt_pos
  have hcube_pos : 0 < (1 - s * s) * ((1 - s * s) * (1 - s * s)) :=
    OrderedField.mul_pos h1ms2 (OrderedField.mul_pos h1ms2 h1ms2)
  have hpoly_pos : 0 < gdBranch2Poly (-(s * s)) c1 h := pos_of_mul_pos_left hcube_pos hQt_pos
  rw [← gdBranch2Poly_eq, h1pq] at hpoly_pos
  have hlt := sub_pos.mp hpoly_pos
  have hdiv : h * (ofNat K 4 - twoK K * (1 - s * s) * h + -(s * s) * (h * h)) / (twoK K - (1 - s * s) * h) <
      c1 * (twoK K - (1 - s * s) * h) / (twoK K - (1 - s * s) * h) := by
    rw [div_lt_div_iff hden hden]
    exact mul_lt_mul_of_pos_right hlt hden
  have hc1 : c1 * (twoK K - (1 - s * s) * h) / (twoK K - (1 - s * s) * h) = c1 := by
    apply mul_right_cancel (ne_of_gt hden)
    rw [div_mul_cancel _ (ne_of_gt hden)]
  rw [hc1] at hdiv
  exact hdiv

/-- Combined all-`h` GD dominance theorem using Branch-1 margin + boundary-transformed cubic SOS on `t ∈ (0, 1)`. -/
theorem gd_all_h_dom_t {s c1 t0 a0 u v : K}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hb1 : twoK K - (-(s * s)) < (1 - (-(s * s))) * c1)
    (ha0 : 0 < a0) (hu : 0 < u) (hv : 0 < v)
    (hQ_id : ∀ t : K,
      ofNat K 8 * (s * s) * (t * (t * t)) +
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * (t * t) -
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * t +
        twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1 * (1 - t) =
      (ofNat K 8 * (s * s) * t + a0) * ((t - t0) * (t - t0)) + u * t + v * (1 - t)) :
    ∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1 := by
  intro h hh0 hden_lt
  have hq0 : -(s * s) ≤ 0 := by
    have h1 := neg_le_neg (sq_nonneg s)
    rw [neg_zero] at h1
    exact h1
  unfold gdOptSlope
  by_cases h1 : h ≤ 1
  · simp only [h1, ↓reduceIte]
    exact gd_branch1_dom hq0 h1 hb1
  · simp only [h1, ↓reduceIte]
    have hden' : 0 < twoK K - (1 - s * s) * h := by
      have heq : 1 + -(s * s) = 1 - s * s := (OrderedField.sub_eq_add_neg 1 (s * s)).symm
      rw [heq] at hden_lt
      exact sub_pos.mpr hden_lt
    exact gd_branch2_t_sos_dom hs0 hs1 hh0 hden' ha0 hu hv hQ_id

end ConstantGD

/-! ## Section 3: Exact Finite-Horizon Minimum `finMin` & Abstract Bounded-Horizon Telescoping -/

section FinMin

variable {K : Type u} [OrderedField K]

/-- Pure-kernel finite-horizon minimum `min_{0 ≤ k ≤ N} u(k)` over any `[OrderedField K]`. -/
noncomputable def finMin (u : Nat → K) : Nat → K
  | 0 => u 0
  | n + 1 =>
    let _ := Classical.propDecidable (finMin u n ≤ u (n + 1))
    if finMin u n ≤ u (n + 1) then finMin u n else u (n + 1)

/-- `finMin u N` is a lower bound on EVERY element `u k` with `k ≤ N`. -/
theorem finMin_le (u : Nat → K) (N : Nat) : ∀ k : Nat, k ≤ N → finMin u N ≤ u k := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact OrderedField.le_refl (u 0)
  | succ n ih =>
    intro k hk
    unfold finMin
    by_cases hle : finMin u n ≤ u (n + 1)
    · simp only [hle, ↓reduceIte]
      by_cases hkn : k ≤ n
      · exact ih k hkn
      · have hkeq : k = n + 1 := by omega
        subst hkeq; exact hle
    · simp only [hle, ↓reduceIte]
      have hgt : u (n + 1) ≤ finMin u n := by
        rcases OrderedField.le_total (finMin u n) (u (n + 1)) with h1 | h2
        · exact absurd h1 hle
        · exact h2
      by_cases hkn : k ≤ n
      · exact OrderedField.le_trans hgt (ih k hkn)
      · have hkeq : k = n + 1 := by omega
        subst hkeq; exact OrderedField.le_refl (u (n + 1))

/-- `finMin u N` is attained at some finite index `k ≤ N`. -/
theorem exists_finMin (u : Nat → K) (N : Nat) : ∃ k : Nat, k ≤ N ∧ finMin u N = u k := by
  induction N with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ n ih =>
    unfold finMin
    by_cases hle : finMin u n ≤ u (n + 1)
    · simp only [hle, ↓reduceIte]
      obtain ⟨k, hkn, hk_eq⟩ := ih
      exact ⟨k, Nat.le_succ_of_le hkn, hk_eq⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨n + 1, Nat.le_refl (n + 1), rfl⟩

/-- If every `u k ≥ 0` for `k ≤ N`, then `0 ≤ finMin u N`. -/
theorem finMin_nonneg {u : Nat → K} {N : Nat} (hu : ∀ k : Nat, k ≤ N → 0 ≤ u k) :
    0 ≤ finMin u N := by
  obtain ⟨k, hk, hkeq⟩ := exists_finMin u N
  rw [hkeq]
  exact hu k hk

end FinMin

section Telescoping

variable {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]

/-- General finite-horizon telescoping lemma for any potential sequence `V : Nat → K` with uniform
    per-block drop `δ` across blocks `m = 0, ..., M - 1`. -/
theorem potential_telescope {V : Nat → K} {δ : K} (M : Nat)
    (hstep : ∀ m : Nat, m < M → δ ≤ V m - V (m + 1)) :
    ofNat K M * δ ≤ V 0 - V M := by
  induction M with
  | zero =>
    simp only [ofNat, zero_mul, sub_self]
    exact OrderedField.le_refl 0
  | succ m ih =>
    simp only [ofNat, right_distrib, OrderedField.one_mul]
    have hprev := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hsum := add_le_add hprev (hstep m (Nat.lt_succ_self m))
    have htele : (V 0 - V m) + (V m - V (m + 1)) = V 0 - V (m + 1) := by
      simp only [OrderedField.sub_eq_add_neg]
      have hre : (V 0 + -(V m)) + (V m + -(V (m + 1))) =
          (V 0 + -(V (m + 1))) + (-(V m) + V m) := by ac_rfl
      rw [hre, neg_add_cancel, add_zero]
    rw [htele] at hsum
    exact hsum

/-- Steady-state periodic Lyapunov bound (`∀ M`): if `0 ≤ V M` and `V m - V (m+1) ≥ w * gmin`
    for `m < M`, then `V 0 ≥ M * w * gmin`. -/
theorem periodic_lyapunov_steady {V : Nat → K} {w gmin : K} (M : Nat)
    (hV_M : 0 ≤ V M)
    (hstep : ∀ m : Nat, m < M → w * gmin ≤ V m - V (m + 1)) :
    ofNat K M * (w * gmin) ≤ V 0 := by
  have htele := potential_telescope M hstep
  have hle : V 0 - V M ≤ V 0 := by
    have h1 := add_le_add_right (neg_le_neg hV_M) (V 0)
    rw [neg_zero, OrderedField.zero_add, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg] at h1
    exact h1
  exact OrderedField.le_trans htele hle

/-- Periodic GD finite-horizon block telescoping (`NoLB` and `WithLB`):
    Given `V m = (f (x (m*T)) - f_star) + p * ‖g (x (m*T))‖²` with `p ≥ 0`, terminal lower bound
    `gmin ≤ ‖g (x (M*T))‖²`, and per-period drop `V m - V (m+1) ≥ v_sum * gmin` for `m < M`:
    - `NoLB`:   `(p + M * v_sum) * gmin ≤ (f (x 0) - f_star) + p * ‖g (x 0)‖²`
    - `WithLB`: `(1/2 + p + M * v_sum) * gmin ≤ (f (x 0) - f_star) + p * ‖g (x 0)‖²` -/
theorem periodic_gd_telescope_no_lb {T : Nat} {f : E → K} {g : E → E} {x : Nat → E}
    {f_star p v_sum gmin : K} (M : Nat)
    (hlb : GlobalLBUpTo f x f_star (M * T)) (hp : 0 ≤ p)
    (hgmin_end : gmin ≤ nsq (g (x (M * T))))
    (hblock : ∀ m : Nat, m < M → v_sum * gmin ≤
      (f (x (m * T)) - f (x ((m + 1) * T))) + p * (nsq (g (x (m * T))) - nsq (g (x ((m + 1) * T))))) :
    (p + ofNat K M * v_sum) * gmin ≤ (f (x 0) - f_star) + p * nsq (g (x 0)) := by
  let V : Nat → K := fun m => (f (x (m * T)) - f_star) + p * nsq (g (x (m * T)))
  have hstep : ∀ m : Nat, m < M → v_sum * gmin ≤ V m - V (m + 1) := by
    intro m hm
    have heq : V m - V (m + 1) =
        (f (x (m * T)) - f (x ((m + 1) * T))) + p * (nsq (g (x (m * T))) - nsq (g (x ((m + 1) * T)))) := by
      simp only [V, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
      have hcancel : f_star + -f_star = 0 := OrderedField.add_neg_cancel _
      have hre : (f (x (m * T)) + -f_star + p * nsq (g (x (m * T)))) +
            (-(f (x ((m + 1) * T))) + f_star + -(p * nsq (g (x ((m + 1) * T))))) =
          (f (x (m * T)) + -(f (x ((m + 1) * T))) +
            (p * nsq (g (x (m * T))) + -(p * nsq (g (x ((m + 1) * T)))))) +
          (f_star + -f_star) := by ac_rfl
      rw [hre, hcancel, add_zero]
    rw [heq]
    exact hblock m hm
  have htele := potential_telescope M hstep
  have hVM : p * gmin ≤ V M := by
    have hfM : 0 ≤ f (x (M * T)) - f_star := sub_nonneg.mpr (hlb (M * T) (Nat.le_refl _))
    have hpM : p * gmin ≤ p * nsq (g (x (M * T))) := mul_le_mul_of_nonneg_left hgmin_end hp
    have hsum := add_le_add hfM hpM
    rw [OrderedField.zero_add] at hsum
    exact hsum
  have hcomb := add_le_add hVM htele
  have hrhs : V M + (V 0 - V M) = V 0 := by
    rw [OrderedField.add_comm, sub_add_cancel]
  rw [hrhs] at hcomb
  have hV0 : V 0 = (f (x 0) - f_star) + p * nsq (g (x 0)) := by simp [V]
  rw [hV0] at hcomb
  have hlhs : (p + ofNat K M * v_sum) * gmin = p * gmin + ofNat K M * (v_sum * gmin) := by
    rw [right_distrib, OrderedField.mul_assoc]
  rw [hlhs]
  exact hcomb

theorem periodic_gd_telescope_with_lb {T : Nat} {f : E → K} {g : E → E} {x : Nat → E}
    {f_star p v_sum gmin : K} (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M * T)) (hp : 0 ≤ p)
    (hgmin_end : gmin ≤ nsq (g (x (M * T))))
    (hblock : ∀ m : Nat, m < M → v_sum * gmin ≤
      (f (x (m * T)) - f (x ((m + 1) * T))) + p * (nsq (g (x (m * T))) - nsq (g (x ((m + 1) * T))))) :
    (1 / twoK K + p + ofNat K M * v_sum) * gmin ≤ (f (x 0) - f_star) + p * nsq (g (x 0)) := by
  let V : Nat → K := fun m => (f (x (m * T)) - f_star) + p * nsq (g (x (m * T)))
  have hstep : ∀ m : Nat, m < M → v_sum * gmin ≤ V m - V (m + 1) := by
    intro m hm
    have heq : V m - V (m + 1) =
        (f (x (m * T)) - f (x ((m + 1) * T))) + p * (nsq (g (x (m * T))) - nsq (g (x ((m + 1) * T)))) := by
      simp only [V, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
      have hcancel : f_star + -f_star = 0 := OrderedField.add_neg_cancel _
      have hre : (f (x (m * T)) + -f_star + p * nsq (g (x (m * T)))) +
            (-(f (x ((m + 1) * T))) + f_star + -(p * nsq (g (x ((m + 1) * T))))) =
          (f (x (m * T)) + -(f (x ((m + 1) * T))) +
            (p * nsq (g (x (m * T))) + -(p * nsq (g (x ((m + 1) * T)))))) +
          (f_star + -f_star) := by ac_rfl
      rw [hre, hcancel, add_zero]
    rw [heq]
    exact hblock m hm
  have htele := potential_telescope M hstep
  have hVM : (1 / twoK K + p) * gmin ≤ V M := by
    have hfM : (1 / twoK K) * gmin ≤ f (x (M * T)) - f_star :=
      OrderedField.le_trans
        (mul_le_mul_of_nonneg_left hgmin_end (div_nonneg (le_of_lt OrderedField.zero_lt_one) twoK_pos))
        (hlb (M * T) (Nat.le_refl _))
    have hpM : p * gmin ≤ p * nsq (g (x (M * T))) := mul_le_mul_of_nonneg_left hgmin_end hp
    rw [right_distrib]
    exact add_le_add hfM hpM
  have hcomb := add_le_add hVM htele
  have hrhs : V M + (V 0 - V M) = V 0 := by rw [OrderedField.add_comm, sub_add_cancel]
  rw [hrhs] at hcomb
  have hV0 : V 0 = (f (x 0) - f_star) + p * nsq (g (x 0)) := by simp [V]
  rw [hV0] at hcomb
  have hlhs : (1 / twoK K + p + ofNat K M * v_sum) * gmin =
      (1 / twoK K + p) * gmin + ofNat K M * (v_sum * gmin) := by
    rw [right_distrib, OrderedField.mul_assoc]
  rw [hlhs]
  exact hcomb

/-- Direct `S_init` periodic Heavy-Ball finite-horizon telescoping (`NoLB`, `M ≥ 1`, `N = M*T + 1`)
    with EXPLICIT zero-weight-slack check `0 ≤ v0 - c_g0` and `0 ≤ v1 - c_g1`, touching only
    blocks `0 ≤ m < M` and terminal potential `V M`! -/
theorem periodic_hb_direct_no_lb {T : Nat} (hT : 0 < T)
    {V : Nat → K} {f0 f_star c_g0 c_g1 v0 v1 v_rest gmin : K} {g0 g1 : E}
    {M : Nat} (hM : 1 ≤ M)
    (hV_M : 0 ≤ V M)
    (hinit : V 0 ≤ (f0 - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1)
    (hblock0 : v0 * nsq g0 + v1 * nsq g1 + v_rest * gmin ≤ V 0 - V 1)
    (hblock_rest : ∀ m : Nat, 1 ≤ m → m < M → (v0 + v1 + v_rest) * gmin ≤ V m - V (m + 1))
    (hw0 : 0 ≤ v0 - c_g0) (hw1 : 0 ≤ v1 - c_g1)
    (hg0 : gmin ≤ nsq g0) (hg1 : gmin ≤ nsq g1) :
    let v_sum := v0 + v1 + v_rest
    let c1 := twoK K * v_sum / ofNat K T
    let c0_no := -c1 - twoK K * (c_g0 + c_g1)
    (c0_no + c1 * ofNat K (M * T + 1)) * gmin ≤ twoK K * (f0 - f_star) := by
  intro v_sum c1 c0_no
  -- Step 1: First block + init gives (v_sum - c_g0 - c_g1) * gmin ≤ (f0 - f_star) - V 1
  have hfirst : (v_sum - c_g0 - c_g1) * gmin ≤ (f0 - f_star) - V 1 := by
    have h1 : (v0 - c_g0) * gmin ≤ (v0 - c_g0) * nsq g0 := mul_le_mul_of_nonneg_left hg0 hw0
    have h2 : (v1 - c_g1) * gmin ≤ (v1 - c_g1) * nsq g1 := mul_le_mul_of_nonneg_left hg1 hw1
    have hcomb1 : (v0 - c_g0) * nsq g0 + (v1 - c_g1) * nsq g1 + v_rest * gmin ≤ (f0 - f_star) - V 1 := by
      have hs := add_le_add hblock0 hinit
      have hre : (v0 * nsq g0 + v1 * nsq g1 + v_rest * gmin) + V 0 ≤
          (V 0 - V 1) + ((f0 - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1) := hs
      have hsub := add_le_add_right hre (-(V 0) + -(c_g0 * nsq g0) + -(c_g1 * nsq g1))
      have hl : (v0 * nsq g0 + v1 * nsq g1 + v_rest * gmin) + V 0 +
            (-(V 0) + -(c_g0 * nsq g0) + -(c_g1 * nsq g1)) =
          (v0 - c_g0) * nsq g0 + (v1 - c_g1) * nsq g1 + v_rest * gmin := by
        simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_mul]
        have hV0 : V 0 + -(V 0) = 0 := OrderedField.add_neg_cancel _
        have hr : (v0 * nsq g0 + v1 * nsq g1 + v_rest * gmin) + V 0 +
              (-(V 0) + -(c_g0 * nsq g0) + -(c_g1 * nsq g1)) =
            (v0 * nsq g0 + -(c_g0 * nsq g0)) + (v1 * nsq g1 + -(c_g1 * nsq g1)) + v_rest * gmin +
              (V 0 + -(V 0)) := by ac_rfl
        rw [hr, hV0, add_zero]
      have hr : (V 0 - V 1) + ((f0 - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1) +
            (-(V 0) + -(c_g0 * nsq g0) + -(c_g1 * nsq g1)) =
          (f0 - f_star) - V 1 := by
        simp only [OrderedField.sub_eq_add_neg]
        have hV0 : V 0 + -(V 0) = 0 := OrderedField.add_neg_cancel _
        have hc0 : c_g0 * nsq g0 + -(c_g0 * nsq g0) = 0 := OrderedField.add_neg_cancel _
        have hc1 : c_g1 * nsq g1 + -(c_g1 * nsq g1) = 0 := OrderedField.add_neg_cancel _
        have ha : (V 0 + -(V 1)) + (f0 + -f_star + c_g0 * nsq g0 + c_g1 * nsq g1) +
              (-(V 0) + -(c_g0 * nsq g0) + -(c_g1 * nsq g1)) =
            (f0 + -f_star + -(V 1)) +
              ((V 0 + -(V 0)) + (c_g0 * nsq g0 + -(c_g0 * nsq g0)) + (c_g1 * nsq g1 + -(c_g1 * nsq g1))) := by ac_rfl
        rw [ha, hV0, hc0, hc1, add_zero, add_zero, add_zero]
      rw [hl, hr] at hsub
      exact hsub
    have hsum12 := add_le_add (add_le_add h1 h2) (OrderedField.le_refl (v_rest * gmin))
    have hlhs_eq : (v_sum - c_g0 - c_g1) * gmin =
        (v0 - c_g0) * gmin + (v1 - c_g1) * gmin + v_rest * gmin := by
      simp only [v_sum, OrderedField.sub_eq_add_neg, right_distrib, neg_mul]
      ac_rfl
    rw [hlhs_eq]
    exact OrderedField.le_trans hsum12 hcomb1
  -- Step 2: Telescope remaining M - 1 blocks from m = 1 to M - 1:
  have htail : ofNat K (M - 1) * (v_sum * gmin) ≤ V 1 - V M := by
    let W : Nat → K := fun k => V (k + 1)
    have hW : ∀ k : Nat, k < M - 1 → v_sum * gmin ≤ W k - W (k + 1) := by
      intro k hk; exact hblock_rest (k + 1) (by omega) (by omega)
    have ht := potential_telescope (M - 1) hW
    have hM_eq : (M - 1) + 1 = M := by omega
    simp only [W, Nat.zero_add, hM_eq] at ht
    exact ht
  -- Step 3: Combine hfirst, htail, and 0 ≤ V M:
  have htot := add_le_add hfirst htail
  have htele : ((f0 - f_star) - V 1) + (V 1 - V M) = (f0 - f_star) - V M := by
    simp only [OrderedField.sub_eq_add_neg]
    have hV1 : -(V 1) + V 1 = 0 := neg_add_cancel _
    have ha : (f0 + -f_star + -(V 1)) + (V 1 + -(V M)) = (f0 + -f_star + -(V M)) + (-(V 1) + V 1) := by ac_rfl
    rw [ha, hV1, add_zero]
  rw [htele] at htot
  have hle_f : (f0 - f_star) - V M ≤ f0 - f_star := by
    have h1 := add_le_add_right (neg_le_neg hV_M) (f0 - f_star)
    rw [neg_zero, OrderedField.zero_add, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg] at h1
    exact h1
  have hraw := OrderedField.le_trans htot hle_f
  have hscaled := mul_le_mul_of_nonneg_left hraw (le_of_lt twoK_pos)
  have hcoeff_eq :
      (c0_no + c1 * ofNat K (M * T + 1)) * gmin =
        twoK K * ((v_sum - c_g0 - c_g1) * gmin + ofNat K (M - 1) * (v_sum * gmin)) := by
    have hM1 : ofNat K M = ofNat K (M - 1) + 1 := by
      have hm : M = (M - 1) + 1 := by omega
      conv => lhs; rw [hm]
      rfl
    have hMT : ofNat K (M * T + 1) = ofNat K M * ofNat K T + 1 := by
      rw [ofNat_add, ofNat_mul]
      show ofNat K M * ofNat K T + (0 + 1) = ofNat K M * ofNat K T + 1
      rw [OrderedField.zero_add]
    have hc1T : c1 * ofNat K T = twoK K * v_sum :=
      div_mul_cancel (twoK K * v_sum) (ofNat_ne_zero hT)
    have hc1_eval : c0_no + c1 * ofNat K (M * T + 1) =
        twoK K * (ofNat K M * v_sum - c_g0 - c_g1) := by
      simp only [c0_no]
      rw [hMT, OrderedField.left_distrib c1, mul_one,
          OrderedField.mul_comm (ofNat K M) (ofNat K T),
          ← OrderedField.mul_assoc c1 (ofNat K T) (ofNat K M), hc1T]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add]
      have hc1_c : -c1 + c1 = 0 := neg_add_cancel _
      have hm : twoK K * v_sum * ofNat K M = twoK K * (ofNat K M * v_sum) := by ac_rfl
      rw [hm]
      have hre : (-c1 + (-(twoK K * c_g0) + -(twoK K * c_g1))) +
            (twoK K * (ofNat K M * v_sum) + c1) =
          (twoK K * (ofNat K M * v_sum) + -(twoK K * c_g0) + -(twoK K * c_g1)) + (-c1 + c1) := by ac_rfl
      rw [hre, hc1_c, add_zero]
    rw [hc1_eval, hM1]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               OrderedField.one_mul, mul_neg, neg_mul]
    ac_rfl
  rw [hcoeff_eq]
  exact hscaled

/-- Direct `S_init` periodic Heavy-Ball finite-horizon telescoping (`WithLB`, `M ≥ 1`, `N = M*T + 1`):
    adds `+1` to `c0_no` via `V M ≥ (1/2) * gmin` (from `DescentLB` at the terminal iterate)! -/
theorem periodic_hb_direct_with_lb {T : Nat} (hT : 0 < T)
    {V : Nat → K} {f0 f_star c_g0 c_g1 v0 v1 v_rest gmin : K} {g0 g1 : E}
    {M : Nat} (hM : 1 ≤ M)
    (hV_M : (1 / twoK K) * gmin ≤ V M)
    (hinit : V 0 ≤ (f0 - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1)
    (hblock0 : v0 * nsq g0 + v1 * nsq g1 + v_rest * gmin ≤ V 0 - V 1)
    (hblock_rest : ∀ m : Nat, 1 ≤ m → m < M → (v0 + v1 + v_rest) * gmin ≤ V m - V (m + 1))
    (hw0 : 0 ≤ v0 - c_g0) (hw1 : 0 ≤ v1 - c_g1)
    (hg0 : gmin ≤ nsq g0) (hg1 : gmin ≤ nsq g1) :
    let v_sum := v0 + v1 + v_rest
    let c1 := twoK K * v_sum / ofNat K T
    let c0_lb := -c1 - twoK K * (c_g0 + c_g1) + 1
    (c0_lb + c1 * ofNat K (M * T + 1)) * gmin ≤ twoK K * (f0 - f_star) := by
  intro v_sum c1 c0_lb
  let shift := (1 / twoK K) * gmin
  let V' : Nat → K := fun m => V m - shift
  have hV'_M : 0 ≤ V' M := sub_nonneg.mpr hV_M
  have hinit' : V' 0 ≤ ((f0 - shift) - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1 := by
    have h1 := add_le_add_right hinit (-shift)
    have hl : V 0 + -shift = V' 0 := (OrderedField.sub_eq_add_neg _ _).symm
    have hr : (f0 - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1 + -shift =
        ((f0 - shift) - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1 := by
      simp only [OrderedField.sub_eq_add_neg]; ac_rfl
    rw [hl, hr] at h1
    exact h1
  have hdiff : ∀ a b, V' a - V' b = V a - V b := by
    intro a b
    simp only [V', OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    have hc : -shift + shift = 0 := neg_add_cancel _
    have hr : V a + -shift + (-(V b) + shift) = (V a + -(V b)) + (-shift + shift) := by ac_rfl
    rw [hr, hc, add_zero]
  have hno := periodic_hb_direct_no_lb hT hM hV'_M hinit'
    (by rw [hdiff]; exact hblock0)
    (fun m hm1 hmM => by rw [hdiff]; exact hblock_rest m hm1 hmM)
    hw0 hw1 hg0 hg1
  have h2shift : twoK K * shift = gmin := by
    unfold shift
    rw [← OrderedField.mul_assoc, mul_div_cancel 1 (ne_of_gt twoK_pos), OrderedField.one_mul]
  have hadd := add_le_add_right hno (twoK K * shift)
  have hrhs_eq : twoK K * (f0 - shift - f_star) + twoK K * shift = twoK K * (f0 - f_star) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have hc : -(twoK K * shift) + twoK K * shift = 0 := neg_add_cancel _
    have hr : twoK K * f0 + -(twoK K * shift) + -(twoK K * f_star) + twoK K * shift =
        twoK K * f0 + -(twoK K * f_star) + (-(twoK K * shift) + twoK K * shift) := by ac_rfl
    rw [hr, hc, add_zero]
  have hlhs_eq : (-c1 - twoK K * (c_g0 + c_g1) + c1 * ofNat K (M * T + 1)) * gmin + twoK K * shift =
      (c0_lb + c1 * ofNat K (M * T + 1)) * gmin := by
    rw [h2shift]
    simp only [c0_lb, right_distrib, OrderedField.one_mul, OrderedField.sub_eq_add_neg]
    ac_rfl
  rw [hlhs_eq, hrhs_eq] at hadd
  exact hadd

/-- Unconditional ALL-INTEGER finite-horizon periodic Heavy-Ball bound (`NoLB`, `∀ N ≥ T + 1`,
    ALL residue classes mod `T`!): setting `M = (N - 1) / T ≥ 1` and `N' = M*T + 1 ≤ N`,
    touches only blocks `m < M` and terminal potential `V M`. -/
theorem periodic_hb_direct_all_N_no_lb {T : Nat} (hT : 0 < T)
    {V : Nat → K} {f0 f_star c_g0 c_g1 v0 v1 v_rest gmin : K} {g0 g1 : E}
    {N : Nat} (hN : T + 1 ≤ N)
    (hV_M : 0 ≤ V ((N - 1) / T))
    (hinit : V 0 ≤ (f0 - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1)
    (hblock0 : v0 * nsq g0 + v1 * nsq g1 + v_rest * gmin ≤ V 0 - V 1)
    (hblock_rest : ∀ m : Nat, 1 ≤ m → m < (N - 1) / T → (v0 + v1 + v_rest) * gmin ≤ V m - V (m + 1))
    (hw0 : 0 ≤ v0 - c_g0) (hw1 : 0 ≤ v1 - c_g1)
    (hg0 : gmin ≤ nsq g0) (hg1 : gmin ≤ nsq g1)
    (hvsum_nn : 0 ≤ v0 + v1 + v_rest) (hgmin_nn : 0 ≤ gmin) :
    let v_sum := v0 + v1 + v_rest
    let c1 := twoK K * v_sum / ofNat K T
    let c0_all_no := (-c1 - twoK K * (c_g0 + c_g1)) - ofNat K (T - 1) * c1
    (c0_all_no + c1 * ofNat K N) * gmin ≤ twoK K * (f0 - f_star) := by
  intro v_sum c1 c0_all_no
  let M := (N - 1) / T
  have hM : 1 ≤ M := by
    have h1 : T ≤ N - 1 := by omega
    exact Nat.div_pos h1 hT
  have haligned := periodic_hb_direct_no_lb hT hM hV_M hinit hblock0 hblock_rest hw0 hw1 hg0 hg1
  have hdiv_eq : (N - 1) = M * T + (N - 1) % T := by
    have := (Nat.div_add_mod (N - 1) T).symm
    rw [Nat.mul_comm] at this
    exact this
  have hmod_lt : (N - 1) % T < T := Nat.mod_lt (N - 1) hT
  have hle_nat : N ≤ (M * T + 1) + (T - 1) := by omega
  have hle_K : ofNat K N ≤ ofNat K (M * T + 1) + ofNat K (T - 1) := by
    rw [← ofNat_add]
    have hsub_nat : (M * T + 1) + (T - 1) = N + (((M * T + 1) + (T - 1)) - N) := by omega
    rw [hsub_nat, ofNat_add]
    have hnn := ofNat_nonneg (K := K) (((M * T + 1) + (T - 1)) - N)
    have hadd := OrderedField.add_le_add_left hnn (ofNat K N)
    rw [add_zero] at hadd; exact hadd
  have hc1_nn : 0 ≤ c1 := div_nonneg (OrderedField.mul_nonneg (le_of_lt twoK_pos) hvsum_nn) (ofNat_pos hT)
  have hcoeff_le : c0_all_no + c1 * ofNat K N ≤ (-c1 - twoK K * (c_g0 + c_g1)) + c1 * ofNat K (M * T + 1) := by
    have hm := mul_le_mul_of_nonneg_left hle_K hc1_nn
    rw [OrderedField.left_distrib] at hm
    have hsub := add_le_add_right hm (-(c1 * ofNat K (T - 1)))
    have hrhs_s : c1 * ofNat K (M * T + 1) + c1 * ofNat K (T - 1) + -(c1 * ofNat K (T - 1)) =
        c1 * ofNat K (M * T + 1) := by
      rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
    rw [hrhs_s] at hsub
    have hadd := OrderedField.add_le_add_left hsub (-c1 - twoK K * (c_g0 + c_g1))
    have hlhs_s : (-c1 - twoK K * (c_g0 + c_g1)) + (c1 * ofNat K N + -(c1 * ofNat K (T - 1))) =
        c0_all_no + c1 * ofNat K N := by
      simp only [c0_all_no, OrderedField.sub_eq_add_neg]
      have hcm : ofNat K (T - 1) * c1 = c1 * ofNat K (T - 1) := OrderedField.mul_comm _ _
      rw [hcm]; ac_rfl
    rw [hlhs_s] at hadd; exact hadd
  exact OrderedField.le_trans (mul_le_mul_of_nonneg_right hcoeff_le hgmin_nn) haligned

/-- Unconditional ALL-INTEGER finite-horizon periodic Heavy-Ball bound (`WithLB`, `∀ N ≥ T + 1`,
    ALL residue classes mod `T`!): exact intercept `c0_all_lb = c0_lb - (T - 1)*c1`. -/
theorem periodic_hb_direct_all_N_with_lb {T : Nat} (hT : 0 < T)
    {V : Nat → K} {f0 f_star c_g0 c_g1 v0 v1 v_rest gmin : K} {g0 g1 : E}
    {N : Nat} (hN : T + 1 ≤ N)
    (hV_M : (1 / twoK K) * gmin ≤ V ((N - 1) / T))
    (hinit : V 0 ≤ (f0 - f_star) + c_g0 * nsq g0 + c_g1 * nsq g1)
    (hblock0 : v0 * nsq g0 + v1 * nsq g1 + v_rest * gmin ≤ V 0 - V 1)
    (hblock_rest : ∀ m : Nat, 1 ≤ m → m < (N - 1) / T → (v0 + v1 + v_rest) * gmin ≤ V m - V (m + 1))
    (hw0 : 0 ≤ v0 - c_g0) (hw1 : 0 ≤ v1 - c_g1)
    (hg0 : gmin ≤ nsq g0) (hg1 : gmin ≤ nsq g1)
    (hvsum_nn : 0 ≤ v0 + v1 + v_rest) (hgmin_nn : 0 ≤ gmin) :
    let v_sum := v0 + v1 + v_rest
    let c1 := twoK K * v_sum / ofNat K T
    let c0_all_lb := (-c1 - twoK K * (c_g0 + c_g1) + 1) - ofNat K (T - 1) * c1
    (c0_all_lb + c1 * ofNat K N) * gmin ≤ twoK K * (f0 - f_star) := by
  intro v_sum c1 c0_all_lb
  let M := (N - 1) / T
  have hM : 1 ≤ M := Nat.div_pos (by omega : T ≤ N - 1) hT
  have haligned := periodic_hb_direct_with_lb hT hM hV_M hinit hblock0 hblock_rest hw0 hw1 hg0 hg1
  have hdiv_eq : (N - 1) = M * T + (N - 1) % T := by
    have := (Nat.div_add_mod (N - 1) T).symm; rw [Nat.mul_comm] at this; exact this
  have hmod_lt : (N - 1) % T < T := Nat.mod_lt (N - 1) hT
  have hle_nat : N ≤ (M * T + 1) + (T - 1) := by omega
  have hle_K : ofNat K N ≤ ofNat K (M * T + 1) + ofNat K (T - 1) := by
    rw [← ofNat_add]
    have hsub_nat : (M * T + 1) + (T - 1) = N + (((M * T + 1) + (T - 1)) - N) := by omega
    rw [hsub_nat, ofNat_add]
    have hadd := OrderedField.add_le_add_left (ofNat_nonneg (K := K) (((M * T + 1) + (T - 1)) - N)) (ofNat K N)
    rw [add_zero] at hadd; exact hadd
  have hc1_nn : 0 ≤ c1 := div_nonneg (OrderedField.mul_nonneg (le_of_lt twoK_pos) hvsum_nn) (ofNat_pos hT)
  have hcoeff_le : c0_all_lb + c1 * ofNat K N ≤ (-c1 - twoK K * (c_g0 + c_g1) + 1) + c1 * ofNat K (M * T + 1) := by
    have hm := mul_le_mul_of_nonneg_left hle_K hc1_nn
    rw [OrderedField.left_distrib] at hm
    have hsub := add_le_add_right hm (-(c1 * ofNat K (T - 1)))
    have hrhs_s : c1 * ofNat K (M * T + 1) + c1 * ofNat K (T - 1) + -(c1 * ofNat K (T - 1)) =
        c1 * ofNat K (M * T + 1) := by
      rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
    rw [hrhs_s] at hsub
    have hadd := OrderedField.add_le_add_left hsub (-c1 - twoK K * (c_g0 + c_g1) + 1)
    have hlhs_s : (-c1 - twoK K * (c_g0 + c_g1) + 1) + (c1 * ofNat K N + -(c1 * ofNat K (T - 1))) =
        c0_all_lb + c1 * ofNat K N := by
      simp only [c0_all_lb, OrderedField.sub_eq_add_neg]
      have hcm : ofNat K (T - 1) * c1 = c1 * ofNat K (T - 1) := OrderedField.mul_comm _ _
      rw [hcm]; ac_rfl
    rw [hlhs_s] at hadd; exact hadd
  exact OrderedField.le_trans (mul_le_mul_of_nonneg_right hcoeff_le hgmin_nn) haligned

/-- Exact integer crossover monotonicity: if `c_gd < c1` and `1 + c_gd * N0 < c0_lb + c1 * N0`,
    then `1 + c_gd * N < c0_lb + c1 * N` for EVERY `N ≥ N0`. -/
theorem crossover_beats_gd {c_gd c1 c0_lb : K} {N0 : Nat}
    (hslope : c_gd < c1)
    (hcross : 1 + c_gd * ofNat K N0 < c0_lb + c1 * ofNat K N0) :
    ∀ N : Nat, N0 ≤ N → 1 + c_gd * ofNat K N < c0_lb + c1 * ofNat K N := by
  intro N hN
  have hsplit : N = N0 + (N - N0) := (Nat.add_sub_of_le hN).symm
  rw [hsplit, ofNat_add, OrderedField.left_distrib, OrderedField.left_distrib]
  have htail : c_gd * ofNat K (N - N0) ≤ c1 * ofNat K (N - N0) :=
    mul_le_mul_of_nonneg_right (le_of_lt hslope) (ofNat_nonneg (N - N0))
  have hcomb := add_lt_add_of_lt_of_le hcross htail
  have hl : (1 + c_gd * ofNat K N0) + c_gd * ofNat K (N - N0) =
      1 + (c_gd * ofNat K N0 + c_gd * ofNat K (N - N0)) := by ac_rfl
  have hr : (c0_lb + c1 * ofNat K N0) + c1 * ofNat K (N - N0) =
      c0_lb + (c1 * ofNat K N0 + c1 * ofNat K (N - N0)) := by ac_rfl
  rw [hl, hr] at hcomb
  exact hcomb

end Telescoping

end NonconvexCyclicPEP
