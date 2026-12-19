import NonconvexCyclicPEP.SmoothClass

/-!
# Continuum Theorem II: Full-Continuum `∀ q ∈ [-1, 0)` Heavy-Ball Dominance (ZERO GAP)

100% pure-kernel Lean 4.37.0 proof (zero Mathlib, zero `native_decide`) covering the
ENTIRE curvature interval `s = √(-q) ∈ (0, 1]` (i.e. EVERY `q = -s^2 ∈ [-1, 0)`) across
4 abutting rational polynomial patches:
  - `Patch0` (`s ∈ (0, 1/7]`): fixed `(α, β) = (19/10, 4/25)` + order-2 vanishing-margin blow-up
  - `Patch1` (`s ∈ [1/7, 1/3]`): degree-1 stepsizes + degree-2 certificate polynomials
  - `Patch2` (`s ∈ [1/3, 7/10]`): degree-1 stepsizes + degree-2 certificate polynomials
  - `Patch3` (`s ∈ [7/10, 1]`): degree-2 stepsizes + degree-3 certificate polynomials
All 84/84 exact univariate polynomials (21 per patch: 5 multipliers, `cf`, `1-cf`,
3 gradient weights, 3×3 Sylvester minors of `P`, 4×4 Sylvester minors of `(1+s^2)S_step`,
Branch-1 GD margin, and 3 cubic SOS GD-dominance polynomials) are certified strictly
positive together with exact polynomial identities linking them to `(α, β, P, λ, v)`.
-/

namespace NonconvexCyclicPEP.ContinuumHeavyBall

private theorem zero_div_one_eq_zero {K : Type u} [OrderedField K] :
    ofInt K 0 / ofInt K 1 = (0 : K) := by
  have h1 : (0 : K) < ofInt K 1 := ofInt_pos (by decide)
  apply mul_right_cancel (ne_of_gt h1)
  rw [div_mul_cancel _ (ne_of_gt h1), zero_mul, ofInt_zero]

/-! ## Generic Pure-Kernel 1-Step Heavy-Ball Symbolic Matrix Reconstruction & Trajectory Engine -/

/-- Exact Lyapunov potential `Φ(k) = cf*(f(x_k) - f_star) + (1 - cf)*(f(x_{k+1}) - f_star) + u_k^T P u_k`
    for a 1-step Heavy-Ball continuum certificate. -/
def hb1ContPot {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (cf P0 P1 P2 P3 P4 P5 : K) (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (k : Nat) : K :=
  cf * (f (x k) - f_star) + (1 - cf) * (f (x (k + 1)) - f_star) +
  quad3 P0 P1 P2 P3 P4 P5 (x (k + 1) - x k) (g (x k)) (g (x (k + 1)))

/-- Exact closed-form symmetric entries of `2 * S_sc(q, α, β, P, λ, v)` for 1-step Heavy-Ball. -/
def hb1S2_00 {K : Type u} [OrderedField K] (q b P0 l0 l1 l2 l3 l5 : K) : K :=
  twoK K * (1 - q) * (1 - b * b) * P0 + q * (l0 + l1 + (b * b) * (l2 + l3) + ((b + 1) * (b + 1)) * l5)
def hb1S2_01 {K : Type u} [OrderedField K] (q b P1 l0 l1 l5 : K) : K :=
  twoK K * (1 - q) * P1 + q * l0 + l1 + (b + 1) * l5
def hb1S2_02 {K : Type u} [OrderedField K] (q a b P0 P1 P2 l0 l1 l2 l3 l5 : K) : K :=
  twoK K * (1 - q) * (a * b * P0 - b * P1 + P2) - l0 - q * l1 +
  q * b * (1 - a) * l2 + b * (1 - q * a) * l3 - q * a * (b + 1) * l5
def hb1S2_03 {K : Type u} [OrderedField K] (q b P2 l2 l3 l5 : K) : K :=
  -(twoK K * (1 - q) * b * P2) - b * l2 - q * b * l3 - q * (b + 1) * l5
def hb1S2_11 {K : Type u} [OrderedField K] (q P3 v0 l0 l1 l5 : K) : K :=
  twoK K * (1 - q) * (P3 - v0) + l0 + l1 + l5
def hb1S2_12 {K : Type u} [OrderedField K] (q a P4 l0 l1 l5 : K) : K :=
  twoK K * (1 - q) * P4 - a * l5 - l0 - l1
def hb1S2_13 {K : Type u} [OrderedField K] (l5 : K) : K := -l5
def hb1S2_22 {K : Type u} [OrderedField K] (q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5 : K) : K :=
  twoK K * (1 - q) * (-(a * a) * P0 + twoK K * a * P1 - P3 + P5 - v1) +
  l0 + l1 + (q * (a * a) - twoK K * q * a + 1) * l2 +
  (q * (a * a) - twoK K * a + 1) * l3 + q * (a * a) * l5
def hb1S2_23 {K : Type u} [OrderedField K] (q a P2 P4 l2 l3 l5 : K) : K :=
  twoK K * (1 - q) * (a * P2 - P4) + (a - 1) * l2 + (q * a - 1) * l3 + q * a * l5
def hb1S2_33 {K : Type u} [OrderedField K] (q P5 v2 l2 l3 l5 : K) : K :=
  twoK K * (1 - q) * (-P5 - v2) + l2 + l3 + l5

/-- Pure-kernel 1-step Heavy-Ball trajectory drop + telescoping theorem for ANY `[OrderedField K]`
    and `[InnerSpace K E]`! Connects `P ≻ 0` (`sylvester3_nonneg`), `2*S_sc ≻ 0` (`sylvester4_nonneg`),
    exact `f`-balance, `SmoothHypoconvexInterp q`, and `DescentLB` directly to:
      `(1 + c1 * ofNat K M) * gmin ≤ twoK K * Φ(0)`. -/
theorem hb1_continuum_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q a b cf P0 P1 P2 P3 P4 P5 l0 l1 l2 l3 l5 v0 v1 v2 c1 : K}
    (hq1 : 0 < 1 - q)
    (hcf0 : 0 ≤ cf) (hcf1 : cf ≤ 1)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl5 : 0 ≤ l5)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (hc1_eq : c1 = twoK K * (v0 + v1 + v2))
    (hfb0 : l0 - l1 - l5 = cf)
    (hfb1 : l2 = 1 - l0 + l1 + l3 + twoK K * l5)
    (hP1 : 0 < P0)
    (hP2 : 0 < P0 * P3 - P1 * P1)
    (hP3 : 0 < det3 P0 P1 P2 P3 P4 P5)
    (hS1 : 0 < hb1S2_00 q b P0 l0 l1 l2 l3 l5)
    (hS2 : 0 < hb1S2_00 q b P0 l0 l1 l2 l3 l5 * hb1S2_11 q P3 v0 l0 l1 l5 -
               hb1S2_01 q b P1 l0 l1 l5 * hb1S2_01 q b P1 l0 l1 l5)
    (hS3 : 0 < det3 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
                    (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_11 q P3 v0 l0 l1 l5)
                    (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5))
    (hS4 : 0 < det4 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
                    (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_03 q b P2 l2 l3 l5)
                    (hb1S2_11 q P3 v0 l0 l1 l5) (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_13 l5)
                    (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5) (hb1S2_23 q a P2 P4 l2 l3 l5)
                    (hb1S2_33 q P5 v2 l2 l3 l5))
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M + 1))
    (hinterp : SmoothHypoconvexInterpUpTo q f g x (M + 1))
    (hhb : ∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
      InnerSpace.smul (-a) (g (x (k + 1))) + InnerSpace.smul b (x (k + 1) - x k))
    (hgmin : ∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) :
    (1 + c1 * ofNat K M) * gmin ≤
      twoK K * hb1ContPot cf P0 P1 P2 P3 P4 P5 f g x f_star 0 := by
  let V := hb1ContPot cf P0 P1 P2 P3 P4 P5 f g x f_star
  have h2q : 0 < twoK K * (1 - q) := OrderedField.mul_pos twoK_pos hq1
  have h2q_ne : twoK K * (1 - q) ≠ 0 := ne_of_gt h2q
  have hq1_ne : 1 - q ≠ 0 := ne_of_gt hq1
  -- 1. V M ≥ (1/2) * gmin (from P ≻ 0 via sylvester3_nonneg + DescentLB at M and M + 1):
  have hV_M : (1 / twoK K) * gmin ≤ V M := by
    unfold V hb1ContPot
    have hPnn := sylvester3_nonneg hP1 hP2 (le_of_lt hP3) (x (M + 1) - x M) (g (x M)) (g (x (M + 1)))
    have h1 := mul_le_mul_of_nonneg_left
      (OrderedField.le_trans (mul_le_mul_of_nonneg_left (hgmin M (by omega)) (div_nonneg (le_of_lt OrderedField.zero_lt_one) twoK_pos)) (hlb M (by omega))) hcf0
    have h2 := mul_le_mul_of_nonneg_left
      (OrderedField.le_trans (mul_le_mul_of_nonneg_left (hgmin (M + 1) (Nat.le_refl _)) (div_nonneg (le_of_lt OrderedField.zero_lt_one) twoK_pos)) (hlb (M + 1) (Nat.le_refl _))) (sub_nonneg.mpr hcf1)
    have h12 := add_le_add h1 h2
    have hlhs : cf * ((1 / twoK K) * gmin) + (1 - cf) * ((1 / twoK K) * gmin) = (1 / twoK K) * gmin := by
      rw [← right_distrib, OrderedField.sub_eq_add_neg]
      have hc : cf + (1 + -cf) = 1 := by
        have hre : cf + (1 + -cf) = 1 + (cf + -cf) := by ac_rfl
        rw [hre, OrderedField.add_neg_cancel, add_zero]
      rw [hc, OrderedField.one_mul]
    rw [hlhs] at h12
    have h3 := add_le_add h12 hPnn
    rw [add_zero] at h3; exact h3
  -- 2. Per-step drop: (v0 + v1 + v2) * gmin ≤ V k - V (k + 1) for every k < M:
  have hstep : ∀ k : Nat, k < M → (v0 + v1 + v2) * gmin ≤ V k - V (k + 1) := by
    intro k hkM
    let d0 : E := x (k + 1) - x k
    let g0 : E := g (x k)
    let g1 : E := g (x (k + 1))
    let g2 : E := g (x (k + 2))
    let d1 : E := x (k + 2) - x (k + 1)
    have hd1_eq : d1 = InnerSpace.smul (-a) g1 + InnerSpace.smul b d0 := hhb k hkM
    -- 2*(1-q)*interpQuad helper for any pair (u_dx, u_dg, u_gj):
    have h2q_iq : ∀ (xi xj gi gj : E),
        twoK K * (1 - q) * interpQuad q xi xj gi gj =
          -(twoK K * (1 - q)) * InnerSpace.ip gj (xi - xj) - nsq (gi - gj) -
          q * nsq (xi - xj) + twoK K * q * InnerSpace.ip (gi - gj) (xi - xj) := by
      intro xi xj gi gj; unfold interpQuad
      have t1 : twoK K * (1 - q) * -(InnerSpace.ip gj (xi - xj)) = -(twoK K * (1 - q)) * InnerSpace.ip gj (xi - xj) := by
        rw [mul_neg, neg_mul]
      have t2 : twoK K * (1 - q) * (1 / (twoK K * (1 - q)) * nsq (gi - gj)) = nsq (gi - gj) := by
        rw [← OrderedField.mul_assoc, mul_div_cancel 1 h2q_ne, OrderedField.one_mul]
      have t3 : twoK K * (1 - q) * (q / (twoK K * (1 - q)) * nsq (xi - xj)) = q * nsq (xi - xj) := by
        rw [← OrderedField.mul_assoc, mul_div_cancel q h2q_ne]
      have t4 : twoK K * (1 - q) * (q / (1 - q) * InnerSpace.ip (gi - gj) (xi - xj)) =
          twoK K * q * InnerSpace.ip (gi - gj) (xi - xj) := by
        have ha : twoK K * (1 - q) * (q / (1 - q) * InnerSpace.ip (gi - gj) (xi - xj)) =
            twoK K * ((1 - q) * (q / (1 - q))) * InnerSpace.ip (gi - gj) (xi - xj) := by ac_rfl
        rw [ha, mul_div_cancel q hq1_ne]
      rw [OrderedField.left_distrib, left_distrib_sub, left_distrib_sub, t1, t2, t3, t4]
    -- Inner-product coordinates of dx for all 5 pairs:
    have hip_x01 : ∀ w : E, InnerSpace.ip (x k - x (k + 1)) w = -(InnerSpace.ip d0 w) := by
      intro w; simp only [d0, ip_sub_left, OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    have hip_x12 : ∀ w : E, InnerSpace.ip (x (k + 1) - x (k + 2)) w =
        a * InnerSpace.ip g1 w - b * InnerSpace.ip d0 w := by
      intro w
      have h1 : InnerSpace.ip (x (k + 1) - x (k + 2)) w = -(InnerSpace.ip d1 w) := by
        simp only [d1, ip_sub_left, OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
      rw [h1, hd1_eq, InnerSpace.ip_add_left, InnerSpace.ip_smul_left, InnerSpace.ip_smul_left,
          neg_mul, neg_add, neg_neg, OrderedField.sub_eq_add_neg]
    have hip_x21 : ∀ w : E, InnerSpace.ip (x (k + 2) - x (k + 1)) w =
        b * InnerSpace.ip d0 w - a * InnerSpace.ip g1 w := by
      intro w; change InnerSpace.ip d1 w = _
      rw [hd1_eq, InnerSpace.ip_add_left, InnerSpace.ip_smul_left, InnerSpace.ip_smul_left,
          neg_mul, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg]
    have hip_x20 : ∀ w : E, InnerSpace.ip (x (k + 2) - x k) w =
        (b + 1) * InnerSpace.ip d0 w - a * InnerSpace.ip g1 w := by
      intro w
      have htele : InnerSpace.ip (x (k + 2) - x k) w = InnerSpace.ip d1 w + InnerSpace.ip d0 w := by
        simp only [d1, d0, ip_sub_left, OrderedField.sub_eq_add_neg]
        have hc : -(InnerSpace.ip (x (k + 1)) w) + InnerSpace.ip (x (k + 1)) w = 0 := neg_add_cancel _
        have hre : InnerSpace.ip (x (k + 2)) w + -(InnerSpace.ip (x (k + 1)) w) +
            (InnerSpace.ip (x (k + 1)) w + -(InnerSpace.ip (x k) w)) =
            (InnerSpace.ip (x (k + 2)) w + -(InnerSpace.ip (x k) w)) +
            (-(InnerSpace.ip (x (k + 1)) w) + InnerSpace.ip (x (k + 1)) w) := by ac_rfl
        rw [hre, hc, add_zero]
      rw [htele, hd1_eq, InnerSpace.ip_add_left, InnerSpace.ip_smul_left, InnerSpace.ip_smul_left,
          right_distrib, OrderedField.one_mul, neg_mul, OrderedField.sub_eq_add_neg]; ac_rfl
    have hip_r : ∀ (u : E) (f_w : E → K), (∀ w, InnerSpace.ip u w = f_w w) →
        ∀ w, InnerSpace.ip w u = f_w w := by
      intro u fw h w; rw [InnerSpace.ip_comm, h w]
    -- Helper lemmas for cancelling additive inverse pairs cleanly without hand-typing expanded LHS:
    have cancel_rhs : ∀ {A B C : K}, A = B + C → C = 0 → A = B := by
      intro A B C h hC; rw [h, hC, add_zero]
    have cancel_both : ∀ {A B C D : K}, A + C = B + D → C = 0 → D = 0 → A = B := by
      intro A B C D h hC hD; rw [hC, hD, add_zero, add_zero] at h; exact h
    -- Expand all 5 scaled interpolation quadratics in the basis (d0, g0, g1, g2):
    have hQ01_ev : twoK K * (1 - q) * interpQuad q (x k) (x (k + 1)) g0 g1 =
        twoK K * (1 - q) * InnerSpace.ip d0 g1 - (nsq g0 - twoK K * InnerSpace.ip g0 g1 + nsq g1) -
        q * nsq d0 + twoK K * q * (InnerSpace.ip d0 g1 - InnerSpace.ip d0 g0) := by
      rw [h2q_iq, hip_r _ _ hip_x01 g1]
      have hnsq_d : nsq (x k - x (k + 1)) = nsq d0 := by
        unfold nsq; rw [hip_x01, hip_r _ _ hip_x01, neg_neg]
      have hnsq_g : nsq (g0 - g1) = nsq g0 - twoK K * InnerSpace.ip g0 g1 + nsq g1 := by
        unfold nsq; rw [ip_sub_left, ip_sub_right, ip_sub_right, InnerSpace.ip_comm g1 g0]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_add, neg_neg]; ac_rfl
      have hdg_dx : InnerSpace.ip (g0 - g1) (x k - x (k + 1)) = InnerSpace.ip d0 g1 - InnerSpace.ip d0 g0 := by
        rw [hip_r _ _ hip_x01, ip_sub_right, InnerSpace.ip_comm d0 g0, InnerSpace.ip_comm d0 g1]
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
      rw [hnsq_d, hnsq_g, hdg_dx, mul_neg, neg_mul, neg_neg]
    have hQ10_ev : twoK K * (1 - q) * interpQuad q (x (k + 1)) (x k) g1 g0 =
        -(twoK K * (1 - q)) * InnerSpace.ip d0 g0 - (nsq g0 - twoK K * InnerSpace.ip g0 g1 + nsq g1) -
        q * nsq d0 + twoK K * q * (InnerSpace.ip d0 g1 - InnerSpace.ip d0 g0) := by
      rw [h2q_iq]; change _ = _
      have hnsq_g : nsq (g1 - g0) = nsq g0 - twoK K * InnerSpace.ip g0 g1 + nsq g1 := by
        unfold nsq; rw [ip_sub_left, ip_sub_right, ip_sub_right, InnerSpace.ip_comm g1 g0]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_add, neg_neg]; ac_rfl
      have hdg_dx : InnerSpace.ip (g1 - g0) d0 = InnerSpace.ip d0 g1 - InnerSpace.ip d0 g0 := by
        rw [ip_sub_left, InnerSpace.ip_comm g1 d0, InnerSpace.ip_comm g0 d0]
      rw [InnerSpace.ip_comm g0 d0, hnsq_g, hdg_dx]
    have hQ12_ev : twoK K * (1 - q) * interpQuad q (x (k + 1)) (x (k + 2)) g1 g2 =
        -(twoK K * (1 - q)) * (a * InnerSpace.ip g1 g2 - b * InnerSpace.ip d0 g2) -
        (nsq g1 - twoK K * InnerSpace.ip g1 g2 + nsq g2) -
        q * (a * a * nsq g1 - twoK K * a * b * InnerSpace.ip d0 g1 + b * b * nsq d0) +
        twoK K * q * (a * nsq g1 - b * InnerSpace.ip d0 g1 - a * InnerSpace.ip g1 g2 + b * InnerSpace.ip d0 g2) := by
      rw [h2q_iq, hip_r _ _ hip_x12 g2]
      have hnsq_g : nsq (g1 - g2) = nsq g1 - twoK K * InnerSpace.ip g1 g2 + nsq g2 := by
        unfold nsq; rw [ip_sub_left, ip_sub_right, ip_sub_right, InnerSpace.ip_comm g2 g1]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_add, neg_neg]; ac_rfl
      have hnsq_d : nsq (x (k + 1) - x (k + 2)) = a * a * nsq g1 - twoK K * a * b * InnerSpace.ip d0 g1 + b * b * nsq d0 := by
        unfold nsq; rw [hip_x12, hip_r _ _ hip_x12 g1, hip_r _ _ hip_x12 d0, InnerSpace.ip_comm g1 d0]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          OrderedField.one_mul, mul_neg, neg_add, neg_neg]; ac_rfl
      have hdg_dx : InnerSpace.ip (g1 - g2) (x (k + 1) - x (k + 2)) =
          a * nsq g1 - b * InnerSpace.ip d0 g1 - a * InnerSpace.ip g1 g2 + b * InnerSpace.ip d0 g2 := by
        rw [hip_r _ _ hip_x12, ip_sub_right, ip_sub_right]
        unfold nsq; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]; ac_rfl
      rw [hnsq_g, hnsq_d, hdg_dx]
    have hQ21_ev : twoK K * (1 - q) * interpQuad q (x (k + 2)) (x (k + 1)) g2 g1 =
        -(twoK K * (1 - q)) * (b * InnerSpace.ip d0 g1 - a * nsq g1) -
        (nsq g1 - twoK K * InnerSpace.ip g1 g2 + nsq g2) -
        q * (a * a * nsq g1 - twoK K * a * b * InnerSpace.ip d0 g1 + b * b * nsq d0) +
        twoK K * q * (b * InnerSpace.ip d0 g2 - a * InnerSpace.ip g1 g2 - b * InnerSpace.ip d0 g1 + a * nsq g1) := by
      rw [h2q_iq, hip_r _ _ hip_x21 g1]
      have hnsq_g : nsq (g2 - g1) = nsq g1 - twoK K * InnerSpace.ip g1 g2 + nsq g2 := by
        unfold nsq; rw [ip_sub_left, ip_sub_right, ip_sub_right, InnerSpace.ip_comm g2 g1]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_add, neg_neg]; ac_rfl
      have hnsq_d : nsq (x (k + 2) - x (k + 1)) = a * a * nsq g1 - twoK K * a * b * InnerSpace.ip d0 g1 + b * b * nsq d0 := by
        unfold nsq; rw [hip_x21, hip_r _ _ hip_x21 d0, hip_r _ _ hip_x21 g1, InnerSpace.ip_comm g1 d0]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          OrderedField.one_mul, mul_neg, neg_add, neg_neg]; ac_rfl
      have hdg_dx : InnerSpace.ip (g2 - g1) (x (k + 2) - x (k + 1)) =
          b * InnerSpace.ip d0 g2 - a * InnerSpace.ip g1 g2 - b * InnerSpace.ip d0 g1 + a * nsq g1 := by
        rw [hip_r _ _ hip_x21, ip_sub_right, ip_sub_right]
        unfold nsq; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]; ac_rfl
      rw [hnsq_g, hnsq_d, hdg_dx]; unfold nsq; rfl
    have hQ20_ev : twoK K * (1 - q) * interpQuad q (x (k + 2)) (x k) g2 g0 =
        -(twoK K * (1 - q)) * ((b + 1) * InnerSpace.ip d0 g0 - a * InnerSpace.ip g0 g1) -
        (nsq g0 - twoK K * InnerSpace.ip g0 g2 + nsq g2) -
        q * ((b + 1) * (b + 1) * nsq d0 - twoK K * a * (b + 1) * InnerSpace.ip d0 g1 + a * a * nsq g1) +
        twoK K * q * ((b + 1) * InnerSpace.ip d0 g2 - a * InnerSpace.ip g1 g2 - (b + 1) * InnerSpace.ip d0 g0 + a * InnerSpace.ip g0 g1) := by
      rw [h2q_iq, hip_r _ _ hip_x20 g0]
      have hnsq_g : nsq (g2 - g0) = nsq g0 - twoK K * InnerSpace.ip g0 g2 + nsq g2 := by
        unfold nsq; rw [ip_sub_left, ip_sub_right, ip_sub_right, InnerSpace.ip_comm g2 g0]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_add, neg_neg]; ac_rfl
      have hnsq_d : nsq (x (k + 2) - x k) =
          (b + 1) * (b + 1) * nsq d0 - twoK K * a * (b + 1) * InnerSpace.ip d0 g1 + a * a * nsq g1 := by
        unfold nsq; rw [hip_x20, hip_r _ _ hip_x20 d0, hip_r _ _ hip_x20 g1, InnerSpace.ip_comm g1 d0]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          OrderedField.one_mul, mul_one, mul_neg, neg_add, neg_neg]; ac_rfl
      have hdg_dx : InnerSpace.ip (g2 - g0) (x (k + 2) - x k) =
          (b + 1) * InnerSpace.ip d0 g2 - a * InnerSpace.ip g1 g2 - (b + 1) * InnerSpace.ip d0 g0 + a * InnerSpace.ip g0 g1 := by
        rw [hip_r _ _ hip_x20, ip_sub_right, ip_sub_right, InnerSpace.ip_comm g1 g0]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]; ac_rfl
      rw [hnsq_g, hnsq_d, hdg_dx, InnerSpace.ip_comm g1 g0]
    -- Expand quad3 P (d1, g1, g2) in the basis (d0, g0, g1, g2):
    have hP1_ev : quad3 P0 P1 P2 P3 P4 P5 d1 g1 g2 =
        P0 * (b * b * nsq d0 - twoK K * a * b * InnerSpace.ip d0 g1 + a * a * nsq g1) +
        twoK K * P1 * (b * InnerSpace.ip d0 g1 - a * nsq g1) +
        twoK K * P2 * (b * InnerSpace.ip d0 g2 - a * InnerSpace.ip g1 g2) +
        P3 * nsq g1 + twoK K * P4 * InnerSpace.ip g1 g2 + P5 * nsq g2 := by
      unfold quad3
      have hnd1 : nsq d1 = b * b * nsq d0 - twoK K * a * b * InnerSpace.ip d0 g1 + a * a * nsq g1 := by
        unfold nsq; rw [hip_x21, hip_r _ _ hip_x21 d0, hip_r _ _ hip_x21 g1, InnerSpace.ip_comm g1 d0]
        unfold twoK; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          OrderedField.one_mul, mul_neg, neg_add, neg_neg]; ac_rfl
      rw [hnd1, hip_x21 g1, hip_x21 g2]; unfold nsq; rfl
    -- Nonnegative sum of 2*(1-q)*∑ l_r Q_r + quad4 (2*S_sc) (d0, g0, g1, g2) ≥ 0:
    have hS4_nn := sylvester4_nonneg hS1 hS2 hS3 (le_of_lt hS4) d0 g0 g1 g2
    have hQ_nn : 0 ≤
        l0 * (twoK K * (1 - q) * (f (x k) - f (x (k + 1)) + interpQuad q (x k) (x (k + 1)) g0 g1)) +
        l1 * (twoK K * (1 - q) * (f (x (k + 1)) - f (x k) + interpQuad q (x (k + 1)) (x k) g1 g0)) +
        l2 * (twoK K * (1 - q) * (f (x (k + 1)) - f (x (k + 2)) + interpQuad q (x (k + 1)) (x (k + 2)) g1 g2)) +
        l3 * (twoK K * (1 - q) * (f (x (k + 2)) - f (x (k + 1)) + interpQuad q (x (k + 2)) (x (k + 1)) g2 g1)) +
        l5 * (twoK K * (1 - q) * (f (x (k + 2)) - f (x k) + interpQuad q (x (k + 2)) (x k) g2 g0)) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (OrderedField.mul_nonneg hl0 (OrderedField.mul_nonneg (le_of_lt h2q) (hinterp k (k + 1) (by omega) (by omega))))
        (OrderedField.mul_nonneg hl1 (OrderedField.mul_nonneg (le_of_lt h2q) (hinterp (k + 1) k (by omega) (by omega)))))
        (OrderedField.mul_nonneg hl2 (OrderedField.mul_nonneg (le_of_lt h2q) (hinterp (k + 1) (k + 2) (by omega) (by omega)))))
        (OrderedField.mul_nonneg hl3 (OrderedField.mul_nonneg (le_of_lt h2q) (hinterp (k + 2) (k + 1) (by omega) (by omega)))))
        (OrderedField.mul_nonneg hl5 (OrderedField.mul_nonneg (le_of_lt h2q) (hinterp (k + 2) k (by omega) (by omega))))
    have htot := add_nonneg hQ_nn hS4_nn
    -- Exact f-balance identity:
    have hf_bal :
        l0 * (f (x k) - f (x (k + 1))) + l1 * (f (x (k + 1)) - f (x k)) +
        l2 * (f (x (k + 1)) - f (x (k + 2))) + l3 * (f (x (k + 2)) - f (x (k + 1))) +
        l5 * (f (x (k + 2)) - f (x k)) =
        (cf * (f (x k) - f_star) + (1 - cf) * (f (x (k + 1)) - f_star)) -
        (cf * (f (x (k + 1)) - f_star) + (1 - cf) * (f (x (k + 2)) - f_star)) := by
      rw [← hfb0, hfb1]; unfold twoK
      apply cancel_both
        (C := (l0 * f_star + -(l0 * f_star)) + (l0 * f_star + -(l0 * f_star)) +
              (l1 * f_star + -(l1 * f_star)) + (l1 * f_star + -(l1 * f_star)) +
              (l5 * f_star + -(l5 * f_star)) + (l5 * f_star + -(l5 * f_star)) +
              (f_star + -f_star))
        (D := (l3 * f (x (k + 1)) + -(l3 * f (x (k + 1)))) +
              (l3 * f (x (k + 2)) + -(l3 * f (x (k + 2)))) +
              (l5 * f (x (k + 2)) + -(l5 * f (x (k + 2)))))
      · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
      · simp only [OrderedField.add_neg_cancel, add_zero]
      · simp only [OrderedField.add_neg_cancel, add_zero]
    -- Exact quadratic identity: 2*(1-q)*(U0^T P U0 - U1^T P U1 - v0‖g0‖² - v1‖g1‖² - v2‖g2‖²)
    --   == ∑ l_r*(2*(1-q)*Q_r) + quad4 (2*S_sc) (d0, g0, g1, g2)!
    have hquad_id :
        l0 * (twoK K * (1 - q) * interpQuad q (x k) (x (k + 1)) g0 g1) +
        l1 * (twoK K * (1 - q) * interpQuad q (x (k + 1)) (x k) g1 g0) +
        l2 * (twoK K * (1 - q) * interpQuad q (x (k + 1)) (x (k + 2)) g1 g2) +
        l3 * (twoK K * (1 - q) * interpQuad q (x (k + 2)) (x (k + 1)) g2 g1) +
        l5 * (twoK K * (1 - q) * interpQuad q (x (k + 2)) (x k) g2 g0) +
        quad4 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
              (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_03 q b P2 l2 l3 l5)
              (hb1S2_11 q P3 v0 l0 l1 l5) (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_13 l5)
              (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5) (hb1S2_23 q a P2 P4 l2 l3 l5)
              (hb1S2_33 q P5 v2 l2 l3 l5) d0 g0 g1 g2 =
        twoK K * (1 - q) * (quad3 P0 P1 P2 P3 P4 P5 d0 g0 g1 - quad3 P0 P1 P2 P3 P4 P5 d1 g1 g2 -
          (v0 * nsq g0 + v1 * nsq g1 + v2 * nsq g2)) := by
      rw [hQ01_ev, hQ10_ev, hQ12_ev, hQ21_ev, hQ20_ev, hP1_ev]
      unfold quad4 quad3 hb1S2_00 hb1S2_01 hb1S2_02 hb1S2_03 hb1S2_11 hb1S2_12 hb1S2_13 hb1S2_22 hb1S2_23 hb1S2_33
      have c00 :
          l0 * (-q) + l1 * (-q) + l2 * (-(q * (b * b))) + l3 * (-(q * (b * b))) + l5 * (-(q * ((b + 1) * (b + 1)))) +
            (twoK K * (1 - q) * (1 - b * b) * P0 + q * (l0 + l1 + b * b * (l2 + l3) + (b + 1) * (b + 1) * l5)) =
          twoK K * (1 - q) * (P0 - P0 * (b * b)) := by
        apply cancel_rhs (C := (q * l0 + -(q * l0)) + (q * l1 + -(q * l1)) +
          (q * b * b * l2 + -(q * b * b * l2)) + (q * b * b * l3 + -(q * b * b * l3)) +
          (q * (b + 1) * (b + 1) * l5 + -(q * (b + 1) * (b + 1) * l5)))
        · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c01 :
          l0 * (-(twoK K * q)) + l1 * (-(twoK K * (1 - q)) - twoK K * q) +
            l5 * (-(twoK K * (1 - q) * (b + 1)) - twoK K * q * (b + 1)) +
            twoK K * (twoK K * (1 - q) * P1 + q * l0 + l1 + (b + 1) * l5) =
          twoK K * (1 - q) * (twoK K * P1) := by
        apply cancel_rhs (C := (twoK K * q * l0 + -(twoK K * q * l0)) + (twoK K * l1 + -(twoK K * l1)) +
          (twoK K * q * l1 + -(twoK K * q * l1)) + (twoK K * (b + 1) * l5 + -(twoK K * (b + 1) * l5)) +
          (twoK K * q * (b + 1) * l5 + -(twoK K * q * (b + 1) * l5)))
        · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c02 :
          l0 * (twoK K * (1 - q) + twoK K * q) + l1 * (twoK K * q) +
            l2 * (twoK K * q * a * b - twoK K * q * b) +
            l3 * (-(twoK K * (1 - q) * b) + twoK K * q * a * b - twoK K * q * b) +
            l5 * (twoK K * q * a * (b + 1)) +
            twoK K * (twoK K * (1 - q) * (a * b * P0 - b * P1 + P2) - l0 - q * l1 +
              q * b * (1 - a) * l2 + b * (1 - q * a) * l3 - q * a * (b + 1) * l5) =
          twoK K * (1 - q) * (twoK K * P2 + twoK K * a * b * P0 - twoK K * b * P1) := by
        apply cancel_rhs (C := (twoK K * l0 + -(twoK K * l0)) + (twoK K * q * l0 + -(twoK K * q * l0)) +
          (twoK K * q * l1 + -(twoK K * q * l1)) + (twoK K * q * a * b * l2 + -(twoK K * q * a * b * l2)) +
          (twoK K * q * b * l2 + -(twoK K * q * b * l2)) + (twoK K * b * l3 + -(twoK K * b * l3)) +
          (twoK K * q * b * l3 + -(twoK K * q * b * l3)) + (twoK K * q * a * b * l3 + -(twoK K * q * a * b * l3)) +
          (twoK K * q * a * (b + 1) * l5 + -(twoK K * q * a * (b + 1) * l5)))
        · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c03 :
          l2 * (twoK K * (1 - q) * b + twoK K * q * b) + l3 * (twoK K * q * b) +
            l5 * (twoK K * q * (b + 1)) +
            twoK K * (-(twoK K * (1 - q) * b * P2) - b * l2 - q * b * l3 - q * (b + 1) * l5) =
          twoK K * (1 - q) * (-(twoK K * P2 * b)) := by
        apply cancel_rhs (C := (twoK K * b * l2 + -(twoK K * b * l2)) +
          (twoK K * q * b * l2 + -(twoK K * q * b * l2)) + (twoK K * q * b * l3 + -(twoK K * q * b * l3)) +
          (twoK K * q * (b + 1) * l5 + -(twoK K * q * (b + 1) * l5)))
        · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c11 :
          l0 * (-1) + l1 * (-1) + l5 * (-1) + (twoK K * (1 - q) * (P3 - v0) + l0 + l1 + l5) =
          twoK K * (1 - q) * (P3 - v0) := by
        apply cancel_rhs (C := (l0 + -l0) + (l1 + -l1) + (l5 + -l5))
        · simp only [OrderedField.sub_eq_add_neg, mul_neg, mul_one]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c12 :
          l0 * twoK K + l1 * twoK K + l5 * (twoK K * (1 - q) * a + twoK K * q * a) +
            twoK K * (twoK K * (1 - q) * P4 - a * l5 - l0 - l1) =
          twoK K * (1 - q) * (twoK K * P4) := by
        apply cancel_rhs (C := (twoK K * l0 + -(twoK K * l0)) + (twoK K * l1 + -(twoK K * l1)) +
          (twoK K * a * l5 + -(twoK K * a * l5)) + (twoK K * q * a * l5 + -(twoK K * q * a * l5)))
        · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, mul_neg, neg_mul]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c13 : l5 * twoK K + twoK K * (-l5) = 0 := by
        rw [mul_neg, OrderedField.mul_comm l5 (twoK K)]; exact OrderedField.add_neg_cancel _
      have c22 :
          l0 * (-1) + l1 * (-1) + l2 * (-1 - q * (a * a) + twoK K * q * a) +
            l3 * (twoK K * (1 - q) * a - 1 - q * (a * a) + twoK K * q * a) +
            l5 * (-(q * (a * a))) +
            (twoK K * (1 - q) * (-(a * a) * P0 + twoK K * a * P1 - P3 + P5 - v1) +
              l0 + l1 + (q * (a * a) - twoK K * q * a + 1) * l2 +
              (q * (a * a) - twoK K * a + 1) * l3 + q * (a * a) * l5) =
          twoK K * (1 - q) * (P5 - P0 * (a * a) + twoK K * P1 * a - P3 - v1) := by
        apply cancel_rhs (C := (l0 + -l0) + (l1 + -l1) + (l2 + -l2) +
          (q * a * a * l2 + -(q * a * a * l2)) + (twoK K * q * a * l2 + -(twoK K * q * a * l2)) +
          (l3 + -l3) + (q * a * a * l3 + -(q * a * a * l3)) +
          (twoK K * a * l3 + -(twoK K * a * l3)) + (twoK K * q * a * l3 + -(twoK K * q * a * l3)) +
          (q * a * a * l5 + -(q * a * a * l5)))
        · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c23 :
          l2 * (-(twoK K * (1 - q) * a) + twoK K - twoK K * q * a) +
            l3 * (twoK K - twoK K * q * a) + l5 * (-(twoK K * q * a)) +
            twoK K * (twoK K * (1 - q) * (a * P2 - P4) + (a - 1) * l2 + (q * a - 1) * l3 + q * a * l5) =
          twoK K * (1 - q) * (twoK K * P2 * a - twoK K * P4) := by
        apply cancel_rhs (C := (twoK K * l2 + -(twoK K * l2)) + (twoK K * a * l2 + -(twoK K * a * l2)) +
          (twoK K * q * a * l2 + -(twoK K * q * a * l2)) + (twoK K * l3 + -(twoK K * l3)) +
          (twoK K * q * a * l3 + -(twoK K * q * a * l3)) + (twoK K * q * a * l5 + -(twoK K * q * a * l5)))
        · simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      have c33 :
          l2 * (-1) + l3 * (-1) + l5 * (-1) + (twoK K * (1 - q) * (-P5 - v2) + l2 + l3 + l5) =
          twoK K * (1 - q) * (-P5 - v2) := by
        apply cancel_rhs (C := (l2 + -l2) + (l3 + -l3) + (l5 + -l5))
        · simp only [OrderedField.sub_eq_add_neg, mul_neg, mul_one]; ac_rfl
        · simp only [OrderedField.add_neg_cancel, add_zero]
      -- Combine via transitivity along the 10-term Gram basis!
      calc
        _ = (l0 * (-q) + l1 * (-q) + l2 * (-(q * (b * b))) + l3 * (-(q * (b * b))) + l5 * (-(q * ((b + 1) * (b + 1)))) +
              (twoK K * (1 - q) * (1 - b * b) * P0 + q * (l0 + l1 + b * b * (l2 + l3) + (b + 1) * (b + 1) * l5))) * nsq d0 +
            (l0 * (-(twoK K * q)) + l1 * (-(twoK K * (1 - q)) - twoK K * q) +
              l5 * (-(twoK K * (1 - q) * (b + 1)) - twoK K * q * (b + 1)) +
              twoK K * (twoK K * (1 - q) * P1 + q * l0 + l1 + (b + 1) * l5)) * InnerSpace.ip d0 g0 +
            (l0 * (twoK K * (1 - q) + twoK K * q) + l1 * (twoK K * q) +
              l2 * (twoK K * q * a * b - twoK K * q * b) +
              l3 * (-(twoK K * (1 - q) * b) + twoK K * q * a * b - twoK K * q * b) +
              l5 * (twoK K * q * a * (b + 1)) +
              twoK K * (twoK K * (1 - q) * (a * b * P0 - b * P1 + P2) - l0 - q * l1 +
                q * b * (1 - a) * l2 + b * (1 - q * a) * l3 - q * a * (b + 1) * l5)) * InnerSpace.ip d0 g1 +
            (l2 * (twoK K * (1 - q) * b + twoK K * q * b) + l3 * (twoK K * q * b) +
              l5 * (twoK K * q * (b + 1)) +
              twoK K * (-(twoK K * (1 - q) * b * P2) - b * l2 - q * b * l3 - q * (b + 1) * l5)) * InnerSpace.ip d0 g2 +
            (l0 * (-1) + l1 * (-1) + l5 * (-1) + (twoK K * (1 - q) * (P3 - v0) + l0 + l1 + l5)) * nsq g0 +
            (l0 * twoK K + l1 * twoK K + l5 * (twoK K * (1 - q) * a + twoK K * q * a) +
              twoK K * (twoK K * (1 - q) * P4 - a * l5 - l0 - l1)) * InnerSpace.ip g0 g1 +
            (l5 * twoK K + twoK K * (-l5)) * InnerSpace.ip g0 g2 +
            (l0 * (-1) + l1 * (-1) + l2 * (-1 - q * (a * a) + twoK K * q * a) +
              l3 * (twoK K * (1 - q) * a - 1 - q * (a * a) + twoK K * q * a) +
              l5 * (-(q * (a * a))) +
              (twoK K * (1 - q) * (-(a * a) * P0 + twoK K * a * P1 - P3 + P5 - v1) +
                l0 + l1 + (q * (a * a) - twoK K * q * a + 1) * l2 +
                (q * (a * a) - twoK K * a + 1) * l3 + q * (a * a) * l5)) * nsq g1 +
            (l2 * (-(twoK K * (1 - q) * a) + twoK K - twoK K * q * a) +
              l3 * (twoK K - twoK K * q * a) + l5 * (-(twoK K * q * a)) +
              twoK K * (twoK K * (1 - q) * (a * P2 - P4) + (a - 1) * l2 + (q * a - 1) * l3 + q * a * l5)) * InnerSpace.ip g1 g2 +
            (l2 * (-1) + l3 * (-1) + l5 * (-1) + (twoK K * (1 - q) * (-P5 - v2) + l2 + l3 + l5)) * nsq g2 := by
          simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_one, OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
        _ = (twoK K * (1 - q) * (P0 - P0 * (b * b))) * nsq d0 +
            (twoK K * (1 - q) * (twoK K * P1)) * InnerSpace.ip d0 g0 +
            (twoK K * (1 - q) * (twoK K * P2 + twoK K * a * b * P0 - twoK K * b * P1)) * InnerSpace.ip d0 g1 +
            (twoK K * (1 - q) * (-(twoK K * P2 * b))) * InnerSpace.ip d0 g2 +
            (twoK K * (1 - q) * (P3 - v0)) * nsq g0 +
            (twoK K * (1 - q) * (twoK K * P4)) * InnerSpace.ip g0 g1 +
            0 * InnerSpace.ip g0 g2 +
            (twoK K * (1 - q) * (P5 - P0 * (a * a) + twoK K * P1 * a - P3 - v1)) * nsq g1 +
            (twoK K * (1 - q) * (twoK K * P2 * a - twoK K * P4)) * InnerSpace.ip g1 g2 +
            (twoK K * (1 - q) * (-P5 - v2)) * nsq g2 := by
          rw [c00, c01, c02, c03, c11, c12, c13, c22, c23, c33]
        _ = _ := by
          rw [zero_mul]
          simp only [add_zero, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
    -- Combine hf_bal, hquad_id, and htot:
    have hsplit_tot :
        l0 * (twoK K * (1 - q) * (f (x k) - f (x (k + 1)) + interpQuad q (x k) (x (k + 1)) g0 g1)) +
        l1 * (twoK K * (1 - q) * (f (x (k + 1)) - f (x k) + interpQuad q (x (k + 1)) (x k) g1 g0)) +
        l2 * (twoK K * (1 - q) * (f (x (k + 1)) - f (x (k + 2)) + interpQuad q (x (k + 1)) (x (k + 2)) g1 g2)) +
        l3 * (twoK K * (1 - q) * (f (x (k + 2)) - f (x (k + 1)) + interpQuad q (x (k + 2)) (x (k + 1)) g2 g1)) +
        l5 * (twoK K * (1 - q) * (f (x (k + 2)) - f (x k) + interpQuad q (x (k + 2)) (x k) g2 g0)) +
        quad4 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
              (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_03 q b P2 l2 l3 l5)
              (hb1S2_11 q P3 v0 l0 l1 l5) (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_13 l5)
              (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5) (hb1S2_23 q a P2 P4 l2 l3 l5)
              (hb1S2_33 q P5 v2 l2 l3 l5) d0 g0 g1 g2 =
        twoK K * (1 - q) * ((V k - V (k + 1)) - (v0 * nsq g0 + v1 * nsq g1 + v2 * nsq g2)) := by
      have hd_f : ∀ (l fdiff iq : K), l * (twoK K * (1 - q) * (fdiff + iq)) =
          twoK K * (1 - q) * (l * fdiff) + l * (twoK K * (1 - q) * iq) := by
        intro l fdiff iq; rw [OrderedField.left_distrib, OrderedField.left_distrib]; ac_rfl
      rw [hd_f, hd_f, hd_f, hd_f, hd_f]
      have hre :
          twoK K * (1 - q) * (l0 * (f (x k) - f (x (k + 1)))) + l0 * (twoK K * (1 - q) * interpQuad q (x k) (x (k + 1)) g0 g1) +
          (twoK K * (1 - q) * (l1 * (f (x (k + 1)) - f (x k))) + l1 * (twoK K * (1 - q) * interpQuad q (x (k + 1)) (x k) g1 g0)) +
          (twoK K * (1 - q) * (l2 * (f (x (k + 1)) - f (x (k + 2)))) + l2 * (twoK K * (1 - q) * interpQuad q (x (k + 1)) (x (k + 2)) g1 g2)) +
          (twoK K * (1 - q) * (l3 * (f (x (k + 2)) - f (x (k + 1)))) + l3 * (twoK K * (1 - q) * interpQuad q (x (k + 2)) (x (k + 1)) g2 g1)) +
          (twoK K * (1 - q) * (l5 * (f (x (k + 2)) - f (x k))) + l5 * (twoK K * (1 - q) * interpQuad q (x (k + 2)) (x k) g2 g0)) +
          quad4 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
                (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_03 q b P2 l2 l3 l5)
                (hb1S2_11 q P3 v0 l0 l1 l5) (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_13 l5)
                (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5) (hb1S2_23 q a P2 P4 l2 l3 l5)
                (hb1S2_33 q P5 v2 l2 l3 l5) d0 g0 g1 g2 =
          twoK K * (1 - q) *
            (l0 * (f (x k) - f (x (k + 1))) + l1 * (f (x (k + 1)) - f (x k)) +
             l2 * (f (x (k + 1)) - f (x (k + 2))) + l3 * (f (x (k + 2)) - f (x (k + 1))) +
             l5 * (f (x (k + 2)) - f (x k))) +
          (l0 * (twoK K * (1 - q) * interpQuad q (x k) (x (k + 1)) g0 g1) +
           l1 * (twoK K * (1 - q) * interpQuad q (x (k + 1)) (x k) g1 g0) +
           l2 * (twoK K * (1 - q) * interpQuad q (x (k + 1)) (x (k + 2)) g1 g2) +
           l3 * (twoK K * (1 - q) * interpQuad q (x (k + 2)) (x (k + 1)) g2 g1) +
           l5 * (twoK K * (1 - q) * interpQuad q (x (k + 2)) (x k) g2 g0) +
           quad4 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
                 (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_03 q b P2 l2 l3 l5)
                 (hb1S2_11 q P3 v0 l0 l1 l5) (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_13 l5)
                 (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5) (hb1S2_23 q a P2 P4 l2 l3 l5)
                 (hb1S2_33 q P5 v2 l2 l3 l5) d0 g0 g1 g2) := by
        simp only [OrderedField.left_distrib]; ac_rfl
      rw [hre, hf_bal, hquad_id, ← OrderedField.left_distrib]
      apply congrArg (fun t => twoK K * (1 - q) * t)
      unfold V hb1ContPot
      simp only [d0, d1, g0, g1, g2, OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    rw [hsplit_tot] at htot
    have hdrop := sub_nonneg.mp (nonneg_of_mul_nonneg_left h2q htot)
    have hlb_v : (v0 + v1 + v2) * gmin ≤ v0 * nsq g0 + v1 * nsq g1 + v2 * nsq g2 := by
      rw [right_distrib, right_distrib]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hgmin k (by omega)) hv0)
        (mul_le_mul_of_nonneg_left (hgmin (k + 1) (by omega)) hv1))
        (mul_le_mul_of_nonneg_left (hgmin (k + 2) (by omega)) hv2)
    exact OrderedField.le_trans hlb_v hdrop
  -- 3. Telescope across M steps!
  have htele := potential_telescope M hstep
  have hcomb := add_le_add hV_M htele
  have hrhs : V M + (V 0 - V M) = V 0 := by rw [OrderedField.add_comm, sub_add_cancel]
  rw [hrhs] at hcomb
  have hsc := mul_le_mul_of_nonneg_left hcomb (le_of_lt twoK_pos)
  have hlhs : twoK K * ((1 / twoK K) * gmin + ofNat K M * ((v0 + v1 + v2) * gmin)) =
      (1 + c1 * ofNat K M) * gmin := by
    rw [OrderedField.left_distrib, ← OrderedField.mul_assoc (twoK K) (1 / twoK K),
        mul_div_cancel 1 (ne_of_gt twoK_pos), OrderedField.one_mul, hc1_eq]
    conv => rhs; rw [right_distrib, OrderedField.one_mul]
    have ha : twoK K * (ofNat K M * ((v0 + v1 + v2) * gmin)) =
        twoK K * (v0 + v1 + v2) * ofNat K M * gmin := by ac_rfl
    rw [ha]
  rw [hlhs] at hsc; exact hsc

/-! ### Pure-`Int` Symbolic Reconstruction of `P` and `2*S_sc` Leading Minors from `(α(u), β(u), P(u), λ(u), v(u))` -/

def ipolyDet2 (a00 a01 a11 : List Int) : List Int :=
  ipolySub (ipolyMul a00 a11) (ipolyMul a01 a01)

def ipolyDet3 (p00 p01 p02 p11 p12 p22 : List Int) : List Int :=
  ipolyAdd
    (ipolySub
      (ipolyMul p00 (ipolySub (ipolyMul p11 p22) (ipolyMul p12 p12)))
      (ipolyMul p01 (ipolySub (ipolyMul p01 p22) (ipolyMul p12 p02))))
    (ipolyMul p02 (ipolySub (ipolyMul p01 p12) (ipolyMul p11 p02)))

def ipolyDet4 (s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : List Int) : List Int :=
  let c0 := ipolyAdd (ipolySub (ipolyMul s11 (ipolySub (ipolyMul s22 s33) (ipolyMul s23 s23)))
    (ipolyMul s12 (ipolySub (ipolyMul s12 s33) (ipolyMul s23 s13))))
    (ipolyMul s13 (ipolySub (ipolyMul s12 s23) (ipolyMul s22 s13)))
  let c1 := ipolyAdd (ipolySub (ipolyMul s01 (ipolySub (ipolyMul s22 s33) (ipolyMul s23 s23)))
    (ipolyMul s12 (ipolySub (ipolyMul s02 s33) (ipolyMul s23 s03))))
    (ipolyMul s13 (ipolySub (ipolyMul s02 s23) (ipolyMul s22 s03)))
  let c2 := ipolyAdd (ipolySub (ipolyMul s01 (ipolySub (ipolyMul s12 s33) (ipolyMul s23 s13)))
    (ipolyMul s11 (ipolySub (ipolyMul s02 s33) (ipolyMul s23 s03))))
    (ipolyMul s13 (ipolySub (ipolyMul s02 s13) (ipolyMul s12 s03)))
  let c3 := ipolyAdd (ipolySub (ipolyMul s01 (ipolySub (ipolyMul s12 s23) (ipolyMul s22 s13)))
    (ipolyMul s11 (ipolySub (ipolyMul s02 s23) (ipolyMul s22 s03))))
    (ipolyMul s12 (ipolySub (ipolyMul s02 s13) (ipolyMul s12 s03)))
  ipolySub (ipolyAdd (ipolySub (ipolyMul s00 c0) (ipolyMul s01 c1)) (ipolyMul s02 c2)) (ipolyMul s03 c3)

private theorem evalIPoly_ipolyDet2 {K : Type u} [OrderedField K] (a00 a01 a11 : List Int) (x : K) :
    evalIPoly K (ipolyDet2 a00 a01 a11) x =
      evalIPoly K a00 x * evalIPoly K a11 x - evalIPoly K a01 x * evalIPoly K a01 x := by
  simp only [ipolyDet2, evalIPoly_sub, evalIPoly_mul]

private theorem evalIPoly_ipolyDet3 {K : Type u} [OrderedField K] (p00 p01 p02 p11 p12 p22 : List Int) (x : K) :
    evalIPoly K (ipolyDet3 p00 p01 p02 p11 p12 p22) x =
      det3 (evalIPoly K p00 x) (evalIPoly K p01 x) (evalIPoly K p02 x)
           (evalIPoly K p11 x) (evalIPoly K p12 x) (evalIPoly K p22 x) := by
  simp only [ipolyDet3, det3, evalIPoly_add, evalIPoly_sub, evalIPoly_mul]

private theorem evalIPoly_ipolyDet4 {K : Type u} [OrderedField K]
    (s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : List Int) (x : K) :
    evalIPoly K (ipolyDet4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33) x =
      det4 (evalIPoly K s00 x) (evalIPoly K s01 x) (evalIPoly K s02 x) (evalIPoly K s03 x)
           (evalIPoly K s11 x) (evalIPoly K s12 x) (evalIPoly K s13 x)
           (evalIPoly K s22 x) (evalIPoly K s23 x) (evalIPoly K s33 x) := by
  simp only [ipolyDet4, det4, evalIPoly_add, evalIPoly_sub, evalIPoly_mul]

private theorem det2_scale {K : Type u} [OrderedField K] (C a00 a01 a11 : K) :
    (C * a00) * (C * a11) - (C * a01) * (C * a01) = (C * C) * (a00 * a11 - a01 * a01) := by
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]; ac_rfl

private theorem det3_scale {K : Type u} [OrderedField K] (C p00 p01 p02 p11 p12 p22 : K) :
    det3 (C * p00) (C * p01) (C * p02) (C * p11) (C * p12) (C * p22) =
      (C * C * C) * det3 p00 p01 p02 p11 p12 p22 := by
  simp only [det3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
    mul_neg, neg_add, neg_neg]; ac_rfl

private theorem det4_scale {K : Type u} [OrderedField K] (C s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : K) :
    det4 (C * s00) (C * s01) (C * s02) (C * s03) (C * s11) (C * s12) (C * s13) (C * s22) (C * s23) (C * s33) =
      (C * C * C * C) * det4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 := by
  simp only [det4, OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
    mul_neg, neg_add, neg_neg]; ac_rfl

/-- Exact pure-`Int` specification of one Heavy-Ball continuum patch on `s = sLoNum / sLoDen + u`. -/
structure HB1PatchData where
  sLoNum : Int
  sLoDen : Int
  alphaDen : Int
  alphaPoly : List Int
  betaDen : Int
  betaPoly : List Int
  P0Den : Int
  P0Poly : List Int
  P1Den : Int
  P1Poly : List Int
  P2Den : Int
  P2Poly : List Int
  P3Den : Int
  P3Poly : List Int
  P4Den : Int
  P4Poly : List Int
  P5Den : Int
  P5Poly : List Int
  den_lam0 : Int
  poly_lam0 : List Int
  den_lam1 : Int
  poly_lam1 : List Int
  den_lam2 : Int
  poly_lam2 : List Int
  den_lam3 : Int
  poly_lam3 : List Int
  den_lam5 : Int
  poly_lam5 : List Int
  den_v0 : Int
  poly_v0 : List Int
  den_v1 : Int
  poly_v1 : List Int
  den_v2 : Int
  poly_v2 : List Int
  den_cf : Int
  poly_cf : List Int
  den_one_minus_cf : Int
  poly_one_minus_cf : List Int
  c1Den : Int
  c1Poly : List Int
  den_P_d1 : Int
  poly_P_d1 : List Int
  den_P_d2 : Int
  poly_P_d2 : List Int
  den_P_d3 : Int
  poly_P_d3 : List Int
  den_S_d1 : Int
  poly_S_d1 : List Int
  den_S_d2 : Int
  poly_S_d2 : List Int
  den_S_d3 : Int
  poly_S_d3 : List Int
  den_S_d4 : Int
  poly_S_d4 : List Int
  L_P : Int
  L_plv : Int
  L_fb : Int
  L_c1 : Int

/-- Exact scaled integer-polynomial entries of `(2 * S_sc) * (sLoDen² * alphaDen² * betaDen² * L_plv)`. -/
def hb1PatchS2Polys (d : HB1PatchData) :
    List Int × List Int × List Int × List Int × List Int × List Int × List Int × List Int × List Int × List Int :=
  let sP : List Int := [d.sLoNum, d.sLoDen]
  let qS := ipolyNeg (ipolyMul sP sP)
  let Ds2 := d.sLoDen * d.sLoDen
  let omqS := ipolySub [Ds2] qS
  let Da := d.alphaDen; let Da2 := Da * Da
  let Db := d.betaDen; let Db2 := Db * Db
  let aP := d.alphaPoly; let bP := d.betaPoly
  let P0L := ipolyScale (d.L_plv / d.P0Den) d.P0Poly
  let P1L := ipolyScale (d.L_plv / d.P1Den) d.P1Poly
  let P2L := ipolyScale (d.L_plv / d.P2Den) d.P2Poly
  let P3L := ipolyScale (d.L_plv / d.P3Den) d.P3Poly
  let P4L := ipolyScale (d.L_plv / d.P4Den) d.P4Poly
  let P5L := ipolyScale (d.L_plv / d.P5Den) d.P5Poly
  let l0L := ipolyScale (d.L_plv / d.den_lam0) d.poly_lam0
  let l1L := ipolyScale (d.L_plv / d.den_lam1) d.poly_lam1
  let l2L := ipolyScale (d.L_plv / d.den_lam2) d.poly_lam2
  let l3L := ipolyScale (d.L_plv / d.den_lam3) d.poly_lam3
  let l5L := ipolyScale (d.L_plv / d.den_lam5) d.poly_lam5
  let v0L := ipolyScale (d.L_plv / d.den_v0) d.poly_v0
  let v1L := ipolyScale (d.L_plv / d.den_v1) d.poly_v1
  let v2L := ipolyScale (d.L_plv / d.den_v2) d.poly_v2
  let bSq := ipolyMul bP bP
  let bpDb := ipolyAdd bP [Db]
  let bpDbSq := ipolyMul bpDb bpDb
  let aSq := ipolyMul aP aP
  let s00 := ipolyAdd
    (ipolyScale (2 * Da2) (ipolyMul omqS (ipolyMul (ipolySub [Db2] bSq) P0L)))
    (ipolyScale Da2 (ipolyMul qS (ipolyAdd
      (ipolyAdd (ipolyScale Db2 (ipolyAdd l0L l1L)) (ipolyMul bSq (ipolyAdd l2L l3L)))
      (ipolyMul bpDbSq l5L))))
  let s01 := ipolyAdd
    (ipolyAdd (ipolyScale (2 * Da2 * Db2) (ipolyMul omqS P1L))
      (ipolyScale (Da2 * Db2) (ipolyAdd (ipolyMul qS l0L) (ipolyScale Ds2 l1L))))
    (ipolyScale (Ds2 * Da2 * Db) (ipolyMul bpDb l5L))
  let s02 := ipolySub
    (ipolyAdd
      (ipolyAdd
        (ipolySub
          (ipolySub
            (ipolyScale 2 (ipolyMul omqS (ipolyAdd
              (ipolySub (ipolyScale (Da * Db) (ipolyMul (ipolyMul aP bP) P0L))
                        (ipolyScale (Da2 * Db) (ipolyMul bP P1L)))
              (ipolyScale (Da2 * Db2) P2L))))
            (ipolyScale (Ds2 * Da2 * Db2) l0L))
          (ipolyScale (Da2 * Db2) (ipolyMul qS l1L)))
        (ipolyScale (Da * Db) (ipolyMul (ipolyMul qS bP) (ipolyMul (ipolySub [Da] aP) l2L))))
      (ipolyScale Db (ipolyMul bP (ipolyMul (ipolySub [Ds2 * Da2] (ipolyScale Da (ipolyMul qS aP))) l3L))))
    (ipolyScale (Da * Db) (ipolyMul (ipolyMul qS aP) (ipolyMul bpDb l5L)))
  let s03 := ipolySub
    (ipolySub
      (ipolySub
        (ipolyScale (-(2 * Da2 * Db)) (ipolyMul omqS (ipolyMul bP P2L)))
        (ipolyScale (Ds2 * Da2 * Db) (ipolyMul bP l2L)))
      (ipolyScale (Da2 * Db) (ipolyMul qS (ipolyMul bP l3L))))
    (ipolyScale (Da2 * Db) (ipolyMul qS (ipolyMul bpDb l5L)))
  let s11 := ipolyAdd
    (ipolyScale (2 * Da2 * Db2) (ipolyMul omqS (ipolySub P3L v0L)))
    (ipolyScale (Ds2 * Da2 * Db2) (ipolyAdd (ipolyAdd l0L l1L) l5L))
  let s12 := ipolySub
    (ipolySub
      (ipolyScale (2 * Da2 * Db2) (ipolyMul omqS P4L))
      (ipolyScale (Ds2 * Da * Db2) (ipolyMul aP l5L)))
    (ipolyScale (Ds2 * Da2 * Db2) (ipolyAdd l0L l1L))
  let s13 := ipolyScale (-(Ds2 * Da2 * Db2)) l5L
  let s22 := ipolyAdd
    (ipolyAdd
      (ipolyAdd
        (ipolyAdd
          (ipolyScale (2 * Db2) (ipolyMul omqS (ipolyAdd
            (ipolyAdd (ipolyNeg (ipolyMul aSq P0L)) (ipolyScale (2 * Da) (ipolyMul aP P1L)))
            (ipolyScale Da2 (ipolySub (ipolySub P5L P3L) v1L)))))
          (ipolyScale (Ds2 * Da2 * Db2) (ipolyAdd l0L l1L)))
        (ipolyScale Db2 (ipolyMul (ipolyAdd (ipolySub (ipolyMul qS aSq) (ipolyScale (2 * Da) (ipolyMul qS aP))) [Ds2 * Da2]) l2L)))
      (ipolyScale Db2 (ipolyMul (ipolyAdd (ipolySub (ipolyMul qS aSq) (ipolyScale (2 * Ds2 * Da) aP)) [Ds2 * Da2]) l3L)))
    (ipolyScale Db2 (ipolyMul (ipolyMul qS aSq) l5L))
  let s23 := ipolyAdd
    (ipolyAdd
      (ipolyAdd
        (ipolyScale (2 * Da * Db2) (ipolyMul omqS (ipolySub (ipolyMul aP P2L) (ipolyScale Da P4L))))
        (ipolyScale (Ds2 * Da * Db2) (ipolyMul (ipolySub aP [Da]) l2L)))
      (ipolyScale (Da * Db2) (ipolyMul (ipolySub (ipolyMul qS aP) [Ds2 * Da]) l3L)))
    (ipolyScale (Da * Db2) (ipolyMul (ipolyMul qS aP) l5L))
  let s33 := ipolyAdd
    (ipolyScale (2 * Da2 * Db2) (ipolyMul omqS (ipolySub (ipolyNeg P5L) v2L)))
    (ipolyScale (Ds2 * Da2 * Db2) (ipolyAdd (ipolyAdd l2L l3L) l5L))
  (s00, s01, s02, s03, s11, s12, s13, s22, s23, s33)

/-- Decidable pure-`Int` checker verifying that EVERY polynomial in a Heavy-Ball continuum patch
    (`P_d1..P_d3`, `S_d1..S_d4`, `cf`, `one_minus_cf`, `lam2`, `c1`) is **exact-algebraically
    reconstructed** from `(α(u), β(u), q = -(sLo + u)², P(u), λ(u), v(u))`! -/
def hb1PatchReconstructOk (d : HB1PatchData) : Bool :=
  let divOk := fun (L D : Int) => (0 < D) && ((L / D) * D == L)
  let densPos := (0 < d.sLoDen) && (0 < d.alphaDen) && (0 < d.betaDen) &&
    (0 < d.L_P) && (0 < d.L_plv) && (0 < d.L_fb) && (0 < d.L_c1)
  let PDiv := divOk d.L_P d.P0Den && divOk d.L_P d.P1Den && divOk d.L_P d.P2Den &&
    divOk d.L_P d.P3Den && divOk d.L_P d.P4Den && divOk d.L_P d.P5Den &&
    divOk d.L_P d.den_P_d1 && divOk (d.L_P * d.L_P) d.den_P_d2 &&
    divOk (d.L_P * d.L_P * d.L_P) d.den_P_d3
  let C := (d.sLoDen * d.sLoDen) * (d.alphaDen * d.alphaDen) * (d.betaDen * d.betaDen) * d.L_plv
  let S_den := 2 * C
  let SDiv := divOk d.L_plv d.P0Den && divOk d.L_plv d.P1Den && divOk d.L_plv d.P2Den &&
    divOk d.L_plv d.P3Den && divOk d.L_plv d.P4Den && divOk d.L_plv d.P5Den &&
    divOk d.L_plv d.den_lam0 && divOk d.L_plv d.den_lam1 && divOk d.L_plv d.den_lam2 &&
    divOk d.L_plv d.den_lam3 && divOk d.L_plv d.den_lam5 &&
    divOk d.L_plv d.den_v0 && divOk d.L_plv d.den_v1 && divOk d.L_plv d.den_v2 &&
    divOk S_den d.den_S_d1 && divOk (S_den * S_den) d.den_S_d2 &&
    divOk (S_den * S_den * S_den) d.den_S_d3 && divOk (S_den * S_den * S_den * S_den) d.den_S_d4
  let fbDiv := divOk d.L_fb d.den_lam0 && divOk d.L_fb d.den_lam1 && divOk d.L_fb d.den_lam2 &&
    divOk d.L_fb d.den_lam3 && divOk d.L_fb d.den_lam5 &&
    divOk d.L_fb d.den_cf && divOk d.L_fb d.den_one_minus_cf
  let c1Div := divOk d.L_c1 d.den_v0 && divOk d.L_c1 d.den_v1 && divOk d.L_c1 d.den_v2 &&
    divOk d.L_c1 d.c1Den
  -- 1. f-balance and cf + (1 - cf) = 1:
  let l0fb := ipolyScale (d.L_fb / d.den_lam0) d.poly_lam0
  let l1fb := ipolyScale (d.L_fb / d.den_lam1) d.poly_lam1
  let l2fb := ipolyScale (d.L_fb / d.den_lam2) d.poly_lam2
  let l3fb := ipolyScale (d.L_fb / d.den_lam3) d.poly_lam3
  let l5fb := ipolyScale (d.L_fb / d.den_lam5) d.poly_lam5
  let cffb := ipolyScale (d.L_fb / d.den_cf) d.poly_cf
  let omcffb := ipolyScale (d.L_fb / d.den_one_minus_cf) d.poly_one_minus_cf
  let fbOk :=
    ipolyEq cffb (ipolySub (ipolySub l0fb l1fb) l5fb) &&
    ipolyEq (ipolyAdd cffb omcffb) [d.L_fb] &&
    ipolyEq l2fb (ipolyAdd (ipolyAdd (ipolyAdd (ipolySub [d.L_fb] l0fb) l1fb) l3fb) (ipolyScale 2 l5fb))
  -- 2. c1 = 2 * (v0 + v1 + v2):
  let v0c := ipolyScale (d.L_c1 / d.den_v0) d.poly_v0
  let v1c := ipolyScale (d.L_c1 / d.den_v1) d.poly_v1
  let v2c := ipolyScale (d.L_c1 / d.den_v2) d.poly_v2
  let c1c := ipolyScale (d.L_c1 / d.c1Den) d.c1Poly
  let c1Ok := ipolyEq c1c (ipolyScale 2 (ipolyAdd (ipolyAdd v0c v1c) v2c))
  -- 3. P_d1, P_d2, P_d3 reconstructed from P0..P5:
  let p0 := ipolyScale (d.L_P / d.P0Den) d.P0Poly
  let p1 := ipolyScale (d.L_P / d.P1Den) d.P1Poly
  let p2 := ipolyScale (d.L_P / d.P2Den) d.P2Poly
  let p3 := ipolyScale (d.L_P / d.P3Den) d.P3Poly
  let p4 := ipolyScale (d.L_P / d.P4Den) d.P4Poly
  let p5 := ipolyScale (d.L_P / d.P5Den) d.P5Poly
  let POk :=
    ipolyEq p0 (ipolyScale (d.L_P / d.den_P_d1) d.poly_P_d1) &&
    ipolyEq (ipolyDet2 p0 p1 p3) (ipolyScale ((d.L_P * d.L_P) / d.den_P_d2) d.poly_P_d2) &&
    ipolyEq (ipolyDet3 p0 p1 p2 p3 p4 p5) (ipolyScale ((d.L_P * d.L_P * d.L_P) / d.den_P_d3) d.poly_P_d3)
  -- 4. S_d1, S_d2, S_d3, S_d4 reconstructed from (alpha, beta, q, P, lam, v):
  let (s00, s01, s02, s03, s11, s12, s13, s22, s23, s33) := hb1PatchS2Polys d
  let SOk :=
    ipolyEq s00 (ipolyScale (S_den / d.den_S_d1) d.poly_S_d1) &&
    ipolyEq (ipolyDet2 s00 s01 s11) (ipolyScale ((S_den * S_den) / d.den_S_d2) d.poly_S_d2) &&
    ipolyEq (ipolyDet3 s00 s01 s02 s11 s12 s22) (ipolyScale ((S_den * S_den * S_den) / d.den_S_d3) d.poly_S_d3) &&
    ipolyEq (ipolyDet4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33)
      (ipolyScale ((S_den * S_den * S_den * S_den) / d.den_S_d4) d.poly_S_d4)
  densPos && PDiv && SDiv && fbDiv && c1Div && fbOk && c1Ok && POk && SOk

private theorem ofInt_scale_div_eq {K : Type u} [OrderedField K] {L D : Int} (p : List Int) (u : K)
    (hD : 0 < D) (hdiv : (L / D) * D = L) :
    evalIPoly K (ipolyScale (L / D) p) u = ofInt K L * (evalIPoly K p u / ofInt K D) := by
  rw [evalIPoly_scale]
  have hDpos : (0 : K) < ofInt K D := ofInt_pos hD
  have hDne : ofInt K D ≠ 0 := ne_of_gt hDpos
  apply mul_right_cancel hDne
  have h1 : ofInt K (L / D) * evalIPoly K p u * ofInt K D =
      (ofInt K (L / D) * ofInt K D) * evalIPoly K p u := by ac_rfl
  have h2 : ofInt K L * (evalIPoly K p u / ofInt K D) * ofInt K D =
      ofInt K L * ((evalIPoly K p u / ofInt K D) * ofInt K D) := by ac_rfl
  rw [h1, h2, ← ofInt_mul, hdiv, div_mul_cancel _ hDne]

private theorem pos_of_mul_pos_eq {K : Type u} [OrderedField K] {C x rhs : K}
    (hC : 0 < C) (heq : C * x = rhs) (hrhs : 0 < rhs) : 0 < x := by
  have h1 : 0 < C * x := by rw [heq]; exact hrhs
  have hinv : 0 < 1 / C := div_pos OrderedField.zero_lt_one hC
  have h2 := OrderedField.mul_pos hinv h1
  have ha : (1 / C) * (C * x) = ((1 / C) * C) * x := by ac_rfl
  rw [ha, div_mul_cancel 1 (ne_of_gt hC), OrderedField.one_mul] at h2
  exact h2

private theorem mul_left_cancel_of_ne {K : Type u} [OrderedField K] {c x y : K}
    (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  apply mul_right_cancel hc
  rw [OrderedField.mul_comm x c, OrderedField.mul_comm y c]; exact h

/-- **Generic Soundness Theorem for Any Heavy-Ball Continuum Patch**:
    From `hb1PatchReconstructOk d = true` plus Bernstein positivity of the 15 Lyapunov
    polynomials (`lam0,1,2,3,5`, `cf`, `one_minus_cf`, `v0,1,2`, `P_d1..P_d3`, `S_d1..S_d4`),
    certifies the concrete trajectory stationarity bound on ANY Heavy-Ball trajectory in
    ANY `[OrderedField K]` and `[InnerSpace K E]`! -/
theorem hb1Patch_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (d : HB1PatchData) (hrec : hb1PatchReconstructOk d = true)
    {s u : K} (hs0 : 0 < s)
    (hs_eq : s = ofInt K d.sLoNum / ofInt K d.sLoDen + u)
    (hl0p : 0 < evalIPoly K d.poly_lam0 u) (hl1p : 0 < evalIPoly K d.poly_lam1 u)
    (hl2p : 0 < evalIPoly K d.poly_lam2 u) (hl3p : 0 < evalIPoly K d.poly_lam3 u)
    (hl5p : 0 < evalIPoly K d.poly_lam5 u)
    (hcfp : 0 < evalIPoly K d.poly_cf u) (homcfp : 0 < evalIPoly K d.poly_one_minus_cf u)
    (hv0p : 0 < evalIPoly K d.poly_v0 u) (hv1p : 0 < evalIPoly K d.poly_v1 u)
    (hv2p : 0 < evalIPoly K d.poly_v2 u)
    (hPd1p : 0 < evalIPoly K d.poly_P_d1 u) (hPd2p : 0 < evalIPoly K d.poly_P_d2 u)
    (hPd3p : 0 < evalIPoly K d.poly_P_d3 u)
    (hSd1p : 0 < evalIPoly K d.poly_S_d1 u) (hSd2p : 0 < evalIPoly K d.poly_S_d2 u)
    (hSd3p : 0 < evalIPoly K d.poly_S_d3 u) (hSd4p : 0 < evalIPoly K d.poly_S_d4 u)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1))
    (hhb : ∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
      InnerSpace.smul (-(evalIPoly K d.alphaPoly u / ofInt K d.alphaDen)) (g (x (k + 1))) +
      InnerSpace.smul (evalIPoly K d.betaPoly u / ofInt K d.betaDen) (x (k + 1) - x k))
    (hgmin : ∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) :
    (1 + (evalIPoly K d.c1Poly u / ofInt K d.c1Den) * ofNat K M) * gmin ≤
      twoK K * hb1ContPot
        (evalIPoly K d.poly_cf u / ofInt K d.den_cf)
        (evalIPoly K d.P0Poly u / ofInt K d.P0Den)
        (evalIPoly K d.P1Poly u / ofInt K d.P1Den)
        (evalIPoly K d.P2Poly u / ofInt K d.P2Den)
        (evalIPoly K d.P3Poly u / ofInt K d.P3Den)
        (evalIPoly K d.P4Poly u / ofInt K d.P4Den)
        (evalIPoly K d.P5Poly u / ofInt K d.P5Den)
        f g x f_star 0 := by
  unfold hb1PatchReconstructOk at hrec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrec
  rcases hrec with ⟨⟨⟨⟨⟨⟨⟨⟨hdens, hPDiv⟩, hSDiv⟩, hfbDiv⟩, hc1Div⟩, hfbOk⟩, hc1Ok⟩, hPOk⟩, hSOk⟩
  rcases hdens with ⟨⟨⟨⟨⟨⟨hsLoD_p, haD_p⟩, hbD_p⟩, hLP_p⟩, hLplv_p⟩, hLfb_p⟩, hLc1_p⟩
  rcases hPDiv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0_p, hP0_dP⟩, ⟨hP1_p, hP1_dP⟩⟩, ⟨hP2_p, hP2_dP⟩⟩, ⟨hP3_p, hP3_dP⟩⟩,
    ⟨hP4_p, hP4_dP⟩⟩, ⟨hP5_p, hP5_dP⟩⟩, ⟨hPd1_p, hPd1_dP⟩⟩, ⟨hPd2_p, hPd2_dP⟩⟩, ⟨hPd3_p, hPd3_dP⟩⟩
  rcases hSDiv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hP0_dS⟩, ⟨_, hP1_dS⟩⟩, ⟨_, hP2_dS⟩⟩, ⟨_, hP3_dS⟩⟩,
    ⟨_, hP4_dS⟩⟩, ⟨_, hP5_dS⟩⟩, ⟨hl0_p, hl0_dS⟩⟩, ⟨hl1_p, hl1_dS⟩⟩, ⟨hl2_p, hl2_dS⟩⟩,
    ⟨hl3_p, hl3_dS⟩⟩, ⟨hl5_p, hl5_dS⟩⟩, ⟨hv0_p, hv0_dS⟩⟩, ⟨hv1_p, hv1_dS⟩⟩, ⟨hv2_p, hv2_dS⟩⟩,
    ⟨hSd1_p, hSd1_dS⟩⟩, ⟨hSd2_p, hSd2_dS⟩⟩, ⟨hSd3_p, hSd3_dS⟩⟩, ⟨hSd4_p, hSd4_dS⟩⟩
  rcases hfbDiv with ⟨⟨⟨⟨⟨⟨⟨_, hl0_df⟩, ⟨_, hl1_df⟩⟩, ⟨_, hl2_df⟩⟩, ⟨_, hl3_df⟩⟩,
    ⟨_, hl5_df⟩⟩, ⟨hcf_p, hcf_df⟩⟩, ⟨homcf_p, homcf_df⟩⟩
  rcases hc1Div with ⟨⟨⟨⟨_, hv0_dc⟩, ⟨_, hv1_dc⟩⟩, ⟨_, hv2_dc⟩⟩, ⟨hc1_p, hc1_dc⟩⟩
  rcases hfbOk with ⟨⟨hfb_cf, hfb_omcf⟩, hfb_l2⟩
  rcases hPOk with ⟨⟨hP_id1, hP_id2⟩, hP_id3⟩
  rcases hSOk with ⟨⟨⟨hS_id1, hS_id2⟩, hS_id3⟩, hS_id4⟩
  -- Abbreviations in K:
  let q : K := -(s * s)
  let a : K := evalIPoly K d.alphaPoly u / ofInt K d.alphaDen
  let b : K := evalIPoly K d.betaPoly u / ofInt K d.betaDen
  let P0 : K := evalIPoly K d.P0Poly u / ofInt K d.P0Den
  let P1 : K := evalIPoly K d.P1Poly u / ofInt K d.P1Den
  let P2 : K := evalIPoly K d.P2Poly u / ofInt K d.P2Den
  let P3 : K := evalIPoly K d.P3Poly u / ofInt K d.P3Den
  let P4 : K := evalIPoly K d.P4Poly u / ofInt K d.P4Den
  let P5 : K := evalIPoly K d.P5Poly u / ofInt K d.P5Den
  let l0 : K := evalIPoly K d.poly_lam0 u / ofInt K d.den_lam0
  let l1 : K := evalIPoly K d.poly_lam1 u / ofInt K d.den_lam1
  let l2 : K := evalIPoly K d.poly_lam2 u / ofInt K d.den_lam2
  let l3 : K := evalIPoly K d.poly_lam3 u / ofInt K d.den_lam3
  let l5 : K := evalIPoly K d.poly_lam5 u / ofInt K d.den_lam5
  let v0 : K := evalIPoly K d.poly_v0 u / ofInt K d.den_v0
  let v1 : K := evalIPoly K d.poly_v1 u / ofInt K d.den_v1
  let v2 : K := evalIPoly K d.poly_v2 u / ofInt K d.den_v2
  let cf : K := evalIPoly K d.poly_cf u / ofInt K d.den_cf
  let omcf : K := evalIPoly K d.poly_one_minus_cf u / ofInt K d.den_one_minus_cf
  let c1 : K := evalIPoly K d.c1Poly u / ofInt K d.c1Den
  -- 1 - q = 1 + s² > 0:
  have h1mq_pos : 0 < 1 - q := by
    change 0 < 1 - -(s * s)
    rw [OrderedField.sub_eq_add_neg, neg_neg]
    exact add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hs0 hs0)
  -- Nonnegativity of l_r, v_i, cf, 1 - cf:
  have hl0_nn : 0 ≤ l0 := le_of_lt (div_pos hl0p (ofInt_pos hl0_p))
  have hl1_nn : 0 ≤ l1 := le_of_lt (div_pos hl1p (ofInt_pos hl1_p))
  have hl2_nn : 0 ≤ l2 := le_of_lt (div_pos hl2p (ofInt_pos hl2_p))
  have hl3_nn : 0 ≤ l3 := le_of_lt (div_pos hl3p (ofInt_pos hl3_p))
  have hl5_nn : 0 ≤ l5 := le_of_lt (div_pos hl5p (ofInt_pos hl5_p))
  have hv0_nn : 0 ≤ v0 := le_of_lt (div_pos hv0p (ofInt_pos hv0_p))
  have hv1_nn : 0 ≤ v1 := le_of_lt (div_pos hv1p (ofInt_pos hv1_p))
  have hv2_nn : 0 ≤ v2 := le_of_lt (div_pos hv2p (ofInt_pos hv2_p))
  have hcf_nn : 0 ≤ cf := le_of_lt (div_pos hcfp (ofInt_pos hcf_p))
  have homcf_nn : 0 ≤ omcf := le_of_lt (div_pos homcfp (ofInt_pos homcf_p))
  -- Exact f-balance identities from hfb_cf, hfb_omcf, hfb_l2:
  have hLfb_pos : (0 : K) < ofInt K d.L_fb := ofInt_pos hLfb_p
  have hLfb_ne : ofInt K d.L_fb ≠ 0 := ne_of_gt hLfb_pos
  have hcf_eq : cf = l0 - l1 - l5 := by
    apply mul_left_cancel_of_ne hLfb_ne
    have h := evalIPoly_eq_of_ipolyEq (K := K) hfb_cf u
    simp only [evalIPoly_sub] at h
    rw [ofInt_scale_div_eq _ u hcf_p (beq_iff_eq.mp hcf_df),
        ofInt_scale_div_eq _ u hl0_p (beq_iff_eq.mp hl0_df),
        ofInt_scale_div_eq _ u hl1_p (beq_iff_eq.mp hl1_df),
        ofInt_scale_div_eq _ u hl5_p (beq_iff_eq.mp hl5_df)] at h
    rw [left_distrib_sub, left_distrib_sub]; exact h
  have hcf_le1 : cf ≤ 1 := by
    have hsum : cf + omcf = 1 := by
      apply mul_left_cancel_of_ne hLfb_ne
      have h := evalIPoly_eq_of_ipolyEq (K := K) hfb_omcf u
      simp only [evalIPoly_add, evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero] at h
      rw [ofInt_scale_div_eq _ u hcf_p (beq_iff_eq.mp hcf_df),
          ofInt_scale_div_eq _ u homcf_p (beq_iff_eq.mp homcf_df)] at h
      rw [OrderedField.left_distrib, mul_one]; exact h
    have hle := add_le_add (OrderedField.le_refl cf) homcf_nn
    rw [add_zero, hsum] at hle; exact hle
  have hl2_eq : l2 = 1 - l0 + l1 + l3 + twoK K * l5 := by
    apply mul_left_cancel_of_ne hLfb_ne
    have h := evalIPoly_eq_of_ipolyEq (K := K) hfb_l2 u
    conv at h => rhs; rw [evalIPoly_add, evalIPoly_add, evalIPoly_add, evalIPoly_sub, evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, evalIPoly_scale (2 : Int)]
    rw [ofInt_scale_div_eq _ u hl2_p (beq_iff_eq.mp hl2_df),
        ofInt_scale_div_eq _ u hl0_p (beq_iff_eq.mp hl0_df),
        ofInt_scale_div_eq _ u hl1_p (beq_iff_eq.mp hl1_df),
        ofInt_scale_div_eq _ u hl3_p (beq_iff_eq.mp hl3_df),
        ofInt_scale_div_eq _ u hl5_p (beq_iff_eq.mp hl5_df)] at h
    have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK
    rw [h2] at h
    simp only [OrderedField.left_distrib, left_distrib_sub, mul_one]
    have ha : twoK K * (ofInt K d.L_fb * l5) = ofInt K d.L_fb * (twoK K * l5) := by ac_rfl
    rw [ha] at h; exact h
  have hc1_eq : c1 = twoK K * (v0 + v1 + v2) := by
    have hLc1_ne : ofInt K d.L_c1 ≠ 0 := ne_of_gt (ofInt_pos hLc1_p)
    apply mul_left_cancel_of_ne hLc1_ne
    have h := evalIPoly_eq_of_ipolyEq (K := K) hc1Ok u
    conv at h => rhs; rw [evalIPoly_scale, evalIPoly_add, evalIPoly_add]
    rw [ofInt_scale_div_eq _ u hc1_p (beq_iff_eq.mp hc1_dc),
        ofInt_scale_div_eq _ u hv0_p (beq_iff_eq.mp hv0_dc),
        ofInt_scale_div_eq _ u hv1_p (beq_iff_eq.mp hv1_dc),
        ofInt_scale_div_eq _ u hv2_p (beq_iff_eq.mp hv2_dc)] at h
    have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK
    rw [h2] at h
    have ha : ofInt K d.L_c1 * (twoK K * (v0 + v1 + v2)) =
        twoK K * (ofInt K d.L_c1 * v0 + ofInt K d.L_c1 * v1 + ofInt K d.L_c1 * v2) := by
      simp only [OrderedField.left_distrib]; ac_rfl
    rw [ha]; exact h
  -- Positive leading minors of P from hPOk:
  have hLP_pos : (0 : K) < ofInt K d.L_P := ofInt_pos hLP_p
  have hP1 : 0 < P0 := by
    have h := evalIPoly_eq_of_ipolyEq (K := K) hP_id1 u
    rw [ofInt_scale_div_eq _ u hP0_p (beq_iff_eq.mp hP0_dP),
        ofInt_scale_div_eq _ u hPd1_p (beq_iff_eq.mp hPd1_dP)] at h
    exact pos_of_mul_pos_eq hLP_pos h (OrderedField.mul_pos hLP_pos (div_pos hPd1p (ofInt_pos hPd1_p)))
  have hP2 : 0 < P0 * P3 - P1 * P1 := by
    have h := evalIPoly_eq_of_ipolyEq (K := K) hP_id2 u
    rw [evalIPoly_ipolyDet2,
        ofInt_scale_div_eq _ u hP0_p (beq_iff_eq.mp hP0_dP),
        ofInt_scale_div_eq _ u hP1_p (beq_iff_eq.mp hP1_dP),
        ofInt_scale_div_eq _ u hP3_p (beq_iff_eq.mp hP3_dP),
        ofInt_scale_div_eq _ u hPd2_p (beq_iff_eq.mp hPd2_dP),
        det2_scale, ofInt_mul] at h
    exact pos_of_mul_pos_eq (OrderedField.mul_pos hLP_pos hLP_pos) h
      (OrderedField.mul_pos (OrderedField.mul_pos hLP_pos hLP_pos) (div_pos hPd2p (ofInt_pos hPd2_p)))
  have hP3 : 0 < det3 P0 P1 P2 P3 P4 P5 := by
    have h := evalIPoly_eq_of_ipolyEq (K := K) hP_id3 u
    rw [evalIPoly_ipolyDet3,
        ofInt_scale_div_eq _ u hP0_p (beq_iff_eq.mp hP0_dP),
        ofInt_scale_div_eq _ u hP1_p (beq_iff_eq.mp hP1_dP),
        ofInt_scale_div_eq _ u hP2_p (beq_iff_eq.mp hP2_dP),
        ofInt_scale_div_eq _ u hP3_p (beq_iff_eq.mp hP3_dP),
        ofInt_scale_div_eq _ u hP4_p (beq_iff_eq.mp hP4_dP),
        ofInt_scale_div_eq _ u hP5_p (beq_iff_eq.mp hP5_dP),
        ofInt_scale_div_eq _ u hPd3_p (beq_iff_eq.mp hPd3_dP),
        det3_scale, ofInt_mul, ofInt_mul] at h
    exact pos_of_mul_pos_eq (OrderedField.mul_pos (OrderedField.mul_pos hLP_pos hLP_pos) hLP_pos) h
      (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hLP_pos hLP_pos) hLP_pos)
        (div_pos hPd3p (ofInt_pos hPd3_p)))
  -- Evaluate all 10 entries of hb1PatchS2Polys d as C * hb1S2_ij!
  let Ds : K := ofInt K d.sLoDen
  let Da : K := ofInt K d.alphaDen
  let Db : K := ofInt K d.betaDen
  let L : K := ofInt K d.L_plv
  let CK : K := (Ds * Ds) * (Da * Da) * (Db * Db) * L
  have hDs_pos : 0 < Ds := ofInt_pos hsLoD_p
  have hDa_pos : 0 < Da := ofInt_pos haD_p
  have hDb_pos : 0 < Db := ofInt_pos hbD_p
  have hL_pos : 0 < L := ofInt_pos hLplv_p
  have hCK_pos : 0 < CK := OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos
    (OrderedField.mul_pos hDs_pos hDs_pos) (OrderedField.mul_pos hDa_pos hDa_pos))
    (OrderedField.mul_pos hDb_pos hDb_pos)) hL_pos
  have hSden_pos : (0 : K) < ofInt K (2 * ((d.sLoDen * d.sLoDen) * (d.alphaDen * d.alphaDen) * (d.betaDen * d.betaDen) * d.L_plv)) := by
    simp only [ofInt_mul]
    exact OrderedField.mul_pos (ofInt_pos (by decide)) hCK_pos
  have hsP_ev : evalIPoly K [d.sLoNum, d.sLoDen] u = Ds * s := by
    simp only [evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero]
    rw [hs_eq, OrderedField.left_distrib, mul_div_cancel _ (ne_of_gt hDs_pos), OrderedField.mul_comm u Ds]
  have hqS_ev : evalIPoly K (ipolyNeg (ipolyMul [d.sLoNum, d.sLoDen] [d.sLoNum, d.sLoDen])) u = (Ds * Ds) * q := by
    simp only [evalIPoly_neg, evalIPoly_mul, hsP_ev, q, mul_neg]; ac_rfl
  have homqS_ev : evalIPoly K (ipolySub [d.sLoDen * d.sLoDen] (ipolyNeg (ipolyMul [d.sLoNum, d.sLoDen] [d.sLoNum, d.sLoDen]))) u =
      (Ds * Ds) * (1 - q) := by
    simp only [evalIPoly_sub, evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, hqS_ev, ofInt_mul]
    rw [left_distrib_sub, mul_one]
  have haP_ev : evalIPoly K d.alphaPoly u = Da * a := by
    dsimp only [a, Da]; rw [mul_div_cancel _ (ne_of_gt hDa_pos)]
  have hbP_ev : evalIPoly K d.betaPoly u = Db * b := by
    dsimp only [b, Db]; rw [mul_div_cancel _ (ne_of_gt hDb_pos)]
  have h2K : ofInt K 2 = twoK K := ofNat_two_eq_twoK
  have hP0L : evalIPoly K (ipolyScale (d.L_plv / d.P0Den) d.P0Poly) u = L * P0 := ofInt_scale_div_eq _ u hP0_p (beq_iff_eq.mp hP0_dS)
  have hP1L : evalIPoly K (ipolyScale (d.L_plv / d.P1Den) d.P1Poly) u = L * P1 := ofInt_scale_div_eq _ u hP1_p (beq_iff_eq.mp hP1_dS)
  have hP2L : evalIPoly K (ipolyScale (d.L_plv / d.P2Den) d.P2Poly) u = L * P2 := ofInt_scale_div_eq _ u hP2_p (beq_iff_eq.mp hP2_dS)
  have hP3L : evalIPoly K (ipolyScale (d.L_plv / d.P3Den) d.P3Poly) u = L * P3 := ofInt_scale_div_eq _ u hP3_p (beq_iff_eq.mp hP3_dS)
  have hP4L : evalIPoly K (ipolyScale (d.L_plv / d.P4Den) d.P4Poly) u = L * P4 := ofInt_scale_div_eq _ u hP4_p (beq_iff_eq.mp hP4_dS)
  have hP5L : evalIPoly K (ipolyScale (d.L_plv / d.P5Den) d.P5Poly) u = L * P5 := ofInt_scale_div_eq _ u hP5_p (beq_iff_eq.mp hP5_dS)
  have hl0L : evalIPoly K (ipolyScale (d.L_plv / d.den_lam0) d.poly_lam0) u = L * l0 := ofInt_scale_div_eq _ u hl0_p (beq_iff_eq.mp hl0_dS)
  have hl1L : evalIPoly K (ipolyScale (d.L_plv / d.den_lam1) d.poly_lam1) u = L * l1 := ofInt_scale_div_eq _ u hl1_p (beq_iff_eq.mp hl1_dS)
  have hl2L : evalIPoly K (ipolyScale (d.L_plv / d.den_lam2) d.poly_lam2) u = L * l2 := ofInt_scale_div_eq _ u hl2_p (beq_iff_eq.mp hl2_dS)
  have hl3L : evalIPoly K (ipolyScale (d.L_plv / d.den_lam3) d.poly_lam3) u = L * l3 := ofInt_scale_div_eq _ u hl3_p (beq_iff_eq.mp hl3_dS)
  have hl5L : evalIPoly K (ipolyScale (d.L_plv / d.den_lam5) d.poly_lam5) u = L * l5 := ofInt_scale_div_eq _ u hl5_p (beq_iff_eq.mp hl5_dS)
  have hv0L : evalIPoly K (ipolyScale (d.L_plv / d.den_v0) d.poly_v0) u = L * v0 := ofInt_scale_div_eq _ u hv0_p (beq_iff_eq.mp hv0_dS)
  have hv1L : evalIPoly K (ipolyScale (d.L_plv / d.den_v1) d.poly_v1) u = L * v1 := ofInt_scale_div_eq _ u hv1_p (beq_iff_eq.mp hv1_dS)
  have hv2L : evalIPoly K (ipolyScale (d.L_plv / d.den_v2) d.poly_v2) u = L * v2 := ofInt_scale_div_eq _ u hv2_p (beq_iff_eq.mp hv2_dS)
  -- Match each of the 10 reconstructed entries of hb1PatchS2Polys d with CK * hb1S2_ij:
  have hs00_ev : evalIPoly K (hb1PatchS2Polys d).1 u = CK * hb1S2_00 q b P0 l0 l1 l2 l3 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale,
      evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, hqS_ev, homqS_ev, hbP_ev, hP0L, hl0L, hl1L, hl2L, hl3L, hl5L,
      ofInt_mul, h2K, hb1S2_00, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, OrderedField.one_mul, mul_neg, neg_mul]; ac_rfl
  have hs01_ev : evalIPoly K (hb1PatchS2Polys d).2.1 u = CK * hb1S2_01 q b P1 l0 l1 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_mul, evalIPoly_scale,
      evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, hqS_ev, homqS_ev, hbP_ev, hP1L, hl0L, hl1L, hl5L,
      ofInt_mul, h2K, hb1S2_01, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, OrderedField.one_mul, mul_neg, neg_mul]; ac_rfl
  have hs02_ev : evalIPoly K (hb1PatchS2Polys d).2.2.1 u = CK * hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale,
      evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, hqS_ev, homqS_ev, haP_ev, hbP_ev,
      hP0L, hP1L, hP2L, hl0L, hl1L, hl2L, hl3L, hl5L, ofInt_mul, h2K, hb1S2_02, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
  have hs03_ev : evalIPoly K (hb1PatchS2Polys d).2.2.2.1 u = CK * hb1S2_03 q b P2 l2 l3 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale,
      evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, hqS_ev, homqS_ev, hbP_ev,
      hP2L, hl2L, hl3L, hl5L, ofInt_neg, ofInt_mul, h2K, hb1S2_03, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
  have hs11_ev : evalIPoly K (hb1PatchS2Polys d).2.2.2.2.1 u = CK * hb1S2_11 q P3 v0 l0 l1 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale,
      homqS_ev, hP3L, hv0L, hl0L, hl1L, hl5L, ofInt_mul, h2K, hb1S2_11, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
  have hs12_ev : evalIPoly K (hb1PatchS2Polys d).2.2.2.2.2.1 u = CK * hb1S2_12 q a P4 l0 l1 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale,
      homqS_ev, haP_ev, hP4L, hl0L, hl1L, hl5L, ofInt_mul, h2K, hb1S2_12, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, mul_neg, neg_mul, neg_add]; ac_rfl
  have hs13_ev : evalIPoly K (hb1PatchS2Polys d).2.2.2.2.2.2.1 u = CK * hb1S2_13 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_scale, hl5L, ofInt_neg, ofInt_mul, hb1S2_13, CK, Ds, Da, Db, L]
    simp only [mul_neg, neg_mul]; ac_rfl
  have hs22_ev : evalIPoly K (hb1PatchS2Polys d).2.2.2.2.2.2.2.1 u = CK * hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_neg, evalIPoly_mul, evalIPoly_scale,
      evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, hqS_ev, homqS_ev, haP_ev,
      hP0L, hP1L, hP3L, hP5L, hv1L, hl0L, hl1L, hl2L, hl3L, hl5L, ofInt_mul, h2K, hb1S2_22, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
  have hs23_ev : evalIPoly K (hb1PatchS2Polys d).2.2.2.2.2.2.2.2.1 u = CK * hb1S2_23 q a P2 P4 l2 l3 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_scale,
      evalIPoly_cons, evalIPoly_nil, mul_zero, add_zero, hqS_ev, homqS_ev, haP_ev,
      hP2L, hP4L, hl2L, hl3L, hl5L, ofInt_mul, h2K, hb1S2_23, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      OrderedField.one_mul, mul_neg, neg_mul]; ac_rfl
  have hs33_ev : evalIPoly K (hb1PatchS2Polys d).2.2.2.2.2.2.2.2.2 u = CK * hb1S2_33 q P5 v2 l2 l3 l5 := by
    simp only [hb1PatchS2Polys, evalIPoly_add, evalIPoly_sub, evalIPoly_neg, evalIPoly_mul, evalIPoly_scale,
      homqS_ev, hP5L, hv2L, hl2L, hl3L, hl5L, ofInt_mul, h2K, hb1S2_33, CK, Ds, Da, Db, L]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
  -- Positive leading minors of (2*S_sc) from hSOk:
  have hS1 : 0 < hb1S2_00 q b P0 l0 l1 l2 l3 l5 := by
    have h := evalIPoly_eq_of_ipolyEq (K := K) hS_id1 u
    rw [hs00_ev, ofInt_scale_div_eq _ u hSd1_p (beq_iff_eq.mp hSd1_dS)] at h
    exact pos_of_mul_pos_eq hCK_pos h (OrderedField.mul_pos hSden_pos (div_pos hSd1p (ofInt_pos hSd1_p)))
  have hS2 : 0 < hb1S2_00 q b P0 l0 l1 l2 l3 l5 * hb1S2_11 q P3 v0 l0 l1 l5 -
      hb1S2_01 q b P1 l0 l1 l5 * hb1S2_01 q b P1 l0 l1 l5 := by
    have h := evalIPoly_eq_of_ipolyEq (K := K) hS_id2 u
    rw [evalIPoly_ipolyDet2, hs00_ev, hs01_ev, hs11_ev, det2_scale,
        ofInt_scale_div_eq _ u hSd2_p (beq_iff_eq.mp hSd2_dS), ofInt_mul] at h
    exact pos_of_mul_pos_eq (OrderedField.mul_pos hCK_pos hCK_pos) h
      (OrderedField.mul_pos (OrderedField.mul_pos hSden_pos hSden_pos) (div_pos hSd2p (ofInt_pos hSd2_p)))
  have hS3 : 0 < det3 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
      (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_11 q P3 v0 l0 l1 l5)
      (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5) := by
    have h := evalIPoly_eq_of_ipolyEq (K := K) hS_id3 u
    rw [evalIPoly_ipolyDet3, hs00_ev, hs01_ev, hs02_ev, hs11_ev, hs12_ev, hs22_ev, det3_scale,
        ofInt_scale_div_eq _ u hSd3_p (beq_iff_eq.mp hSd3_dS), ofInt_mul, ofInt_mul] at h
    exact pos_of_mul_pos_eq (OrderedField.mul_pos (OrderedField.mul_pos hCK_pos hCK_pos) hCK_pos) h
      (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hSden_pos hSden_pos) hSden_pos)
        (div_pos hSd3p (ofInt_pos hSd3_p)))
  have hS4 : 0 < det4 (hb1S2_00 q b P0 l0 l1 l2 l3 l5) (hb1S2_01 q b P1 l0 l1 l5)
      (hb1S2_02 q a b P0 P1 P2 l0 l1 l2 l3 l5) (hb1S2_03 q b P2 l2 l3 l5)
      (hb1S2_11 q P3 v0 l0 l1 l5) (hb1S2_12 q a P4 l0 l1 l5) (hb1S2_13 l5)
      (hb1S2_22 q a P0 P1 P3 P5 v1 l0 l1 l2 l3 l5) (hb1S2_23 q a P2 P4 l2 l3 l5)
      (hb1S2_33 q P5 v2 l2 l3 l5) := by
    have h := evalIPoly_eq_of_ipolyEq (K := K) hS_id4 u
    rw [evalIPoly_ipolyDet4, hs00_ev, hs01_ev, hs02_ev, hs03_ev, hs11_ev, hs12_ev, hs13_ev,
        hs22_ev, hs23_ev, hs33_ev, det4_scale,
        ofInt_scale_div_eq _ u hSd4_p (beq_iff_eq.mp hSd4_dS), ofInt_mul, ofInt_mul, ofInt_mul] at h
    exact pos_of_mul_pos_eq (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hCK_pos hCK_pos) hCK_pos) hCK_pos) h
      (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hSden_pos hSden_pos) hSden_pos) hSden_pos)
        (div_pos hSd4p (ofInt_pos hSd4_p)))
  exact hb1_continuum_trajectory_with_lb h1mq_pos hcf_nn hcf_le1
    hl0_nn hl1_nn hl2_nn hl3_nn hl5_nn hv0_nn hv1_nn hv2_nn
    hc1_eq hcf_eq.symm hl2_eq hP1 hP2 hP3 hS1 hS2 hS3 hS4 M hlb hinterp hhb hgmin

namespace Patch0

def sLoNum : Int := 0
def sLoDen : Int := 1
def sHiNum : Int := 1
def sHiDen : Int := 7
def uBNum : Int := 1
def uBDen : Int := 7
def alphaDen : Int := 10
def alphaPoly : List Int := [19]
def betaDen : Int := 25
def betaPoly : List Int := [4]
def pivotDen : Int := 10
def pivotPoly : List Int := [10, -9]
def P0Den : Int := 295989550
def P0Poly : List Int := [304009912, -60012900, -30342025]
def P1Den : Int := 22172675
def P1Poly : List Int := [25004815, 16453654, 3451000]
def P2Den : Int := 224017780
def P2Poly : List Int := [193592830, 55465200, 3974509]
def P3Den : Int := 319760871
def P3Poly : List Int := [1169503236, 74869039, 6195582]
def P4Den : Int := 2146068
def P4Poly : List Int := [6259365, -2110172, -234360]
def P5Den : Int := 13294226
def P5Poly : List Int := [31286265, -24350810, -3478541]

def den_lam0 : Int := 3694761
def poly_lam0 : List Int := [6973803, -4378976, -612234]
def leaves_lam0 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 7, bs := [48816621, 46627133, 44350183] }
  ]
theorem check_lam0 : bernCoverOk poly_lam0 0 1 1 7 leaves_lam0 = true := by decide
theorem pos_lam0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_lam0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam0 hlo huB

def den_lam1 : Int := 88031736
def poly_lam1 : List Int := [7020936, -47601216, -9687253]
def leaves_lam1 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 49, bs := [344025864, 177421608, 1130099] }
  ]
theorem check_lam1 : bernCoverOk poly_lam1 0 1 1 7 leaves_lam1 = true := by decide
theorem pos_lam1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_lam1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam1 hlo huB

def den_lam2 : Int := 1449739326930421707710712
def poly_lam2 : List Int := [4890379298061045813366992, -7064862771814384911877048, -1298141165211719180575965]
def leaves_lam2 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 7, bs := [34232655086427320693568944, 30700223700520128237630420, 26982343576725547327323901] }
  ]
theorem check_lam2 : bernCoverOk poly_lam2 0 1 1 7 leaves_lam2 = true := by decide
theorem pos_lam2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_lam2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam2 hlo huB

def den_lam3 : Int := 48022443
def poly_lam3 : List Int := [27187309, -81890361, -14224518]
def leaves_lam3 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 14, bs := [380622326, 298731965, 212777456] }
  ]
theorem check_lam3 : bernCoverOk poly_lam3 0 1 1 7 leaves_lam3 = true := by decide
theorem pos_lam3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_lam3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam3 hlo huB

def den_lam5 : Int := 12314562
def poly_lam5 : List Int := [22257794, -23474022, -4032315]
def leaves_lam5 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 7, bs := [155804558, 144067547, 131754491] }
  ]
theorem check_lam5 : bernCoverOk poly_lam5 0 1 1 7 leaves_lam5 = true := by decide
theorem pos_lam5 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_lam5 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam5 hlo huB

def den_cf : Int := 5705680837392002376
def poly_cf : List Int := [1669921556223960, 7199103060655292696, 1550702986625696799]
def leaves_cf : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 7, bs := [11689450893567720, 3611240981221214068, 7432321509638245673] }
  ]
theorem check_cf : bernCoverOk poly_cf 0 1 1 7 leaves_cf = true := by decide
theorem pos_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_cf hlo huB

def den_one_minus_cf : Int := 5705680837392002376
def poly_one_minus_cf : List Int := [5704010915835778416, -7199103060655292696, -1550702986625696799]
def leaves_one_minus_cf : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 7, bs := [39928076410850448912, 36328524880522802564, 32507444352105770959] }
  ]
theorem check_one_minus_cf : bernCoverOk poly_one_minus_cf 0 1 1 7 leaves_one_minus_cf = true := by decide
theorem pos_one_minus_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_one_minus_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_one_minus_cf hlo huB

def den_v0 : Int := 11000088
def poly_v0 : List Int := [7020728, -2992671, 315792]
def leaves_v0 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 98, bs := [688031344, 667082647, 646765534] }
  ]
theorem check_v0 : bernCoverOk poly_v0 0 1 1 7 leaves_v0 = true := by decide
theorem pos_v0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_v0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v0 hlo huB

def den_v1 : Int := 132856042
def poly_v1 : List Int := [151670915, -46920368, 1442128]
def leaves_v1 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 49, bs := [7431874835, 7267653547, 7104874387] }
  ]
theorem check_v1 : bernCoverOk poly_v1 0 1 1 7 leaves_v1 = true := by decide
theorem pos_v1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_v1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v1 hlo huB

def den_v2 : Int := 551738
def poly_v2 : List Int := [195052, -1341322, -151283]
def leaves_v2 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 49, bs := [9557548, 4862921, 17011] }
  ]
theorem check_v2 : bernCoverOk poly_v2 0 1 1 7 leaves_v2 = true := by decide
theorem pos_v2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_v2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v2 hlo huB

def den_P_d1 : Int := 295989550
def poly_P_d1 : List Int := [304009912, -60012900, -30342025]
def leaves_P_d1 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 7, bs := [2128069384, 2098062934, 2063721909] }
  ]
theorem check_P_d1 : bernCoverOk poly_P_d1 0 1 1 7 leaves_P_d1 = true := by decide
theorem pos_P_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_P_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d1 hlo huB

def den_P_d2 : Int := 6440209983998444951377001250
def poly_P_d2 : List Int := [16002362559802665075050628750, -14006039777897682381896131760, -8399374026797225669110258968, -1667528712368797326092503375, -168802080570816224051388750]
def leaves_P_d2 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 196, bs := [3136463061721322354709923235000, 3038420783276038578036650312680, 2934778922146223317583970551048, 2825299259944395316591013592479, 2709729798521394067992904884348] }
  ]
theorem check_P_d2 : bernCoverOk poly_P_d2 0 1 1 7 leaves_P_d2 = true := by decide
theorem pos_P_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_P_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d2 hlo huB

def den_P_d3 : Int := 5648363239369844754065834015624847077894009366333220000
def poly_P_d3 : List Int := [359577759215621181448959059112036382460737762335720000, -1922060551091598312326443431294795496003701089482533900, -4894776123160177680360675700555194805517466356930578145, 5537294363058181840807370419584920116627864582368452640, 3696920419252900434588150535660793713678657591900920248, 696022576342100826878584890146685579324716175297616350, 42201824828070687251951429251003777826206333158795900]
def leaves_P_d3 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 36015, bs := [12950192998150596849884260513919990314323470510520955800000, 11302026075589551297064335271584703176500296826289682980750, 9414015122993657037906736919922211493206767290568811832395, 7315230935768969527075704153635336095055178192415776731295, 5038441229740797119670063817962558606371504478479912974058, 2620359220645251821518544688995930975759444294493634497665, 101905122546767816216086749334470007820940936865598986095] }
  ]
theorem check_P_d3 : bernCoverOk poly_P_d3 0 1 1 7 leaves_P_d3 = true := by decide
theorem pos_P_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_P_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d3 hlo huB

def den_S_d1 : Int := 15776018051302882447629602024250000
def poly_S_d1 : List Int := [15788687720509502981868833849153088, -3116756723715523957983962506149600, -21284540087035470439905376143376912, 32058277277434402539868368038830200, 4315423923804615872704873498457175]
def leaves_S_d1 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 1029, bs := [16246559664404278568343030030778527552, 16132018854807733062887119408677529752, 15942982154906563410891539970074712760, 15703493272658845414261192990999199226, 15439445383418571138846424693265164875] }
  ]
theorem check_S_d1 : bernCoverOk poly_S_d1 0 1 1 7 leaves_S_d1 = true := by decide
theorem pos_S_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_S_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d1 hlo huB

def den_S_d2 : Int := 563465060091950879322098375307856012438782464081706357688974573948000000
def poly_S_d2 : List Int := [88272156545040465540890357792744324779734975721104496366652826818304, 298101031732814219182282887204507458678529644915841464345807485467282816, -2519819615033700812101146029207555554607886642558940647962456714639981280, 3332508003765817747511269542575334139937805133298640316461540377207815184, -2511208735733934737185390142844148400294569036084105334408203578614395215, 2543262647004485906506307903615793360392421972377774722858126892838323418, -25033841365603569814712194471787245808997096017421762817410445455705631, -291375416702548413072655383035887801414703247917787831564482825488135350, -33487888446450045111076917107828608059201113682609115155622734551553600]
def leaves_S_d2 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 470596, bs := [41540523781469862921680838815834308264044160634448891572161353689386589184, 2546632543948174153819995081438912737269068031684722637202154557813697733440, 4187426436158319066167616236043799611043586784337279740581025108816495298656, 5045568646504167134778570406423590616016076644357936889462080745939370756840, 5195674236617925877202764603971417823094189044211475276662286238403795273398, 4706598514995250036679239901632257584344946834047829487423692448857538868843, 3642705092055691596008022486112671031496967778817416755094462909614595908271, 2065109546410333094596781704392546041421757148426469600284386162915367766079, 32875156101660478894005337161104813048412497548240369946484106414706447800] }
  ]
theorem check_S_d2 : bernCoverOk poly_S_d2 0 1 1 7 leaves_S_d2 = true := by decide
theorem pos_S_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_S_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d2 hlo huB

def den_S_d3 : Int := 675270517790404413299583919317579906033855249265961102789850992490664183945206725479675617206460052396656891497807884731719685348691200000000
def poly_S_d3 : List Int := [4205895644307219469303620404840518172399912111597813179390802182054981676135390973929728159359563057626017761565187861622798267596800, 82904157404656118171839951105262584527133594145539915558695049184561440287473564278675867606045456726984152399138252157707820877221150720, 88339941768746007844767853669975456269477025319010941756875026857017655176933640044662455611785476374303751241472370951195050589621865740288, -1407178369173709954766520092402142484490017326130274769607523272785038512400429711075536530665905214391394328690177743768815468360573524315136, 6822781631417765643992826193173783136532564245230779415951255293206640300961760625402221873432061782343724426773492838941858471106220873308032, -10948393258418238076839709946324269245019175728392793137042348352044971867143040163222009250875450753481786548679525946174542659881554001427200, 13084522716730117878231796321105131114407230135165196214270242689379676080445116647225955747964073810534969207427382896864629479957926272099056, -11633053264912371272157128410406712034418052160337589629118275522848947285545947749745317760901211465630876808695856309600559044501978140758312, 3592821486608065895936598283494187140340525268131008754847471247828489593435172621235466640712247746070925739695419446683898041195497254522293, -2757932471295950704471295282055315488374136181334932760981279485282255413883849073318823208109364592878172453067922394665311626868014127773718, -2806269271127307647005206999882095924902925298578137806393934923212889096604345044590425805324139639453284139100373522305634654614391668692219, -666011191470702898269184885619624951900715289665715959382270346644056921640224302155699491550092620880960880209015149218322066066139242976750, -49009734860170945165286771078580035939825823855630932763356927402127437434209680092887089822318040318224404526448301680754497991359926280000]
def leaves_S_d3 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 5707152990, bs := [24003689902035924072822370411310573760761493883442673164221623051813613017351308241682060114576126789423869569709868984372259385081897234432000, 5656702616276009790099128450790514907322168969563973914177959366526419396057365735848850763075129346257557429657299740713373943501952292745011200, 167185988679917969810061832777453856060599114721589279456510547630520076887763367427673418070099925215132621436864634162999573229895165925442734080, 378184851052666471540036870981888694717884853348737483062590590009391145837522256690505942862130553511171875720860535107991803023252006291087392256, 564989276300428181158553730075202898185102012955384911250244618015476272719939308354318453456329364690947144808680137160437700606511829519063947008, 682004124773631055891150422808638309951000623557957683235190184223151109046800593302283011139766620379289501941978540768261372475441848094270617280, 707695944440305855623535631340942238631862525073479473674778143154083462673258768624769636379875757733787038977674403095226452220910705708292168120, 641170932945728002454726645339005907569410996933812494303729334992853953809493709354513326181268882084011451999907377732975546567220450931126764330, 499243444325525021073323592834745794725905132419725002570120582164614904428286325085382361991786026740641314322712705368630432470939908389243798682, 313905849485539318717848032382232316763293778486195477797752544354999022431078992648018302107585073059332343017718676107205593994718993406891294109, 130113340229510125440211016220784897193816356891534504707704167808629568803517115592140361373642469726127247276598405911191290177823215209731949835, 3796396010584040542733433556852665317157526404332620688755354311365287644945466050561088845500296268072281262623383513735281754656572769210214375, 7911050271057303676583999627188176930034577403786272981163356590261523402636724633551410238468075946301200139205176126224757737658762701712500] }
  ]
theorem check_S_d3 : bernCoverOk poly_S_d3 0 1 1 7 leaves_S_d3 = true := by decide
theorem pos_S_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_S_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d3 hlo huB

def den_S_d4 : Int := 2138895674057684836448938337552862295572423113894472544970900496716006077208792045119448589713810705982891077345581769485905758206144123401588831827856336295990537113600000000
def poly_S_d4 : List Int := [832702926235219729311206718405429715321247366531138679484467141767347951268774981037613287129783595182746568280367064232511319120536332571524924072192308697497600, 31307832332022085341556851057706826515240605128983485876337598847989452384724340852750582472104430262116809101749227535971092888991534081701397746414871635072906035200, 64584127793849099955626952629670507672225298938668218749740943774445491628995245492244051283066281997744162631340223668006124689438799460791066282742763159991981224345600, 26101174240411412094072477674135072862589303360218208054634967116026727659081258884239261655497495612508052713724338296225015502588302817196944777683966274877821021648408576, -643238879522193778538368122165463486959097698779755526541593065246845600256653999793815271866817337584362809702306005925391722211826950532282175865011069676454448833582429440, 5696187530337526544983046645082338513336535681068043168055419839422679334823476171525945029123188775331191467807084923861800824085759637089148116163169299679097907184081138048, -22430889433544635546072307759110040543246060251636478358584663944067990232548313325864246167330038808401207034093356393766955985608955762180430550185552679289443651838643365472, 40245913733555571178489300884126256674922914010815787783383766248488631370888602990702051527251089844210807509806258199949546349553155031825788434967706506016843001115748776480, -45262457162517314513213350330796138064597583578476894228290712968311019027715596271365058773757069960025427064293795574125030682469667505418048952360132192657927687313995066427, 53000158103317771352656053160381398334559117598777127400607616186718411165309730489910407331601440802820441950672537728174981304252355377151302883653823403082387885766021376594, -30130165398157204933736302799689107576573365028303265130561713081772448027663887449933027776916458252356592957050835372061552143622595338152898635744478117022033695250702265766, 7260322900122300687252676518752225873503972570826566369461362546307619540929052602479878806482716222838003040013532410251937039861747699560512980081725497359382529121694125860, -11012896652272066518384596403377405963905802222615082787840017559186421104302620917211452438960934400529102595156543613159222063653504915548520390006650824378669155136809222939, -11820504400886418546010998657399556090432679803278240824198749002365897174605734299357933817771566793654010590336257865999131214031869196513026434986720116111350649892538257326, -4390563958439656549572163299148537701812590748094089162082985494611242056581586122634012945262164425267222204459774882370913937903042711645342233286106089883998812984760101968, -656496543841571594185863390931585806119675893195037487451990861799485465959812105263410199685658306059265512273341060710829954640152327484539713295445636586096573128621018400, -32961511702961073070738594385359842380265732578482687704820325443104606169054062766736935853594334891261765883872861334389959739137512999479646250631581643337069117192166400]
def leaves_S_d4 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 101792780729640, bs := [84763146383191313255700940315794727834496099993878491266032903278199066506080891678014918226163051773421683609857588968752918301356107266568200558084821396970855865370148864000, 28539328429364065161924591528025250993095768095901402846218274332497925784057368633279090777652211280731235787603298006284412955396247769453312252932305078284145389940200644608000, 1175054771116142522086308013191605655673311322959250186009696719024554687700343887262308965876335631446902321974978934906460835966742985584454558797865282049048574786343515034828800, 17271946304869394288632854030576963778559389900588062449187961846637927083620629885521283057523872611348028021493759107289050437660280191755717225611865117229872656680878217122244608, 47167599777844293072798437409810372861546564978459947741053081395252318383480352500647687344897739134788235036255979494512556309897099165658540020219587819516631277446563640954634752, 82624677138035092276956589978020128848610285074948227563597294263765756683726320289597994412662349265704820566290967412310418352850216267036051711933074184830686190592170815016590400, 113794776449774376563208348491025162285287083472749996693734094398454869058022229246978677017438939389241329033200003417242448647698225673870404785096188636510852455797851503998843040, 132704383436319184439955707660593148027904631986855980379751604566130125120925262220697259492852462809988696059352067936303070943387579578470546204679868611415795918793416135800648880, 135124851432231229282983537276016802601380555516822376292842595058125322704074511838262134448244084407631080486628163550880019588900894501500493462211154975312794035497820920189569484, 121148733072893254017406954297825070841317726523865730171646121490537237035987892054148584600316888467944872240039615771298516283749921664215272369142181517820845333580241072025390093, 94754704169557226994273515270609793341523725458067010865107333689588495157620834346774940219728093101886896723830723352204625874224183247285346345735746310413279469357448784548897720, 62612297727441029193153578741555484914795079310848020765024451837122842447466460364153210959703659857333734010509486291934873147824128805510727441968997786731110207486888395306325135, 32354474739225629540141337665873673918185769749598465061102193068892118850566759404784431333910094614485672669973254560222037086328471368838702668631306200301922205372916246173254522, 10529443394038719053639707230463230988413531194048806668064551981291896222345600069743300678542365193992299276903095355271505969972028152788827899327141655474755423753124173520411374, 431724894128938617195513697972548097872828555535486789709644113825469495951709337867503505042046871933071031693507392584324340100327779643129451475224751617088257854277607024820184, 4629039560046577548367333211563218997803034083108111983234467428136050906733667845727861195709818671564774262471630281714971976998139986073213436435228270777113429006538811081000, 4882189717684250420814786778723590232289565010976544054561061563692019924605428521458881948844939124550717406944704386453825267059840687391911421586788663213372230561656300000] }
  ]
theorem check_S_d4 : bernCoverOk poly_S_d4 0 1 1 7 leaves_S_d4 = true := by decide
theorem pos_S_d4 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_S_d4 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d4 hlo huB

def den_branch1_margin : Int := 832980833122854636
def poly_branch1_margin : List Int := [1888174728461402788, -5091696723031263855, 2330269980269597068, -5091696723031263855, -390885581314660356]
def leaves_branch1_margin : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 28812, bs := [54402090276429937127856, 49162734348430766621061, 44151744878498016626930, 39262196235448030604508, 34382472161121376088568] }
  ]
theorem check_branch1_margin : bernCoverOk poly_branch1_margin 0 1 1 7 leaves_branch1_margin = true := by decide
theorem pos_branch1_margin {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_branch1_margin u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_branch1_margin hlo huB

def den_gd_a0 : Int := 5
def poly_gd_a0 : List Int := [40, 0, 0, -72, 40]
def leaves_gd_a0 : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 2401, bs := [96040, 96040, 96040, 95914, 95576] }
  ]
theorem check_gd_a0 : bernCoverOk poly_gd_a0 0 1 1 7 leaves_gd_a0 = true := by decide
theorem pos_gd_a0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_gd_a0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_a0 hlo huB

def den_gd_u_vanishing_ord2 : Int := 125
def poly_gd_u_vanishing_ord2 : List Int := [0, 0, 190, 0, -810, 1458, -810]
theorem check_reg1_gd_u_vanishing_ord2 : regime1Ord2Ok poly_gd_u_vanishing_ord2 1 7 = true := by decide
theorem pos_gd_u_vanishing_ord2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 < u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_gd_u_vanishing_ord2 u :=
  regime1Ord2_sound check_reg1_gd_u_vanishing_ord2 hu0 huB

def den_gd_v : Int := 52061302070178414750
def poly_gd_v : List Int := [27776632776961689500, 113220659431661190525, -1719019083094255694580, 2659069020947293118025, -286536125212287172320, -552460493979593743581, -928206379746142768580, 636462090378907981875, 48860697664332544500]
def leaves_gd_v : List BernLeaf := [
    { A := 0, B := 1, L := 7, S := 46118408, bs := [1281014083274092196730316000, 1374256164804420748558846075, 1409715138875618989469764030, 1393775430206981370239447890, 1332742838005044090044191072, 1232817465399380096366766916, 1100053653989077638904233096, 940311378734535029832849036, 759203949314785577446335456] }
  ]
theorem check_gd_v : bernCoverOk poly_gd_v 0 1 1 7 leaves_gd_v = true := by decide
theorem pos_gd_v {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_gd_v u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_v hlo huB

def c1Den : Int := 832980833122854636
def c1Poly : List Int := [3554136394707112060, -5091696723031263855, -390885581314660356]

private def pS_scaled : List Int := [0, 1]  -- s * 1
private def pS2_scaled : List Int := ipolyMul pS_scaled pS_scaled  -- s^2 * 1
private def p1pS2_scaled : List Int := ipolyAdd [1] pS2_scaled  -- (1 + s^2) * 1
private def p1mS2_scaled : List Int := ipolySub [1] pS2_scaled  -- (1 - s^2) * 1
private def p2pS2_scaled : List Int := ipolyAdd [2] pS2_scaled  -- (2 + s^2) * 1

theorem alg_id_c1_sum :
    ipolyEq (ipolyScale 2 c1Poly)
      (ipolyAdd (ipolyAdd (ipolyScale 302899697938 poly_v0)
        (ipolyScale 25079200632 poly_v1))
        (ipolyScale 6038959311288 poly_v2)) = true := by decide

theorem alg_id_f_balance :
    ipolyEq (ipolyScale 1 poly_lam2)
      (ipolyAdd (ipolyAdd (ipolyAdd (ipolySub [1449739326930421707710712] (ipolyScale 392377024367860792 poly_lam0))
        (ipolyScale 16468371439709217 poly_lam1))
        (ipolyScale 30188787499428584 poly_lam3))
        (ipolyScale 235451220584284152 poly_lam5)) = true ∧
    ipolyEq (ipolyScale 254087 poly_cf)
      (ipolySub (ipolySub (ipolyScale 392377024367860792 poly_lam0)
        (ipolyScale 16468371439709217 poly_lam1))
        (ipolyScale 117725610292142076 poly_lam5)) = true ∧
    ipolyEq (ipolyAdd (ipolyScale 254087 poly_cf)
      (ipolyScale 254087 poly_one_minus_cf)) [1449739326930421707710712] = true := by decide

theorem alg_id_branch1 :
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul p1pS2_scaled c1Poly) (ipolyScale 832980833122854636 p2pS2_scaled)))
      (ipolyScale 1 poly_branch1_margin) = true := by decide

def sosScale : Int := 104122604140356829500
def a0Scaled : List Int := ipolyScale 20824520828071365900 poly_gd_a0
def uScaled : List Int := ipolyScale 832980833122854636 poly_gd_u_vanishing_ord2
def vScaled : List Int := ipolyScale 2 poly_gd_v

theorem alg_id_sos_t2 :
    ipolyEq
      (ipolyScale (8 * sosScale * pivotDen) (ipolyPow p1mS2_scaled 2))
      (ipolySub (ipolyScale pivotDen a0Scaled)
        (ipolyScale (16 * sosScale) (ipolyMul pS2_scaled pivotPoly))) = true := by decide

theorem alg_id_sos_t1 :
    ipolyEq
      (ipolyScale (pivotDen * pivotDen)
        (ipolySub (ipolyScale (-8 * sosScale) (ipolyPow p1mS2_scaled 2))
          (ipolyScale 250 (ipolyMul (ipolyPow p1mS2_scaled 3) c1Poly))))
      (ipolyAdd
        (ipolySub (ipolyScale (8 * sosScale) (ipolyMul pS2_scaled (ipolyPow pivotPoly 2)))
          (ipolyScale (2 * pivotDen) (ipolyMul a0Scaled pivotPoly)))
        (ipolyScale (pivotDen * pivotDen) (ipolySub uScaled vScaled))) = true := by decide

theorem alg_id_sos_t0 :
    ipolyEq
      (ipolyScale (250 * pivotDen * pivotDen) (ipolyMul (ipolyPow p1mS2_scaled 3) c1Poly))
      (ipolyAdd (ipolyMul a0Scaled (ipolyPow pivotPoly 2))
        (ipolyScale (pivotDen * pivotDen) vScaled)) = true := by decide

def PScale : Int := 37091688056409881948606842733759700
def P0S : List Int := ipolyScale 125314181045952068066615334 P0Poly
def P1S : List Int := ipolyScale 1672855803659679400370358684 P1Poly
def P2S : List Int := ipolyScale 165574750613142769063271865 P2Poly
def P3S : List Int := ipolyScale 115998208099733009385650700 P3Poly
def P4S : List Int := ipolyScale 17283556744898056328414031025 P4Poly
def P5S : List Int := ipolyScale 2790059989683482283858183450 P5Poly
theorem alg_id_P_minors :
    ipolyEq (ipolyScale 1 P0S) (ipolyScale 125314181045952068066615334 poly_P_d1) = true ∧
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul P0S P3S) (ipolyMul P1S P1S)))
      (ipolyScale 213625538032511407626478984090973182560072 poly_P_d2) = true ∧
    ipolyEq (ipolyScale 1
      (ipolyAdd (ipolySub
        (ipolyMul P0S (ipolySub (ipolyMul P3S P5S) (ipolyMul P4S P4S)))
        (ipolyMul P1S (ipolySub (ipolyMul P1S P5S) (ipolyMul P4S P2S))))
        (ipolyMul P2S (ipolySub (ipolyMul P1S P4S) (ipolyMul P3S P2S)))))
      (ipolyScale 9034563571699030927591904823044491740062719189650 poly_P_d3) = true := by decide

def c1Eval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K c1Poly u / ofInt K c1Den

def alphaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K alphaPoly u / ofInt K alphaDen

def betaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K betaPoly u / ofInt K betaDen

theorem patch_beats_gd {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hsB : s ≤ ofInt K 1 / ofInt K 7) :
    0 < evalIPoly K poly_P_d1 s ∧ 0 < evalIPoly K poly_P_d2 s ∧ 0 < evalIPoly K poly_P_d3 s ∧
    0 < evalIPoly K poly_S_d1 s ∧ 0 < evalIPoly K poly_S_d2 s ∧
    0 < evalIPoly K poly_S_d3 s ∧ 0 < evalIPoly K poly_S_d4 s ∧
    (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1Eval s) := by
  have hu0 : 0 ≤ s := le_of_lt hs0
  have hP1 := pos_P_d1 hu0 hsB; have hP2 := pos_P_d2 hu0 hsB; have hP3 := pos_P_d3 hu0 hsB
  have hS1 := pos_S_d1 hu0 hsB; have hS2 := pos_S_d2 hu0 hsB
  have hS3 := pos_S_d3 hu0 hsB; have hS4 := pos_S_d4 hu0 hsB
  have hb1p := pos_branch1_margin hu0 hsB
  have ha0p := pos_gd_a0 hu0 hsB
  have hup := pos_gd_u_vanishing_ord2 hs0 hsB
  have hvp := pos_gd_v hu0 hsB
  refine ⟨hP1, hP2, hP3, hS1, hS2, hS3, hS4, ?_⟩
  have hs1 : s < 1 := by
    have hB1 : ofInt K 1 / ofInt K 7 < 1 := by
      have h1 : (1 : K) = ofInt K 1 / ofInt K 1 := by
        have hne := ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))
        apply mul_right_cancel hne; rw [div_mul_cancel _ hne, ofInt_one, OrderedField.one_mul]
      rw [h1, div_lt_div_iff (ofInt_pos (by decide)) (ofInt_pos (by decide))]
      rw [← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
    exact lt_of_le_of_lt hsB hB1
  have hs2_ev : evalIPoly K pS2_scaled s = s * s := by
    simp only [pS2_scaled, pS_scaled, evalIPoly_mul, evalIPoly, mul_zero, add_zero, ofInt_zero, ofInt_one, OrderedField.zero_add, mul_one]
  have h1ps2_ev : evalIPoly K p1pS2_scaled s = 1 + s * s := by
    simp only [p1pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero, ofInt_one]
  have h1ms2_ev : evalIPoly K p1mS2_scaled s = 1 - s * s := by
    simp only [p1mS2_scaled, evalIPoly_sub, hs2_ev, evalIPoly, mul_zero, add_zero, ofInt_one]
  have h2ps2_ev : evalIPoly K p2pS2_scaled s = twoK K + s * s := by
    simp only [p2pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero]
    have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK; rw [h2]
  have hb1 : twoK K - (-(s * s)) < (1 - (-(s * s))) * c1Eval s := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_branch1 s
    simp only [evalIPoly_scale, evalIPoly_sub, evalIPoly_mul, h1ps2_ev, h2ps2_ev] at hid
    have hpos : 0 < ofInt K 1 * evalIPoly K poly_branch1_margin s :=
      OrderedField.mul_pos (ofInt_pos (by decide)) hb1p
    rw [← hid] at hpos
    have hsub := pos_of_mul_pos_left (ofInt_pos (K := K) (by decide : (0 : Int) < 1)) hpos
    have hlt := sub_pos.mp hsub
    have hc1d : (0 : K) < ofInt K c1Den := ofInt_pos (by decide)
    have hrew1 : twoK K - (-(s * s)) = twoK K + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    have hrew2 : 1 - (-(s * s)) = 1 + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    rw [hrew1, hrew2]; unfold c1Eval
    have hm : (twoK K + s * s) * ofInt K c1Den < ((1 + s * s) * (evalIPoly K c1Poly s / ofInt K c1Den)) * ofInt K c1Den := by
      rw [OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hc1d), OrderedField.mul_comm (twoK K + s * s)]; exact hlt
    have hsd := sub_pos.mpr hm
    rw [← right_distrib_sub] at hsd
    exact sub_pos.mp (pos_of_mul_pos_left hc1d (by rw [OrderedField.mul_comm]; exact hsd))
  let t0 := evalIPoly K pivotPoly s / ofInt K pivotDen
  let a0 := evalIPoly K a0Scaled s / ofInt K sosScale
  let u := evalIPoly K uScaled s / ofInt K sosScale
  let v := evalIPoly K vScaled s / ofInt K sosScale
  have hSpos : (0 : K) < ofInt K sosScale := ofInt_pos (by decide)
  have ha0_pos : 0 < a0 := div_pos (by unfold a0Scaled; rw [evalIPoly_scale]; exact OrderedField.mul_pos (ofInt_pos (by decide)) ha0p) hSpos
  have hu_pos : 0 < u := div_pos (by unfold uScaled; rw [evalIPoly_scale]; exact OrderedField.mul_pos (ofInt_pos (by decide)) hup) hSpos
  have hv_pos : 0 < v := div_pos (by unfold vScaled; rw [evalIPoly_scale]; exact OrderedField.mul_pos (ofInt_pos (by decide)) hvp) hSpos
  refine gd_all_h_dom_t (t0 := t0) hs0 hs1 hb1 ha0_pos hu_pos hv_pos ?_
  intro t
  have hpivd : (0 : K) < ofInt K pivotDen := ofInt_pos (by decide)
  have hfac_ne : ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen) ≠ 0 :=
    mul_ne_zero (ne_of_gt hSpos) (mul_ne_zero (ne_of_gt hpivd) (ne_of_gt hpivd))
  have hid2 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_sos_t2 s
  have hid1 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_sos_t1 s
  have hid0 := evalIPoly_eq_of_ipolyEq (K := K) alg_id_sos_t0 s
  have hc2 : ofNat K 8 * ((1 - s * s) * (1 - s * s)) = a0 - twoK K * (ofNat K 8 * (s * s)) * t0 := by
    apply mul_right_cancel (mul_ne_zero (ne_of_gt hSpos) (ne_of_gt hpivd))
    simp only [evalIPoly_scale, evalIPoly_mul, evalIPoly_pow, evalIPoly_sub, h1ms2_ev, hs2_ev, kpow, mul_one] at hid2
    have h8 : ofInt K 8 = ofNat K 8 := rfl
    have h16 : ofInt K 16 = twoK K * ofNat K 8 := by rw [← ofNat_two_eq_twoK, ← ofNat_mul]; rfl
    dsimp only [a0, t0]; conv => rhs; rw [right_distrib_sub]
    have ha : (evalIPoly K a0Scaled s / ofInt K sosScale) * (ofInt K sosScale * ofInt K pivotDen) =
        ofInt K pivotDen * evalIPoly K a0Scaled s := by
      rw [← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSpos), OrderedField.mul_comm]
    have hb : (twoK K * (ofNat K 8 * (s * s)) * (evalIPoly K pivotPoly s / ofInt K pivotDen)) * (ofInt K sosScale * ofInt K pivotDen) =
        ofInt K (16 * sosScale) * ((s * s) * evalIPoly K pivotPoly s) := by
      rw [ofInt_mul, h16]
      have hr : (twoK K * (ofNat K 8 * (s * s)) * (evalIPoly K pivotPoly s / ofInt K pivotDen)) * (ofInt K sosScale * ofInt K pivotDen) =
          twoK K * ofNat K 8 * ofInt K sosScale * ((s * s) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * ofInt K pivotDen)) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hpivd)]
    have hl : (ofNat K 8 * ((1 - s * s) * (1 - s * s))) * (ofInt K sosScale * ofInt K pivotDen) =
        ofInt K (8 * sosScale * pivotDen) * ((1 - s * s) * (1 - s * s)) := by
      rw [ofInt_mul, ofInt_mul, h8]; ac_rfl
    rw [ha, hb, hl]; exact hid2
  have hc1 : -(ofNat K 8 * ((1 - s * s) * (1 - s * s))) -
      twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s =
      ofNat K 8 * (s * s) * (t0 * t0) - twoK K * a0 * t0 + (u - v) := by
    apply mul_right_cancel hfac_ne
    simp only [evalIPoly_scale, evalIPoly_mul, evalIPoly_pow, evalIPoly_sub, evalIPoly_add, h1ms2_ev, hs2_ev, kpow, mul_one] at hid1
    have h8 : ofInt K 8 = ofNat K 8 := rfl
    have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK
    have hc1d : (0 : K) < ofInt K c1Den := ofInt_pos (by decide)
    have hLscale : ofInt K sosScale = ofInt K 125 * ofInt K c1Den := by rw [← ofInt_mul]; rfl
    dsimp only [c1Eval, a0, t0, u, v]
    conv => lhs; rw [right_distrib_sub]
    conv => rhs; rw [right_distrib, right_distrib_sub]
    have hL1 : (-(ofNat K 8 * ((1 - s * s) * (1 - s * s)))) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        ofInt K (pivotDen * pivotDen) * (ofInt K (-8 * sosScale) * ((1 - s * s) * (1 - s * s))) := by
      have hm8 : ofInt K (-8 * sosScale) = -(ofNat K 8 * ofInt K sosScale) := by rw [ofInt_mul, ofInt_neg, neg_mul]; rfl
      rw [ofInt_mul, hm8, neg_mul, neg_mul, mul_neg]; ac_rfl
    have hL2 : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (evalIPoly K c1Poly s / ofInt K c1Den)) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        ofInt K (pivotDen * pivotDen) * (ofInt K 250 * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * evalIPoly K c1Poly s)) := by
      have h2k : ofInt K 250 = twoK K * ofInt K 125 := by rw [← h2, ← ofInt_mul]; rfl
      rw [ofInt_mul, hLscale, h2k]
      have hr : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (evalIPoly K c1Poly s / ofInt K c1Den)) * (ofInt K 125 * ofInt K c1Den * (ofInt K pivotDen * ofInt K pivotDen)) =
          (ofInt K pivotDen * ofInt K pivotDen) * (twoK K * ofInt K 125 * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * ((evalIPoly K c1Poly s / ofInt K c1Den) * ofInt K c1Den))) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hc1d)]
    have hR1 : (ofNat K 8 * (s * s) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * (evalIPoly K pivotPoly s / ofInt K pivotDen))) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        ofInt K (8 * sosScale) * ((s * s) * (evalIPoly K pivotPoly s * evalIPoly K pivotPoly s)) := by
      rw [ofInt_mul, h8]
      have hr : (ofNat K 8 * (s * s) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * (evalIPoly K pivotPoly s / ofInt K pivotDen))) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
          ofNat K 8 * ofInt K sosScale * ((s * s) * (((evalIPoly K pivotPoly s / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hpivd)]
    have hR2 : (twoK K * (evalIPoly K a0Scaled s / ofInt K sosScale) * (evalIPoly K pivotPoly s / ofInt K pivotDen)) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        ofInt K (2 * pivotDen) * (evalIPoly K a0Scaled s * evalIPoly K pivotPoly s) := by
      rw [ofInt_mul, h2]
      have hr : (twoK K * (evalIPoly K a0Scaled s / ofInt K sosScale) * (evalIPoly K pivotPoly s / ofInt K pivotDen)) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
          twoK K * ofInt K pivotDen * (((evalIPoly K a0Scaled s / ofInt K sosScale) * ofInt K sosScale) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * ofInt K pivotDen)) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hSpos), div_mul_cancel _ (ne_of_gt hpivd)]
    have hR3 : (evalIPoly K uScaled s / ofInt K sosScale - evalIPoly K vScaled s / ofInt K sosScale) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        ofInt K (pivotDen * pivotDen) * (evalIPoly K uScaled s - evalIPoly K vScaled s) := by
      rw [ofInt_mul, right_distrib_sub]
      have ha : (evalIPoly K uScaled s / ofInt K sosScale) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) = (ofInt K pivotDen * ofInt K pivotDen) * evalIPoly K uScaled s := by
        rw [← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSpos), OrderedField.mul_comm]
      have hb : (evalIPoly K vScaled s / ofInt K sosScale) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) = (ofInt K pivotDen * ofInt K pivotDen) * evalIPoly K vScaled s := by
        rw [← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSpos), OrderedField.mul_comm]
      rw [ha, hb, ← left_distrib_sub]
    rw [hL1, hL2, hR1, hR2, hR3, ← left_distrib_sub]; exact hid1
  have hc0 : twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s = a0 * (t0 * t0) + v := by
    apply mul_right_cancel hfac_ne
    simp only [evalIPoly_scale, evalIPoly_mul, evalIPoly_pow, evalIPoly_add, h1ms2_ev, kpow, mul_one] at hid0
    have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK
    have hc1d : (0 : K) < ofInt K c1Den := ofInt_pos (by decide)
    have hLscale : ofInt K sosScale = ofInt K 125 * ofInt K c1Den := by rw [← ofInt_mul]; rfl
    dsimp only [c1Eval, a0, t0, v]; conv => rhs; rw [right_distrib]
    have hL : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (evalIPoly K c1Poly s / ofInt K c1Den)) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        ofInt K (250 * pivotDen * pivotDen) * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * evalIPoly K c1Poly s) := by
      have h2k : ofInt K 250 = twoK K * ofInt K 125 := by rw [← h2, ← ofInt_mul]; rfl
      rw [ofInt_mul, ofInt_mul, hLscale, h2k]
      have hr : (twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * (evalIPoly K c1Poly s / ofInt K c1Den)) * (ofInt K 125 * ofInt K c1Den * (ofInt K pivotDen * ofInt K pivotDen)) =
          twoK K * ofInt K 125 * ofInt K pivotDen * ofInt K pivotDen * (((1 - s * s) * ((1 - s * s) * (1 - s * s))) * ((evalIPoly K c1Poly s / ofInt K c1Den) * ofInt K c1Den)) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hc1d)]
    have hR1 : ((evalIPoly K a0Scaled s / ofInt K sosScale) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * (evalIPoly K pivotPoly s / ofInt K pivotDen))) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        evalIPoly K a0Scaled s * (evalIPoly K pivotPoly s * evalIPoly K pivotPoly s) := by
      have hr : ((evalIPoly K a0Scaled s / ofInt K sosScale) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * (evalIPoly K pivotPoly s / ofInt K pivotDen))) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
          ((evalIPoly K a0Scaled s / ofInt K sosScale) * ofInt K sosScale) * (((evalIPoly K pivotPoly s / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly s / ofInt K pivotDen) * ofInt K pivotDen)) := by ac_rfl
      rw [hr, div_mul_cancel _ (ne_of_gt hSpos), div_mul_cancel _ (ne_of_gt hpivd)]
    have hR2 : (evalIPoly K vScaled s / ofInt K sosScale) * (ofInt K sosScale * (ofInt K pivotDen * ofInt K pivotDen)) =
        ofInt K (pivotDen * pivotDen) * evalIPoly K vScaled s := by
      rw [ofInt_mul, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hSpos), OrderedField.mul_comm]
    rw [hL, hR1, hR2]; exact hid0
  have hsq : (t - t0) * (t - t0) = t * t - twoK K * t * t0 + t0 * t0 := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_neg, neg_mul]
    rw [neg_add, neg_neg]
    have h2 : twoK K * t * t0 = t * t0 + t * t0 := by unfold twoK; rw [right_distrib, OrderedField.one_mul, right_distrib]
    have hcm : t0 * t = t * t0 := OrderedField.mul_comm _ _
    rw [h2, hcm, neg_add]; ac_rfl
  have hL_poly :
      ofNat K 8 * (s * s) * (t * (t * t)) + ofNat K 8 * ((1 - s * s) * (1 - s * s)) * (t * t) -
        ofNat K 8 * ((1 - s * s) * (1 - s * s)) * t + twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s * (1 - t) =
      ofNat K 8 * (s * s) * (t * (t * t)) + (ofNat K 8 * ((1 - s * s) * (1 - s * s))) * (t * t) +
        (-(ofNat K 8 * ((1 - s * s) * (1 - s * s))) - twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s) * t +
        twoK K * ((1 - s * s) * ((1 - s * s) * (1 - s * s))) * c1Eval s := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_one, mul_neg, neg_mul, neg_add]; ac_rfl
  have hR_poly :
      (ofNat K 8 * (s * s) * t + a0) * ((t - t0) * (t - t0)) + u * t + v * (1 - t) =
      ofNat K 8 * (s * s) * (t * (t * t)) + (a0 - twoK K * (ofNat K 8 * (s * s)) * t0) * (t * t) +
        (ofNat K 8 * (s * s) * (t0 * t0) - twoK K * a0 * t0 + (u - v)) * t + (a0 * (t0 * t0) + v) := by
    rw [hsq]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_one, mul_neg, neg_mul, neg_add]
    have m1 : ofNat K 8 * (s * s) * t * (t * t) = ofNat K 8 * (s * s) * (t * (t * t)) := by ac_rfl
    have m2 : ofNat K 8 * (s * s) * t * (twoK K * t * t0) = twoK K * (ofNat K 8 * (s * s)) * t0 * (t * t) := by ac_rfl
    have m3 : ofNat K 8 * (s * s) * t * (t0 * t0) = ofNat K 8 * (s * s) * (t0 * t0) * t := by ac_rfl
    have m4 : a0 * (twoK K * t * t0) = twoK K * a0 * t0 * t := by ac_rfl
    rw [m1, m2, m3, m4]; ac_rfl
  rw [hL_poly, hR_poly, hc1, hc2, hc0]

def patchData : HB1PatchData := {
  sLoNum := sLoNum, sLoDen := sLoDen,
  alphaDen := alphaDen, alphaPoly := alphaPoly, betaDen := betaDen, betaPoly := betaPoly,
  P0Den := P0Den, P0Poly := P0Poly, P1Den := P1Den, P1Poly := P1Poly,
  P2Den := P2Den, P2Poly := P2Poly, P3Den := P3Den, P3Poly := P3Poly,
  P4Den := P4Den, P4Poly := P4Poly, P5Den := P5Den, P5Poly := P5Poly,
  den_lam0 := den_lam0, poly_lam0 := poly_lam0, den_lam1 := den_lam1, poly_lam1 := poly_lam1,
  den_lam2 := den_lam2, poly_lam2 := poly_lam2, den_lam3 := den_lam3, poly_lam3 := poly_lam3,
  den_lam5 := den_lam5, poly_lam5 := poly_lam5,
  den_v0 := den_v0, poly_v0 := poly_v0, den_v1 := den_v1, poly_v1 := poly_v1, den_v2 := den_v2, poly_v2 := poly_v2,
  den_cf := den_cf, poly_cf := poly_cf, den_one_minus_cf := den_one_minus_cf, poly_one_minus_cf := poly_one_minus_cf,
  c1Den := c1Den, c1Poly := c1Poly,
  den_P_d1 := den_P_d1, poly_P_d1 := poly_P_d1, den_P_d2 := den_P_d2, poly_P_d2 := poly_P_d2, den_P_d3 := den_P_d3, poly_P_d3 := poly_P_d3,
  den_S_d1 := den_S_d1, poly_S_d1 := poly_S_d1, den_S_d2 := den_S_d2, poly_S_d2 := poly_S_d2,
  den_S_d3 := den_S_d3, poly_S_d3 := poly_S_d3, den_S_d4 := den_S_d4, poly_S_d4 := poly_S_d4,
  L_P := 37091688056409881948606842733759700,
  L_plv := 118156290945898860483519560764127855159679803571745460211186600,
  L_fb := 1449739326930421707710712,
  L_c1 := 1665961666245709272
}

theorem check_reconstruct : hb1PatchReconstructOk patchData = true := by decide

theorem patch_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {s : K} (hs0 : 0 < s) (hsHi : s ≤ ofInt K 1 / ofInt K 7)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1))
    (hhb : ∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
      InnerSpace.smul (-(alphaEval s)) (g (x (k + 1))) + InnerSpace.smul (betaEval s) (x (k + 1) - x k))
    (hgmin : ∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) :
    (1 + c1Eval s * ofNat K M) * gmin ≤
      twoK K * hb1ContPot
        (evalIPoly K poly_cf s / ofInt K den_cf)
        (evalIPoly K P0Poly s / ofInt K P0Den) (evalIPoly K P1Poly s / ofInt K P1Den)
        (evalIPoly K P2Poly s / ofInt K P2Den) (evalIPoly K P3Poly s / ofInt K P3Den)
        (evalIPoly K P4Poly s / ofInt K P4Den) (evalIPoly K P5Poly s / ofInt K P5Den)
        f g x f_star 0 := by
  have hs_eq : s = ofInt K patchData.sLoNum / ofInt K patchData.sLoDen + s := by
    change s = ofInt K 0 / ofInt K 1 + s
    rw [zero_div_one_eq_zero, OrderedField.zero_add]
  have hu0 : 0 ≤ s := le_of_lt hs0
  exact hb1Patch_trajectory_with_lb patchData check_reconstruct hs0 hs_eq
    (pos_lam0 hu0 hsHi) (pos_lam1 hu0 hsHi) (pos_lam2 hu0 hsHi) (pos_lam3 hu0 hsHi) (pos_lam5 hu0 hsHi)
    (pos_cf hu0 hsHi) (pos_one_minus_cf hu0 hsHi)
    (pos_v0 hu0 hsHi) (pos_v1 hu0 hsHi) (pos_v2 hu0 hsHi)
    (pos_P_d1 hu0 hsHi) (pos_P_d2 hu0 hsHi) (pos_P_d3 hu0 hsHi)
    (pos_S_d1 hu0 hsHi) (pos_S_d2 hu0 hsHi) (pos_S_d3 hu0 hsHi) (pos_S_d4 hu0 hsHi)
    M hlb hinterp hhb hgmin

end Patch0

namespace Patch1

def sLoNum : Int := 1
def sLoDen : Int := 7
def sHiNum : Int := 1
def sHiDen : Int := 3
def uBNum : Int := 4
def uBDen : Int := 21
def alphaDen : Int := 28855
def alphaPoly : List Int := [51143, -42485]
def betaDen : Int := 177995
def betaPoly : List Int := [27158, -54805]
def pivotDen : Int := 302261772188740
def pivotPoly : List Int := [534816462469380, -431304298007779, 253222618372880, 307703287948420]
def P0Den : Int := 440639487
def P0Poly : List Int := [244520343, -396634212, 665434064]
def P1Den : Int := 17189808
def P1Poly : List Int := [8706045, 4961436, -2729828]
def P2Den : Int := 11594992
def P2Poly : List Int := [3092994, 6288413, -39030860]
def P3Den : Int := 3091400
def P3Poly : List Int := [3978312, -2327975, -2103300]
def P4Den : Int := 44791084
def P4Poly : List Int := [46977631, -142735034, 19029738]
def P5Den : Int := 83146030
def P5Poly : List Int := [76074960, -187614790, 179101043]

def den_lam0 : Int := 207404505
def poly_lam0 : List Int := [173927340, -359772259, 336465360]
def leaves_lam0 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 24, bs := [260891010, 209494973, 176409976] }
  ]
theorem check_lam0 : bernCoverOk poly_lam0 0 1 4 21 leaves_lam0 = true := by decide
theorem pos_lam0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_lam0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam0 hlo huB

def den_lam1 : Int := 128093602
def poly_lam1 : List Int := [16366588, -92885234, 36901137]
def leaves_lam1 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 84, bs := [85924587, 39481970, 68141] }
  ]
theorem check_lam1 : bernCoverOk poly_lam1 0 1 4 21 leaves_lam1 = true := by decide
theorem pos_lam1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_lam1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam1 hlo huB

def den_lam2 : Int := 260548729809316036438637417130
def poly_lam2 : List Int := [547666807420301938575614511031, -1535728637350319938475272779456, 1311488372397388214958424591095]
def leaves_lam2 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 16, bs := [547666807420301938575614511031, 401406937196461944435112341559, 302729411549397939952965712807] }
  ]
theorem check_lam2 : bernCoverOk poly_lam2 0 1 4 21 leaves_lam2 = true := by decide
theorem pos_lam2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_lam2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam2 hlo huB

def den_lam3 : Int := 6997590
def poly_lam3 : List Int := [2738563, -3491640, 1540350]
def leaves_lam3 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 112, bs := [19169941, 16842181, 14905621] }
  ]
theorem check_lam3 : bernCoverOk poly_lam3 0 1 4 21 leaves_lam3 = true := by decide
theorem pos_lam3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_lam3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam3 hlo huB

def den_lam5 : Int := 882948541
def poly_lam5 : List Int := [627527423, -2827526275, 2714017760]
def leaves_lam5 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 7056, bs := [276739593543, 157983489993, 82651670603] }
  ]
theorem check_lam5 : bernCoverOk poly_lam5 0 1 4 21 leaves_lam5 = true := by decide
theorem pos_lam5 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_lam5 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam5 hlo huB

def den_cf : Int := 3351065964544713719934630
def poly_cf : List Int := [339948269383851647730, 7348429364365370947391726, -5829598128074800464980595]
def leaves_cf : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 24, bs := [509922404075777471595, 1050285545884843055670413, 1782804128381947723530151] }
  ]
theorem check_cf : bernCoverOk poly_cf 0 1 4 21 leaves_cf = true := by decide
theorem pos_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_cf hlo huB

def den_one_minus_cf : Int := 3351065964544713719934630
def poly_one_minus_cf : List Int := [3350726016275329868286900, -7348429364365370947391726, 5829598128074800464980595]
def leaves_one_minus_cf : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 12, bs := [2513044512206497401215175, 1988156700466113762115766, 1621897409217561428185897] }
  ]
theorem check_one_minus_cf : bernCoverOk poly_one_minus_cf 0 1 4 21 leaves_one_minus_cf = true := by decide
theorem pos_one_minus_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_one_minus_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_one_minus_cf hlo huB

def den_v0 : Int := 29887320
def poly_v0 : List Int := [10057140, 15192721, 15969360]
def leaves_v0 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 1176, bs := [739199790, 845548837, 994482844] }
  ]
theorem check_v0 : bernCoverOk poly_v0 0 1 4 21 leaves_v0 = true := by decide
theorem pos_v0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_v0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v0 hlo huB

def den_v1 : Int := 62506444
def poly_v1 : List Int := [41782741, -15298780, -9129406]
def leaves_v1 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 7056, bs := [18426188781, 17783640021, 16995020765] }
  ]
theorem check_v1 : bernCoverOk poly_v1 0 1 4 21 leaves_v1 = true := by decide
theorem pos_v1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_v1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v1 hlo huB

def den_v2 : Int := 102881820
def poly_v2 : List Int := [60347640, -257328504, 206585755]
def leaves_v2 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 882, bs := [3326663655, 1975689009, 1037885873] }
  ]
theorem check_v2 : bernCoverOk poly_v2 0 1 4 21 leaves_v2 = true := by decide
theorem pos_v2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_v2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v2 hlo huB

def den_P_d1 : Int := 440639487
def poly_P_d1 : List Int := [244520343, -396634212, 665434064]
def leaves_P_d1 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 7056, bs := [107833471263, 91174834359, 85163142479] }
  ]
theorem check_P_d1 : bernCoverOk poly_P_d1 0 1 4 21 leaves_P_d1 = true := by decide
theorem pos_P_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_P_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d1 hlo huB

def den_P_d2 : Int := 192774760850091672332870400
def poly_P_d2 : List Int := [88217450538277978757615373, -360222791705944699329286632, 447480023399645069818679304, -83495585844828915329384800, -202931186585127226531086000]
def leaves_P_d2 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 16595712, bs := [5718872666044946528919931785471, 4606864908048695242090423952487, 3670269319225104822629838406671, 2899734393959554432021284050423, 2268591832048825708417217114143] }
  ]
theorem check_P_d2 : bernCoverOk poly_P_d2 0 1 4 21 leaves_P_d2 = true := by decide
theorem pos_P_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_P_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d2 hlo huB

def den_P_d3 : Int := 337947351178318120001063088076878261676310164155327744000
def poly_P_d3 : List Int := [33634286883528141480467330422806709469585762951025480, 512019275745538221559267674458757605385622029061296569400, -3293680149899993665284486166647982702073925340450517371912, 8064744757855381261126910418584464916391660700440222555343, -8802579664859654154674968950443972257189675633229145156036, 2513312043983750381883974215178119122821691694629033857200, 1900451409003304046462891795022296508133198948543861872000]
def leaves_P_d3 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 219561269760, bs := [1802926449125867180699300123493388377487711478209355244851925, 873110608153971032267543745342112719591247842524572013737814175, 1317379483703682418675593421110154501550315257480163292892897977, 1483984755503257398123440962200640193436096295838536994880166377, 1480894291214193529186087949443702808932177062914537023055689077, 1380298442733012158150365011968585903059444019240266417801670435, 1229105020776830478229296932440899638072025559269328678758897465] }
  ]
theorem check_P_d3 : bernCoverOk poly_P_d3 0 1 4 21 leaves_P_d3 = true := by decide
theorem pos_P_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_P_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d3 hlo huB

def den_S_d1 : Int := 425881325094168407482075768854125121597551593500
def poly_S_d1 : List Int := [226985005280530864667821832082471846403038577682, -380190462628288329776480386766705757949328162878, 714476666187258448724502362444188708412135290149, 978139319063070213435539231038316896928772804686, -1229072915931959206595082119605657412314610271160, 794709195086768564597030532014361820415158620900, -229084368361339185904677729821427112513659265875]
def leaves_S_d1 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 121927680, bs := [6756776144688202513999386386514980687802450861148935, 6397496157504470042360612421020443746540335747229225, 6089658490286220179030002625621888392283894374200243, 5843324004600958789060036832409994455972965548053045, 5665342922562328660392089352836471887960117256111167, 5560343386373074580399367946694603404395614016918625, 5531394344685720461122944016984366973452431450607915] }
  ]
theorem check_S_d1 : bernCoverOk poly_S_d1 0 1 4 21 leaves_S_d1 = true := by decide
theorem pos_S_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_S_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d1 hlo huB

def den_S_d2 : Int := 276478221973980825535191716376158293775655615983658669801025360417057714957387003120394400000
def poly_S_d2 : List Int := [12939318228189329088949189251272727688213092214892105528435539596550015000395406299942300, 61861655855435223376564835352152321435011018420147252607725159555464189770000125928572467464, -461652077296245346604189525433912245860678524256307848013141759906130698619224136094179803752, 1351018356755313216805902490397037655742727023998397959605821548431972630581223427856016931092, -3779764283562904272340215840466599716792031425084029417432383946411686003112939917566581754665, 3070148778139997230436577233100238521506636767639650956087123950517365686404445411396529080392, -3934127689651890493752184665621139088776738322087002628450515802872037825349672098211906027240, 2252290772153792289174740364124395474322612884741491951503043572100645225459611677666460740000, -394751903070298698606819040581284821608837022694340790950687824880517187739252631453023276000, -387474609736740414803737864283064027658172872083024260024022396497151169136205089117250870000, 180648073464705658045985891698696431261346338944329805484707465581841935873022746269064500000]
def leaves_S_d2 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 421382062080, bs := [5199810597327949024346482379003022439694923503841810142789016486694084715577648469952687605875, 478719855342756866360262014582052966863986764000858955228621250303994725310043612390210639809063, 802664627044202291396420140544515343629418762638832357558195553911709019551880956215954335596603, 1008300550529430044293186032187007309911751173401724941339532368859262619748826564991851595373767, 1117373011731167025994301110741623742550568404351422075630035286172175356906315340996455001539907, 1143333905720010171721768142188745330086199622082931101582573361634233948373855991994988515696775, 1092209642871963517530865840896000882108452227598470272672029903832608035645524919311087300613323, 963178225824577482480898233263181778835159820652686510762981122739391763914235212987019230786983, 748917901673224344564007654454170129871787106360865343230910227680152658354123932393597265617427, 435778646573393839235614270985971918555728495923141136913761352406801444711999115720214222344807, 3815917239131534228051421463043626563631562165979703005023158862942703610417859329807682000475] }
  ]
theorem check_S_d2 : bernCoverOk poly_S_d2 0 1 4 21 leaves_S_d2 = true := by decide
theorem pos_S_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_S_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d2 hlo huB

def den_S_d3 : Int := 832431163696363303481503943162103575460544719475308811529126241427402593778646270741018754323647285495211234542516680942499338482764525830445055783795481585120000000
def poly_S_d3 : List Int := [710417616190102727036009847820965246754251727468640496489014922795413071431227382896073501559450598458822277699899529739246496569131515350882534203515935000, 32403703018226314692655922503740579300083899051897925204286539276016006431838746829026728798688877352112170379579238518343674749256801838126162486066142294786600, 112534566239012839465304117947619285539557125065501585984239007648458240585947877821735360774336761161956704904944635439318081050620465389418896712534271700690674844, -2381394647887949088678934606097493303458882669569746759355924206640700006650257663609326688376358282997087615912133132831400745708500955681528324203716923649204647368, 19477953515761910911711645648186204430026891754227888295125175535910628033893996711224549867697721317323215821183393032812335815037786311998206180420957627479024745270, -77463767822867543289619278257164054557615463944752510875786000574385192861582640460079577971483809073480016859537411635696877424774844485036496249079310585049532763238, 161888887985828428001746290942374941287597104657071855499198677229408642698713358967705322489500460827294890343133892365019155298722472766824808775349218305639360190087, -227711328582386253573928536645311573788989365766395600750883799551676465726448429975981173499190050054676629727319007843473810925404807759213686118705382616775803917978, 328187279693439150573280776790327741782999603689039083382218128809125093762797259042383945937482324181146746420889065724835188976560334488105925701122831744881436534400, -275010639210419739832013220774185618375589806073154908488272475763562349667066616821203873823067460434283322750810399203138668812823073217162223033616325817851765757740, 229709019650062189986755179942114028213783575066719322094802906132966650893147289999304421886928605417774553226454547848540857417652518723182841754762810450953824692550, -113006342307448183768453183613115507876505584451840484722953628774712498191713737115721294844321434825265820034749886374067294858705699367376106104061722046025048280000, 46412627895702044366769508888872395464182275128775574062114981257734157152883360403586246507986168158995388158614821517049658994104271808157403995579156984239143670000, 11792475660327935114184451914504558602997785060849457056550221445640513024997846800774038813931440062809723017979189851262734443132830021294685284352494483639242900000, -10370325190817881564550951468267195113778318805680433073417308188250814621837790653152639093996479958476390810779488828957297443358647168011315950171510262383247500000]
def leaves_S_d3 : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 97183513530335232, bs := [257197320517895184991153330953090461823740337651500171632874259862225268408559615704972605931387692119048273994535770780789077246505164667925829277791774631847491875, 159867169469081970346901670621894827508302474443537842336074855390460444681528543588097181617815829215755416631704388247859566237174318217272199196641071441400080603825, 16562941501689237319609739180708099477905535754754054108637543678514818026751537108105414835519017050378546484378932809306988798405761346509378861844626196929261702048423, 32841134181340872164016609449621739498421997757886515216268762589588557811482648935039208750803806132877367458373340719941023417151748306946551657953570873315669225616533, 41899195106308239168455705379739635854880597983777178493620007791745325715913347181351770546285891768419623722545368483376413657986763244726071755721365857388905558112459, 42402677031993436394312904632362221939126507216996721671123936780769564730083342008439696501370967784347853688628481311025514571414597389222396669620943475960940169809113, 36197734141598556385692105994976968622338066526291194145911713021268724596743558463568062983714872651970089482834222218648818400640014314132755024602967141205340873094671, 26444500410852764143791254785405021854089429240405178103316646757727721595036668422822676743334360613028722259437610644317545619201510278985239372648762595402976964318205, 16314091817147405095954356762416769635591673525009289957624774100025474793265263923119582363644649149108789188169540018640234185566788900048016199294494309154015586267379, 8151418700534264828956439330452601300065560782223330822031904714559008120699035156508542357534661819871381794428491914628508744245936189004445731414013768762236605009537, 3046946023334896210418712420176232828389681098747707161208213145208447315107306584606448842255716329726622133075510680383812714707006168193566253515093529367634389631991, 794176833339796269892941756664264071906267180417198070635412143337106941997993935269344675478209550998537751238419081790451357029562647532250962644138417226028662801637, 238910132971744127648747693179256347548167790686211627920810113032796868187214061479560242840222967350355778865251758277701182142984018504862516668662149131791374181787, 53819728295768953041861760169289306786110544095264245990616477679798802576509103321077979238845275782465257611695087571751881489856929765644560091075802824914045268905, 200960137064420914602609223793719673939609483203922909836989529923137554172216300463318315890569516916505188836201681379046973010452531244951653573023173268612577375] }
  ]
theorem check_S_d3 : bernCoverOk poly_S_d3 0 1 4 21 leaves_S_d3 = true := by decide
theorem pos_S_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_S_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d3 hlo huB

def den_S_d4 : Int := 672796079564208345208030205701547023168681840641140755624691797875529840192244440505710274013461723951584006120989192140924554454700361685255314905640922826827970833918719196270183242597896218062071321600000000
def poly_S_d4 : List Int := [11916118709472276956843783060447783204670652141225696006686740191486833909417474566537451926406647921901391203225410078169448761856933851793591268913915418053257155159302210113415718483166655000000, 629686910288378707373932411349242976648813346653728349501827850838676969352392415970738012444601786076312700256586440633927854502783365465265534239697642597136724746618675150379669454721195059576200000, 2887935173478631382979692763950300550283627833978606150990129720125697524324175057169610080675882426272063567290786569471643447132494275120674776010146885316091748528848939698168576808646757882151719466000, 965172480893723124731810797663327946217778562475089818320513188936191880468067310132030628033089491940890692034103479949840516108633062111533542920680761446634412186935138971116976059463357798591664632580960, -43302014345407075102331612675204495447802183098670741973538146509119262861351776407983817796124044682743458607369782929010182800427856652116705989989158602728731545628174982500860076631805843567877312727385680, 772999491465159247587966784098050817746684991281376431013258873921161950110909586197926791084297593373319051678194879941029879302679385821735118223679473333551990676336220386928888021293528418498258574351434080, -7361349813716237470464366917683786040233484903684973386373716478707502881961151557730084438678733892037758345071735396789634933224174957527405733437555359642141106736301349238811865933027011890316439891942511864, 40760497599113051406324532526949501467797312313187775787077324886855175030107483242735895898176821504125231666778482067199248209331157552390183076360824516843037399773813281703200128391716919172521981394363418256, -133844480256377832396943889663765542976064794180772505786218246680034759470205118047112081188571130221142637317871390129039055431881526709534296538063178324961688878308680130174832737165025915267535937708788132124, 262284049419876443779063161613493045702403633832572765775077174634801202766010580677780102381565968956400308508595824384755895321813307338892541240761714643077147866417030187118022258985452866696967866276581800772, -344167925155558348865303711148545568989258598790878566856284619186350040514631659236825968979897253158029298213456735449478635366847467888926114987204036608379639806299431456220360351751541412543711422030240017055, 414730403141171142483636683699715632794426019474557903805899283456144330567613619623826186094782621286649899470851109274269125011804504490377764029107885963705860957178655882051023465220387607611368289097973203694, -384209777442177856280434696809193253250491600744904999560086004556373637346974724068372953348686445714148670437790391798437445895538223573041078230994215137912433825435259130947324466216139164445315981395262413995, 217394171108947915512522695681811542507305031356167956876786358184813678753576661694440802527811600938707494769428065447512230922730110088407116380980138940404368748200682869386792375048771865066772875354310866120, -151510209902367079866972657285203134997460381275758004875960477557237003290897981649115735155954131603958813273944911911964081871084600677887366072005825952735381421957337243615833150260765277799235772626191771400, 14835413376084521029426970461990331890884687535228009569268228779359402645775774254321255689110358536306188675668933831102885655072628335149215321015151730558740232483490589454812958614399225196825546412144750000, 1960991552297585084160512297185283032288260366169821868636568001659191983060301073930301864458361846191738228178235068185419329909820833437033671654119194680505174611820571349206884401972025182013912017193190000, -20544722763543544920947688025366862612557144776933980748943628976053889805961749707012738571082530490891883191833112865135426293251980287711851086519765969438354318209437937051246296776805713822876869030761200000, -3440647807372948309500189667829428883520934679527806179508751595238690827955209493148581523184669188886303754946374817061112786725275917732436067851279503331422541544730415193667389516057619932675036527320000000]
def leaves_S_d4 : List BernLeaf := [
    { A := 0, B := 2, L := 21, S := 16008943379961692160, bs := [727708701053023798800839828680470353025867758442683107670663428328591489784055145732038770410220975398672317780064133944341708302192134695859911140518697411989869598071390821212150161828473479468748890254687500, 204190785618704815910020031926973326641082701070003240946436321641773155248573068229524351347090579044276938253645157253588528090009821450863285431898486348897637195190009850092912672268228515775515370437024500000, 10863041954282761317604952785187103840496252356281556984906293623184911163906948990093562393942166645795746470015000100431630769719445793512735652327803382911115342603788412087604961900652195109169865644356931645000, 94375130598884511863815925882279621423913650394875946387616920527043182118833764714187196138268824542665886158034639760483670344462329875220309341957356915667634488036161321679317147270018332198321536548640079408325, 242041150944531236897939238987680397656972604019913734715089954235807571742157289629511122958807693635929946954026334268467045239444188167965519308599263676378096735798746153139106479779056389280766572097981115094180, 417234040978729309445033078937957860358000225443591946457347132890134988662414490852246998806109402545481847146143819188901836701585934143574250259522385100172570156440090031209575652681041149108625879915429559598950, 580497769896482447112876528426068509207827133588685521559457366107263090403124863128375555365679349312720570439508077684852256687264554072775205005534543497210088192876759358863259759485572027120380149999911462708240, 702134330909945379233599132112545203613003804522501632671291800150445062901609077953601235944068494088794831344414082156706356500055130730763944235230200847587161163299096313095489125515894184895984878968557762535435, 766573452718294289452566873276606735769107109934088667932418634130620841398540464198963627712858208763009844255257307718736640562655348458194577794777081662889115434058569869567523372372905688892252119442930781315740, 771767600984228243120749694157119504245178441004654760119861118024309675862912614701082024799899842278661809856602831816082003372929745956095922938125860816634262778866446400445282467223621190161319447827918074102908, 725985772989022134104140021909411568722979072663322992182517693826028578023374569986473055804549210257586153954493976270899697500150371509884709924673409996627785480360466789868789901914608263352640002899684236861080, 643668559615378681181126505742254867413775764012727401779018633484207393559802826017437502732148788809063618409182380090472360726074337626709496712504750825194658685658688774942930669298494610243668722493103449587665, 541433073713915854777113439829466199718351519227575748170290377271964846057610972349118414992055514713588701663703299278291912987882193132422103114707259621056758503507731993316168829870106124058316009858648821316020, 434862065298038801372485134147944601361436738740047202582329307427615150893248680250940671585638363799493721143004742365171245407517736491306919959606771401830808875514788730868436888294183300152918765490734745004610, 336362077488431080953406876365611848365978551704012280707567837613021290405882335364924445500851897261835398185037620051468492687004119122849475093534516726232133053963241966359383189177640871881754299210813688467616, 254118328789946082613617341715403671536707811995091039482705413990707057557477714958548148483324685193792270239209831218033536190255302872305252288720769852989136458592926187057622823946626172568083060309457154962615, 191998429155631540688450599332210886433432766048749511973057809902545884395954509957520668979063710195336464803891334620362630366242366827878118076917146681088721307730547630291959106947516816270624188799526268169900, 150153706893124613775898841472401018093780893704106263089162673294146459230076499585353152273117849614388373077857575425378564074349805773164399801005884711889965871083443160394380033973163205587439380157236321929880, 126027433278669006362808276124051652497643783594686050527134791206304626790252958787380907745242686945715010544762319467704553067630606151128317485671229974767254191354453321107376901954872289372390121728346881533160] },
    { A := 2, B := 3, L := 21, S := 7816866884746920, bs := [16131511459669632814439459343878611519698404300119814467473253274406992229152378724784756191391063929051521349729576891866182792656717587344424638165917436770208536493370025101744243450223653039665935581228400836244480, 14587429948344473940001663161584252121545629253116920863503468820785114953003672113714532541607053518256426147611480510575046088226688811534115369984499533594354988990714675387376043001053034401902783041779476650854400, 13610338793756957289546625139656628811185326597641164421833436511821080644088708529018557601521305440654122279667416232877831152922207601569490452541533061844934841709438993852546272662476421987119968109159368652449920, 13159330336326982134863884605904982964295761751828941265600992940167622818094036369822196321209909032160881993635844312128509438792121740537977406231965957991938239332788429197134793185394726976979274580900229885680720, 13171832460223300114853813013992236444093313004171897060228591811238972242079368001025406963506607277867750531534251567022655813034626944801946892905162226729477772727972459556305491729816512923188884589490567566798048, 13567641491819583722032397513875925007190251015079941657184725001176664535120785382998828733025456057636139571997042718622544127930287167854614443347587488678360997832624084710135556343625930778369207548000003488815040, 14253768893565738874246290849030555162935924387538157948192843048949480334925768166848769659417486050008908046479490542821230253090852459199004892403618742015721855478901546644173394763682136426743855839034285529772400, 15129811040139713051316220020959515718233606168398841914279268546908887524694219835428745319782409544962191116546835891122490766279583164126245224335553462973372178002390054000997744717990687137530932305197781850904040, 16093531618650057485008486818548925566191522822036693404884473646709979759682423356450599153104763992008264224089730474472210891406226072063256360678301566497096394982883584128151894290457008821226389382140902994711360, 17046342409616886268763361050896491922946164115158983031287488382100517153802493141400922762449097975214657062364567987703670481094449442076659995257942244440976157101028368037146778645115877926058094017289042806368000, 17898379329528756625321814478583561873524474203089325360256940618806842411194651517147912680688805630102521747246613572339719865488587501713398476431755052626109991583564647691873217197433188540658006920037570055024540, 18572895656450668217594619156232915980282285924459947535501731717796379421521895176049623967949119907535958924243819879507548734483317863434787976257422015967543037488710566838832860376286423842684352828513316314339475, 19009732369920254054780203786125278678501663112285639803915884142022646570691216184475153933184882702613734015434622880415750044403566620419879783487144797991605513625197771677119338771401000348400063478280586342234110, 19167675599373537921536836364781558994039784555810829508177566901737193071261710158390114640890574510122934114566489582720679434596609195744185212748319191880646044039229408559722012040739486131533165674596767627413660, 19025572394172752153177236868615884775044173936307354997321055988980444642062264807201898477841465904327724029215766014012446329901075981490969485356575553966493616312696073829065165107707420863447096756295643877431302, 18582147510652654340545227119761206981736636780495016170847217703723463557885330252906286184261140376820803186472981273295569305081069748175336300289320156616554341703756054969752838497594965497297367559804846282429605, 17854544756737542373946949927495515871544385489220766629194899796005008479077138450270313592765020485197564652492568025492416858781539452171486828467677080271906964282314052753557499373596073908954895430140483194438600, 16875705719668407501871600023367276430754799649417741963048904557968184936337417084174191226184368498670784425623048582311229067889891034472872842451107503305660421843956744133193562035747131964245074141767147634828480, 15690795467816722665759542145588357353611502392210893363252069287439271907354760923549623918056938991787826442702655950727636705966280653235118635340761225394020817011948793586584741540868217646208001932356445065237120] },
    { A := 3, B := 4, L := 21, S := 7816866884746920, bs := [15690795467816722665759542145588357353611502392210893363252069287439271907354760923549623918056938991787826442702655950727636705966280653235118635340761225394020817011948793586584741540868217646208001932356445065237120, 14505885215965037829647484267809438276468205135004044763455234016910358878372104762925056609929509484904868459782263319144044344042670271997364428230414947482381212179940843039975921045989303328170929722945742495645760, 13114903749330803029498718416379839562971196460393372230007558713889356363146513807772044360255302457665732720810997499158047411087097927220470000026291968625348544954282250567122217394080416636806606592497672916073160, 11563016136285491206753609329511429907364099499503826953751880676202543339366582827022292002572072484617783162627091497745276680659719777060059643829542088499128917958237680645947345641961635555155130778683841788157195, 9907610926331056995803691752079481711846780927652175725689072207359372231709773673658998681124066445642971660558489017148753622993442196833930173283003728083025598642749785279584321603236730183471304982382867013803422, 8214725851913725058759788520015600065671427322452634546890121080131295488477786638655177471352676119675043034718465503360409523424215011564972841474555453030505990388435215340642815468234422866484864401438906706112600, 6554520504324413696267515793968145271679937568069107559012318371672768250067589261508375023053742726519255769466684162216102064890007162306864049049199730552978013795641080365970338544952269380681862877318707223783030, 4996005574662290995628050797798423221200312068480800477187079091827012545904265576809138389987690867936603885620656324353045958160910248702399495325933755508723256572165464503616246779086314815312638357700313904307905, 3601335016275018363004970254950584867960953087473552356338772313997423017774966379595129222410375584198682684871495778185695316240280239344501367907240158413618306054290854258875519605970885944988133218171529954010060, 2420071730976111191181422968001944437266291492375049260924350883882177824636798248484013616601099539049828736218608397556683371602921374110902070696209123229744434017845659495122420273735045063270309350460936225682184, 1483948148274876516686914600223097043326344810356852023894616115955555156207113195978323174126107891790885490080088843246300864198769463876945855797671038064582381537521171091872854254868514766316740459360028420359280, 802759358974585201533566676648644226456249503555042038767244054141210329616852343511527936201355013498235217847112806290706479108346938338113235473677252070343444029539560118175194031295797577640343748703978934014360, 362147235233589646312210904270620552835227694420988461113299536602964358056458053841905726106241783003444415636722946955312375398209625548508100087949442309908741357886054974541475018970318595955530348777497176773360, 124158106600681674339737402429962842895700655711908039527643313098631265573771386765428924959519814047945626640104195759005713384433512653251907264516857780205416589117005064693488855223422565664237836836349831937120, 31582873086355885719863271825943452358354299040860145699928090598910823569398554689950193898960001354239527009432175731539679470848344812381548353669253323028486387093876730019188068539613274709920817228617480058656, 17215632954047053048549254704549969172796389161539087421502414212661102654620629961332843050211882200861418901698417461561045770500335989600686181718586367166195444775652998207127388604673108815886514202690922546160, 19293582285271694311585447238717469802684461065714784363154305250808905620777853202994365506492254147719484633673000963287756085847313010218486507594976442097501182171534851970033587476479988200165253780809444777600, 4505572176412251852878190302147957230182638715796369987866925668303482697956104656926989801609409515063114601071266249943505908983839329901615036616914586225350667384213254195383879991587008915928346551201290592000, 77604486611665036065445029455705099076410182718494650529418240846837462691016930701161270013379047558835792591990174320977449045326914470095971886292480636406455688310444175197653095069218401606857320412056000000] }
  ]
theorem check_S_d4 : bernCoverOk poly_S_d4 0 1 4 21 leaves_S_d4 = true := by decide
theorem pos_S_d4 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_S_d4 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d4 hlo huB

def den_branch1_margin : Int := 19620282089451110847780
def poly_branch1_margin : List Int := [24086069508371850699720, -77359910669366761409750, 113694230709708438299996, -60939914787392541008409, 94030371914603270376230]
def leaves_branch1_margin : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 508032, bs := [47798804939363937713594340, 40488293381108778760372965, 34542112591370121066751542, 29751325719448333063558383, 26152626273930910091992360] }
  ]
theorem check_branch1_margin : bernCoverOk poly_branch1_margin 0 1 4 21 leaves_branch1_margin = true := by decide
theorem pos_branch1_margin {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_branch1_margin u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_branch1_margin hlo huB

def den_gd_r : Int := 7405413418624130
def poly_gd_r : List Int := [15043381527528900, 2824461365921181, 5610142270015334, -17281090657212431, 16715754331549000, 15077461109472580]
def leaves_gd_r : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 15240960, bs := [223901929810358265375, 225503399404835575002, 227407816681893712665, 229437433280487064788, 231479999305522209795, 233545029071939914910] }
  ]
theorem check_gd_r : bernCoverOk poly_gd_r 0 1 4 21 leaves_gd_r = true := by decide
theorem pos_gd_r {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_gd_r u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_r hlo huB

def den_gd_sig : Int := 984918529037540288054301261534562363850878940400
def poly_gd_sig : List Int := [6565191391084679153483883451095570543863245200, 53500001551105185860589848053282329329599855800, 409456784127433401908027793248979853309231724693, -5077158556675564375342787214441755686814985250398, 15939830209034650732476498522659740576389099251557, -2187790893122766468951684238043600107913548218000, -5008000076034675646959235173830264510380502146920, 5914760478018834050637214256212525550828716255200, 3062100128221442303849791012556849163264555886800]
def leaves_gd_sig : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 1003708661760, bs := [100548392720701234557835057074385765326609088442119500, 120057268598814648904122633772980266621015168859319125, 147691814357936979111275022028600773104342952853051335, 173856200325951408509894354005952366528512118300063910, 193545267930943099841535993444266133931442403661553046, 206194509754242205557980420166690463629653821819643355, 215399228356990870266870261099427183280799791408805465, 228605879232776594134390231531877193522324488455907220, 256959862468710380656746912927534062510853159567682480] }
  ]
theorem check_gd_sig : bernCoverOk poly_gd_sig 0 1 4 21 leaves_gd_sig = true := by decide
theorem pos_gd_sig {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_gd_sig u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_sig hlo huB

def den_gd_tau : Int := 148851610024206952579614442750320539722054356418000640005548000
def poly_gd_tau : List Int := [949490543415198531516085117161467670034061261810538596196000, 16832615314677540846304018499928517903654956618965872493156800, -151728631052055915811758364498401387074296829067430947679237460, 1006612663660843965780426881293299015654829476373805762813167269, -2772336417132599569686783689578888521990113633208101132888344674, 1957549774856199007891706257679299843208368210451917248129448161, 109250464149282833719988445619409177152764837870100827445944600, -2939176038689312532702986955813134311618070612424146304092781540, 848736932328116593434036917628558993440653818844705479243520800, 454641300127176598104774633965064064999581955272693796008769200, -865128086233976272526408275559075773051241077631079051542256000, -314072759160338754794404586214673184676290126795643335252952000]
def leaves_gd_tau : List BernLeaf := [
    { A := 0, B := 4, L := 21, S := 350567331710238720, bs := [79360095569889717635161489644523136651620952351042454321580001818858125, 103721995125688061506147069046510580065770645159832081639207351869399125, 119718281455073915036525953447713167834674780791091537645390463160023415, 130872761231992920941859120453545337503877563289924596474167352196293997, 139784955258264381771572252734450683501245780776577984174275592922840969, 148218892921368737095953705821750290177856737028467477675527468491944485, 157192850576245290496835816603661216544176782950403201426334255993461715, 167063261989507046185884204839538939240076479898323096469295014377429645, 177596773933009832781326871256514975972436383875709676988974456113789157, 188025392988051207960292149547826578888376038098713631301014524293970229, 197080457377931014834203614699616630909818448219896413114054280597273295, 203001042608856631360433294150164934544697709212907950372535567451157805] }
  ]
theorem check_gd_tau : bernCoverOk poly_gd_tau 0 1 4 21 leaves_gd_tau = true := by decide
theorem pos_gd_tau {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 4 / ofInt K 21) :
    0 < evalIPoly K poly_gd_tau u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_tau hlo huB

def c1Den : Int := 400413920192879813220
def c1Poly : List Int := [1274540952149339044170, -1791953782335143812861, 1918987181930678987270]

private def pS_scaled : List Int := [1, 7]  -- s * 7
private def pS2_scaled : List Int := ipolyMul pS_scaled pS_scaled  -- s^2 * 49
private def p1pS2_scaled : List Int := ipolyAdd [49] pS2_scaled  -- (1 + s^2) * 49
private def p1mS2_scaled : List Int := ipolySub [49] pS2_scaled  -- (1 - s^2) * 49
private def p2pS2_scaled : List Int := ipolyAdd [98] pS2_scaled  -- (2 + s^2) * 49

theorem alg_id_c1_sum :
    ipolyEq (ipolyScale 2 c1Poly)
      (ipolyAdd (ipolyAdd (ipolyScale 53589806003734 poly_v0)
        (ipolyScale 25623848971020 poly_v1))
        (ipolyScale 15567917449084 poly_v2)) = true := by decide

theorem alg_id_f_balance :
    ipolyEq (ipolyScale 1 poly_lam2)
      (ipolyAdd (ipolyAdd (ipolyAdd (ipolySub [260548729809316036438637417130] (ipolyScale 1256234669585966980026 poly_lam0))
        (ipolyScale 2034049521140923466565 poly_lam1))
        (ipolyScale 37234066272719041332607 poly_lam3))
        (ipolyScale 590178742498915429860 poly_lam5)) = true ∧
    ipolyEq (ipolyScale 77751 poly_cf)
      (ipolySub (ipolySub (ipolyScale 1256234669585966980026 poly_lam0)
        (ipolyScale 2034049521140923466565 poly_lam1))
        (ipolyScale 295089371249457714930 poly_lam5)) = true ∧
    ipolyEq (ipolyAdd (ipolyScale 77751 poly_cf)
      (ipolyScale 77751 poly_one_minus_cf)) [260548729809316036438637417130] = true := by decide

theorem alg_id_branch1 :
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul p1pS2_scaled c1Poly) (ipolyScale 400413920192879813220 p2pS2_scaled)))
      (ipolyScale 1 poly_branch1_margin) = true := by decide

theorem alg_id_gd_r :
    ipolyEq (ipolyScale 2 poly_gd_r)
      (ipolyScale 1
        (ipolyAdd (ipolyScale (2 * pivotDen) p1mS2_scaled)
          (ipolyScale 2 (ipolyMul pS2_scaled pivotPoly)))) = true := by decide

theorem alg_id_gd_sig :
    ipolyEq (ipolyScale 1 poly_gd_sig)
      (ipolyAdd
        (ipolySub
          (ipolySub [-3939674116150161152217205046138249455403515761600]
            (ipolyScale 50198999410262504247353180 (ipolyMul c1Poly p1mS2_scaled)))
          (ipolyScale 220007648457626271 (ipolyMul pS2_scaled (ipolyPow pivotPoly 2))))
        (ipolyScale 880030593830505084 (ipolyMul poly_gd_r pivotPoly))) = true := by decide

theorem alg_id_gd_tau :
    ipolyEq (ipolyScale 1 poly_gd_tau)
      (ipolySub (ipolyScale 743488687668525474715116733865739560466800 c1Poly)
        (ipolyScale 220007648457626271 (ipolyMul poly_gd_r (ipolyPow pivotPoly 2)))) = true := by decide

def PScale : Int := 181700964200838440669539261603798800
def P0S : List Int := ipolyScale 412357424973214987129692400 P0Poly
def P1S : List Int := ipolyScale 10570273047892009071278705475 P1Poly
def P2S : List Int := ipolyScale 15670641618453763544600915775 P2Poly
def P3S : List Int := ipolyScale 58776271010169645037697891442 P3Poly
def P4S : List Int := ipolyScale 4056632436063356731208810700 P4Poly
def P5S : List Int := ipolyScale 2185323390675880023009387960 P5Poly
theorem alg_id_P_minors :
    ipolyEq (ipolyScale 1 P0S) (ipolyScale 412357424973214987129692400 poly_P_d1) = true ∧
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul P0S P3S) (ipolyMul P1S P1S)))
      (ipolyScale 171263293212891943216934690554838206137170475 poly_P_d2) = true ∧
    ipolyEq (ipolyScale 1
      (ipolyAdd (ipolySub
        (ipolyMul P0S (ipolySub (ipolyMul P3S P5S) (ipolyMul P4S P4S)))
        (ipolyMul P1S (ipolySub (ipolyMul P1S P5S) (ipolyMul P4S P2S))))
        (ipolyMul P2S (ipolySub (ipolyMul P1S P4S) (ipolyMul P3S P2S)))))
      (ipolyScale 17750992844134779582932133269705051618445422069250 poly_P_d3) = true := by decide

def c1Eval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K c1Poly u / ofInt K c1Den

def alphaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K alphaPoly u / ofInt K alphaDen

def betaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K betaPoly u / ofInt K betaDen

theorem patch_beats_gd {K : Type u} [OrderedField K] {s : K}
    (hlo : ofInt K 1 / ofInt K 7 ≤ s)
    (hhi : s ≤ ofInt K 1 / ofInt K 3) :
    let u := s - ofInt K 1 / ofInt K 7
    0 < evalIPoly K poly_P_d1 u ∧ 0 < evalIPoly K poly_P_d2 u ∧ 0 < evalIPoly K poly_P_d3 u ∧
    0 < evalIPoly K poly_S_d1 u ∧ 0 < evalIPoly K poly_S_d2 u ∧
    0 < evalIPoly K poly_S_d3 u ∧ 0 < evalIPoly K poly_S_d4 u ∧
    (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1Eval u) := by
  intro u
  have hu0 : 0 ≤ u := sub_nonneg.mpr hlo
  have huB : u ≤ ofInt K 4 / ofInt K 21 := by
    have hdiff := add_le_add_right hhi (-(ofInt K 1 / ofInt K 7))
    rw [← OrderedField.sub_eq_add_neg, ← OrderedField.sub_eq_add_neg] at hdiff
    have heq : ofInt K 1 / ofInt K 3 - ofInt K 1 / ofInt K 7 = ofInt K 4 / ofInt K 21 := by
      rw [OrderedField.sub_eq_add_neg, neg_div (ne_of_gt (ofInt_pos (by decide))),
          div_add_div (ne_of_gt (ofInt_pos (by decide))) (ne_of_gt (ofInt_pos (by decide)))]
      rw [div_eq_div_iff (mul_ne_zero (ne_of_gt (ofInt_pos (by decide))) (ne_of_gt (ofInt_pos (by decide)))) (ne_of_gt (ofInt_pos (by decide)))]
      simp only [← ofInt_neg, ← ofInt_mul, ← ofInt_add]; exact congrArg (ofInt K) (by decide)
    rw [heq] at hdiff; exact hdiff
  have hP1 := pos_P_d1 hu0 huB; have hP2 := pos_P_d2 hu0 huB; have hP3 := pos_P_d3 hu0 huB
  have hS1 := pos_S_d1 hu0 huB; have hS2 := pos_S_d2 hu0 huB
  have hS3 := pos_S_d3 hu0 huB; have hS4 := pos_S_d4 hu0 huB
  have hb1p := pos_branch1_margin hu0 huB
  have hrp := pos_gd_r hu0 huB; have hsigp := pos_gd_sig hu0 huB; have htaup := pos_gd_tau hu0 huB
  refine ⟨hP1, hP2, hP3, hS1, hS2, hS3, hS4, ?_⟩
  -- Evaluate scaled s = s_lo + u:
  have hsld : (0 : K) < ofInt K 7 := ofInt_pos (by decide)
  have hs_ev : evalIPoly K pS_scaled u = ofInt K 7 * s := by
    simp only [pS_scaled, evalIPoly, mul_zero, add_zero, u, OrderedField.sub_eq_add_neg]
    rw [right_distrib, neg_mul, div_mul_cancel _ (ne_of_gt hsld), OrderedField.mul_comm s]
    have hre : ofInt K 1 + (ofInt K 7 * s + -(ofInt K 1)) =
        ofInt K 7 * s + (ofInt K 1 + -(ofInt K 1)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, add_zero]
  have hs2_ev : evalIPoly K pS2_scaled u = ofInt K 49 * (s * s) := by
    simp only [pS2_scaled, evalIPoly_mul, hs_ev]
    have hsq : ofInt K 49 = ofInt K 7 * ofInt K 7 := by rw [← ofInt_mul]; rfl
    rw [hsq]; ac_rfl
  have h1ps2_ev : evalIPoly K p1pS2_scaled u = ofInt K 49 * (1 + s * s) := by
    simp only [p1pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero]
    rw [OrderedField.left_distrib, mul_one]
  have h1ms2_ev : evalIPoly K p1mS2_scaled u = ofInt K 49 * (1 - s * s) := by
    simp only [p1mS2_scaled, evalIPoly_sub, hs2_ev, evalIPoly, mul_zero, add_zero]
    rw [left_distrib_sub, mul_one]
  have h2ps2_ev : evalIPoly K p2pS2_scaled u = ofInt K 49 * (twoK K + s * s) := by
    simp only [p2pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero]
    have h2s : ofInt K 98 = ofInt K 49 * twoK K := by
      have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK; rw [← h2, ← ofInt_mul]; rfl
    rw [h2s, OrderedField.left_distrib]
  have hq0 : -(s * s) ≤ 0 := by have h := neg_le_neg (sq_nonneg s); rw [neg_zero] at h; exact h
  have hc1d : (0 : K) < ofInt K c1Den := ofInt_pos (by decide)
  have hsld2 : (0 : K) < ofInt K 49 := ofInt_pos (by decide)
  have hb1 : twoK K - (-(s * s)) < (1 - (-(s * s))) * c1Eval u := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_branch1 u
    simp only [evalIPoly_scale, evalIPoly_sub, evalIPoly_mul, h1ps2_ev, h2ps2_ev] at hid
    have hpos : 0 < ofInt K 1 * evalIPoly K poly_branch1_margin u :=
      OrderedField.mul_pos (ofInt_pos (by decide)) hb1p
    rw [← hid] at hpos
    have hsub := pos_of_mul_pos_left (ofInt_pos (K := K) (by decide : (0 : Int) < 1)) hpos
    have hlt := sub_pos.mp hsub
    have hrew1 : twoK K - (-(s * s)) = twoK K + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    have hrew2 : 1 - (-(s * s)) = 1 + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    rw [hrew1, hrew2]; unfold c1Eval
    have hsc : (0 : K) < ofInt K 49 * ofInt K c1Den := OrderedField.mul_pos hsld2 hc1d
    have hm : (twoK K + s * s) * (ofInt K 49 * ofInt K c1Den) < ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 49 * ofInt K c1Den) := by
      have hL : (twoK K + s * s) * (ofInt K 49 * ofInt K c1Den) = ofInt K c1Den * (ofInt K 49 * (twoK K + s * s)) := by ac_rfl
      have hR : ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 49 * ofInt K c1Den) = ofInt K 49 * (1 + s * s) * evalIPoly K c1Poly u := by
        have ha : ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 49 * ofInt K c1Den) = ofInt K 49 * (1 + s * s) * ((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
      rw [hL, hR]; exact hlt
    have hsd := sub_pos.mpr hm; rw [← right_distrib_sub] at hsd
    exact sub_pos.mp (pos_of_mul_pos_left hsc (by rw [OrderedField.mul_comm]; exact hsd))
  let h0 := evalIPoly K pivotPoly u / ofInt K pivotDen
  let r := evalIPoly K poly_gd_r u / ofInt K den_gd_r
  let sig := evalIPoly K poly_gd_sig u / ofInt K den_gd_sig
  let tau := evalIPoly K poly_gd_tau u / ofInt K den_gd_tau
  have hpivd : (0 : K) < ofInt K pivotDen := ofInt_pos (by decide)
  have hrd : (0 : K) < ofInt K den_gd_r := ofInt_pos (by decide)
  have hsigd : (0 : K) < ofInt K den_gd_sig := ofInt_pos (by decide)
  have htaud : (0 : K) < ofInt K den_gd_tau := ofInt_pos (by decide)
  have hr_pos : 0 < r := div_pos hrp hrd
  have hsig_pos : 0 < sig := div_pos hsigp hsigd
  have htau_pos : 0 < tau := div_pos htaup htaud
  have h1pq : 1 + -(s * s) = 1 - s * s := (OrderedField.sub_eq_add_neg _ _).symm
  have h2eq : ofInt K 2 = twoK K := ofNat_two_eq_twoK
  have hr_eq : r = twoK K * (1 + -(s * s)) + twoK K * -(-(s * s)) * h0 := by
    rw [h1pq, neg_neg]
    have hLr : (0 : K) < ofInt K 14810826837248260 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLr)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_r u
    simp only [evalIPoly_scale, evalIPoly_add, evalIPoly_mul, h1ms2_ev, hs2_ev] at hid
    dsimp only [r, h0]; rw [right_distrib]
    have hL : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K 14810826837248260 = ofInt K 2 * evalIPoly K poly_gd_r u := by
      have hf : ofInt K 14810826837248260 = ofInt K den_gd_r * ofInt K 2 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hrd), OrderedField.mul_comm]
    have hf2 : ofInt K 14810826837248260 = ofInt K 1 * (ofInt K 49 * ofInt K pivotDen) := by
      rw [← ofInt_mul, ← ofInt_mul]; rfl
    have hR1 : twoK K * (1 - s * s) * ofInt K 14810826837248260 = ofInt K 1 * (ofInt K (2 * pivotDen) * (ofInt K 49 * (1 - s * s))) := by
      rw [hf2, ofInt_mul, h2eq]; ac_rfl
    have hR2 : twoK K * (s * s) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K 14810826837248260 = ofInt K 1 * (ofInt K 2 * (ofInt K 49 * (s * s) * evalIPoly K pivotPoly u)) := by
      rw [hf2, h2eq]
      have ha : twoK K * (s * s) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * (ofInt K 1 * (ofInt K 49 * ofInt K pivotDen)) =
          ofInt K 1 * (twoK K * (ofInt K 49 * (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hR1, hR2, ← OrderedField.left_distrib]; exact hid
  have hsig_eq : sig = -(ofNat K 4 + c1Eval u * (1 + -(s * s))) - -(-(s * s)) * (h0 * h0) + twoK K * r * h0 := by
    rw [h1pq, neg_neg]
    have hLs : (0 : K) < ofInt K 984918529037540288054301261534562363850878940400 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLs)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_sig u
    simp only [evalIPoly_scale, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_pow, h1ms2_ev, hs2_ev, kpow, mul_one, evalIPoly, mul_zero, add_zero] at hid
    dsimp only [sig, c1Eval, h0, r]
    conv => rhs; rw [right_distrib, right_distrib_sub, neg_add, right_distrib, neg_mul, neg_mul]
    have hL : (evalIPoly K poly_gd_sig u / ofInt K den_gd_sig) * ofInt K 984918529037540288054301261534562363850878940400 = ofInt K 1 * evalIPoly K poly_gd_sig u := by
      have hf : ofInt K 984918529037540288054301261534562363850878940400 = ofInt K den_gd_sig * ofInt K 1 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hsigd), OrderedField.mul_comm]
    have hT0 : -(ofNat K 4 * ofInt K 984918529037540288054301261534562363850878940400) = ofInt K (-3939674116150161152217205046138249455403515761600) := by
      have h4 : ofInt K (-3939674116150161152217205046138249455403515761600) = -(ofNat K 4 * ofInt K 984918529037540288054301261534562363850878940400) := by
        have hs : (-3939674116150161152217205046138249455403515761600 : Int) = -(4 * 984918529037540288054301261534562363850878940400) := rfl
        rw [hs, ofInt_neg, ofInt_mul]; rfl
      exact h4.symm
    have hT1 : (evalIPoly K c1Poly u / ofInt K c1Den) * (1 - s * s) * ofInt K 984918529037540288054301261534562363850878940400 = ofInt K 50198999410262504247353180 * (evalIPoly K c1Poly u * (ofInt K 49 * (1 - s * s))) := by
      have hf : ofInt K 984918529037540288054301261534562363850878940400 = ofInt K 50198999410262504247353180 * (ofInt K 49 * ofInt K c1Den) := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (evalIPoly K c1Poly u / ofInt K c1Den) * (1 - s * s) * (ofInt K 50198999410262504247353180 * (ofInt K 49 * ofInt K c1Den)) =
          ofInt K 50198999410262504247353180 * (((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) * (ofInt K 49 * (1 - s * s))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
    have hT2 : (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * ofInt K 984918529037540288054301261534562363850878940400 = ofInt K 220007648457626271 * (ofInt K 49 * (s * s) * (evalIPoly K pivotPoly u * evalIPoly K pivotPoly u)) := by
      have hf : ofInt K 984918529037540288054301261534562363850878940400 = ofInt K 220007648457626271 * (ofInt K 49 * (ofInt K pivotDen * ofInt K pivotDen)) := by rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * (ofInt K 220007648457626271 * (ofInt K 49 * (ofInt K pivotDen * ofInt K pivotDen))) =
          ofInt K 220007648457626271 * (ofInt K 49 * (s * s) * (((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hpivd)]
    have hT3 : twoK K * (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K 984918529037540288054301261534562363850878940400 = ofInt K 880030593830505084 * (evalIPoly K poly_gd_r u * evalIPoly K pivotPoly u) := by
      have hf : ofInt K 984918529037540288054301261534562363850878940400 = ofInt K 440015296915252542 * (ofInt K den_gd_r * ofInt K pivotDen) := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      have h2k : ofInt K 880030593830505084 = twoK K * ofInt K 440015296915252542 := by rw [← h2eq, ← ofInt_mul]; rfl
      rw [hf, h2k]
      have ha : twoK K * (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * (ofInt K 440015296915252542 * (ofInt K den_gd_r * ofInt K pivotDen)) =
          twoK K * ofInt K 440015296915252542 * (((evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hrd), div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hT0, hT1, hT2, hT3, ← OrderedField.sub_eq_add_neg]; exact hid
  have htau_eq : tau = twoK K * c1Eval u - r * (h0 * h0) := by
    have hLt : (0 : K) < ofInt K 148851610024206952579614442750320539722054356418000640005548000 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLt)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_tau u
    simp only [evalIPoly_scale, evalIPoly_sub, evalIPoly_mul, evalIPoly_pow, kpow, mul_one] at hid
    dsimp only [tau, c1Eval, r, h0]; conv => rhs; rw [right_distrib_sub]
    have hL : (evalIPoly K poly_gd_tau u / ofInt K den_gd_tau) * ofInt K 148851610024206952579614442750320539722054356418000640005548000 = ofInt K 1 * evalIPoly K poly_gd_tau u := by
      have hf : ofInt K 148851610024206952579614442750320539722054356418000640005548000 = ofInt K den_gd_tau * ofInt K 1 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt htaud), OrderedField.mul_comm]
    have hR1 : twoK K * (evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K 148851610024206952579614442750320539722054356418000640005548000 = ofInt K 743488687668525474715116733865739560466800 * evalIPoly K c1Poly u := by
      have hf : ofInt K 148851610024206952579614442750320539722054356418000640005548000 = ofInt K 371744343834262737357558366932869780233400 * ofInt K c1Den := by rw [← ofInt_mul]; rfl
      have h2k : ofInt K 743488687668525474715116733865739560466800 = twoK K * ofInt K 371744343834262737357558366932869780233400 := by rw [← h2eq, ← ofInt_mul]; rfl
      rw [hf, h2k]
      have ha : twoK K * (evalIPoly K c1Poly u / ofInt K c1Den) * (ofInt K 371744343834262737357558366932869780233400 * ofInt K c1Den) =
          twoK K * ofInt K 371744343834262737357558366932869780233400 * ((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
    have hR2 : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * ofInt K 148851610024206952579614442750320539722054356418000640005548000 = ofInt K 220007648457626271 * (evalIPoly K poly_gd_r u * (evalIPoly K pivotPoly u * evalIPoly K pivotPoly u)) := by
      have hf : ofInt K 148851610024206952579614442750320539722054356418000640005548000 = ofInt K 220007648457626271 * (ofInt K den_gd_r * (ofInt K pivotDen * ofInt K pivotDen)) := by rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * (ofInt K 220007648457626271 * (ofInt K den_gd_r * (ofInt K pivotDen * ofInt K pivotDen))) =
          ofInt K 220007648457626271 * (((evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K den_gd_r) * (((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hrd), div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hR1, hR2]; exact hid
  exact gd_all_h_dom_cubic hq0 hb1 hr_pos hsig_pos htau_pos hr_eq hsig_eq htau_eq

def patchData : HB1PatchData := {
  sLoNum := sLoNum, sLoDen := sLoDen,
  alphaDen := alphaDen, alphaPoly := alphaPoly, betaDen := betaDen, betaPoly := betaPoly,
  P0Den := P0Den, P0Poly := P0Poly, P1Den := P1Den, P1Poly := P1Poly,
  P2Den := P2Den, P2Poly := P2Poly, P3Den := P3Den, P3Poly := P3Poly,
  P4Den := P4Den, P4Poly := P4Poly, P5Den := P5Den, P5Poly := P5Poly,
  den_lam0 := den_lam0, poly_lam0 := poly_lam0, den_lam1 := den_lam1, poly_lam1 := poly_lam1,
  den_lam2 := den_lam2, poly_lam2 := poly_lam2, den_lam3 := den_lam3, poly_lam3 := poly_lam3,
  den_lam5 := den_lam5, poly_lam5 := poly_lam5,
  den_v0 := den_v0, poly_v0 := poly_v0, den_v1 := den_v1, poly_v1 := poly_v1, den_v2 := den_v2, poly_v2 := poly_v2,
  den_cf := den_cf, poly_cf := poly_cf, den_one_minus_cf := den_one_minus_cf, poly_one_minus_cf := poly_one_minus_cf,
  c1Den := c1Den, c1Poly := c1Poly,
  den_P_d1 := den_P_d1, poly_P_d1 := poly_P_d1, den_P_d2 := den_P_d2, poly_P_d2 := poly_P_d2, den_P_d3 := den_P_d3, poly_P_d3 := poly_P_d3,
  den_S_d1 := den_S_d1, poly_S_d1 := poly_S_d1, den_S_d2 := den_S_d2, poly_S_d2 := poly_S_d2,
  den_S_d3 := den_S_d3, poly_S_d3 := poly_S_d3, den_S_d4 := den_S_d4, poly_S_d4 := poly_S_d4,
  L_P := 181700964200838440669539261603798800,
  L_plv := 21353877419722396822566397536857610341307314449857683982225816248989200,
  L_fb := 260548729809316036438637417130,
  L_c1 := 800827840385759626440
}

theorem check_reconstruct : hb1PatchReconstructOk patchData = true := by decide

theorem patch_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {s : K} (hsLo : ofInt K 1 / ofInt K 7 ≤ s) (hsHi : s ≤ ofInt K 1 / ofInt K 3)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1))
    (hhb : ∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
      InnerSpace.smul (-(alphaEval (s - ofInt K 1 / ofInt K 7))) (g (x (k + 1))) +
      InnerSpace.smul (betaEval (s - ofInt K 1 / ofInt K 7)) (x (k + 1) - x k))
    (hgmin : ∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) :
    (1 + c1Eval (s - ofInt K 1 / ofInt K 7) * ofNat K M) * gmin ≤
      twoK K * hb1ContPot
        (evalIPoly K poly_cf (s - ofInt K 1 / ofInt K 7) / ofInt K den_cf)
        (evalIPoly K P0Poly (s - ofInt K 1 / ofInt K 7) / ofInt K P0Den)
        (evalIPoly K P1Poly (s - ofInt K 1 / ofInt K 7) / ofInt K P1Den)
        (evalIPoly K P2Poly (s - ofInt K 1 / ofInt K 7) / ofInt K P2Den)
        (evalIPoly K P3Poly (s - ofInt K 1 / ofInt K 7) / ofInt K P3Den)
        (evalIPoly K P4Poly (s - ofInt K 1 / ofInt K 7) / ofInt K P4Den)
        (evalIPoly K P5Poly (s - ofInt K 1 / ofInt K 7) / ofInt K P5Den)
        f g x f_star 0 := by
  let u : K := s - ofInt K 1 / ofInt K 7
  have hu0 : 0 ≤ u := sub_nonneg.mpr hsLo
  have h17_pos : (0 : K) < ofInt K 1 / ofInt K 7 := div_pos (ofInt_pos (by decide)) (ofInt_pos (by decide))
  have hs0 : 0 < s := lt_of_lt_of_le h17_pos hsLo
  have huB : u ≤ ofInt K 4 / ofInt K 21 := by
    have hsub : ofInt K 1 / ofInt K 3 - ofInt K 1 / ofInt K 7 = ofInt K 4 / ofInt K 21 := by
      have h3 : ofInt K 3 ≠ (0 : K) := ne_of_gt (ofInt_pos (by decide))
      have h7 : ofInt K 7 ≠ (0 : K) := ne_of_gt (ofInt_pos (by decide))
      have h21 : ofInt K 21 ≠ (0 : K) := ne_of_gt (ofInt_pos (by decide))
      apply mul_right_cancel h21
      rw [right_distrib_sub, div_mul_cancel _ h21]
      have f1 : ofInt K 21 = ofInt K 3 * ofInt K 7 := by rw [← ofInt_mul]; rfl
      have f2 : ofInt K 21 = ofInt K 7 * ofInt K 3 := by rw [← ofInt_mul]; rfl
      rw [f1, ← OrderedField.mul_assoc, div_mul_cancel _ h3]
      rw [← f1, f2, ← OrderedField.mul_assoc, div_mul_cancel _ h7]
      rw [← ofInt_mul, ← ofInt_mul, ← ofInt_sub]; rfl
    rw [← hsub]; simp only [u, OrderedField.sub_eq_add_neg]; exact add_le_add hsHi (OrderedField.le_refl _)
  have hs_eq : s = ofInt K patchData.sLoNum / ofInt K patchData.sLoDen + u := by
    change s = ofInt K 1 / ofInt K 7 + (s - ofInt K 1 / ofInt K 7)
    rw [OrderedField.add_comm, sub_add_cancel]
  exact hb1Patch_trajectory_with_lb patchData check_reconstruct hs0 hs_eq
    (pos_lam0 hu0 huB) (pos_lam1 hu0 huB) (pos_lam2 hu0 huB) (pos_lam3 hu0 huB) (pos_lam5 hu0 huB)
    (pos_cf hu0 huB) (pos_one_minus_cf hu0 huB)
    (pos_v0 hu0 huB) (pos_v1 hu0 huB) (pos_v2 hu0 huB)
    (pos_P_d1 hu0 huB) (pos_P_d2 hu0 huB) (pos_P_d3 hu0 huB)
    (pos_S_d1 hu0 huB) (pos_S_d2 hu0 huB) (pos_S_d3 hu0 huB) (pos_S_d4 hu0 huB)
    M hlb hinterp hhb hgmin

end Patch1

namespace Patch2

def sLoNum : Int := 1
def sLoDen : Int := 3
def sHiNum : Int := 7
def sHiDen : Int := 10
def uBNum : Int := 11
def uBDen : Int := 30
def alphaDen : Int := 3619
def alphaPoly : List Int := [5390, -2444]
def betaDen : Int := 29770
def betaPoly : List Int := [2748, -4745]
def pivotDen : Int := 1089889009859089469
def pivotPoly : List Int := [1656166942023130339, -1018274556483366300, 697106024981853993, 1834375839572746]
def P0Den : Int := 12820421856
def P0Poly : List Int := [5126273632, -16566521664, 26200675875]
def P1Den : Int := 28930963570
def P1Poly : List Int := [11056201175, -31828393690, 55452659184]
def P2Den : Int := 9129727494
def P2Poly : List Int := [648119565, -637930558, -2957549400]
def P3Den : Int := 6509285132
def P3Poly : List Int := [3945368336, -6875987041, 11861868028]
def P4Den : Int := 62834080
def P4Poly : List Int := [18497648, -58458848, 33380605]
def P5Den : Int := 806185836
def P5Poly : List Int := [182125494, -175315536, -91560487]

def den_lam0 : Int := 1142758705
def poly_lam0 : List Int := [363058268, -1064902500, 449121145]
def leaves_lam0 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 21780, bs := [65350488240, 30208705740, 5935654949] }
  ]
theorem check_lam0 : bernCoverOk poly_lam0 0 1 11 30 leaves_lam0 = true := by decide
theorem pos_lam0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_lam0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam0 hlo huB

def den_lam1 : Int := 69551026776
def poly_lam1 : List Int := [10563184800, -54905763352, 71225573265]
def leaves_lam1 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 7260, bs := [633791088000, 29827691128, 417251927] }
  ]
theorem check_lam1 : bernCoverOk poly_lam1 0 1 11 30 leaves_lam1 = true := by decide
theorem pos_lam1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_lam1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam1 hlo huB

def den_lam2 : Int := 8874119287383937727070262911729214680
def poly_lam2 : List Int := [11885469353296081607262335730579027972, -8499132744863779103995297872591456880, 10617983634693509404496634930947828385]
def leaves_lam2 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 7260, bs := [713128161197764896435740143834741678320, 619637701004263326291791867236235652640, 611798975463956065344116445747375442599] }
  ]
theorem check_lam2 : bernCoverOk poly_lam2 0 1 11 30 leaves_lam2 = true := by decide
theorem pos_lam2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_lam2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam2 hlo huB

def den_lam3 : Int := 72587223654
def poly_lam3 : List Int := [12609457641, 849060486, -31050863206]
def leaves_lam3 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 4950, bs := [515841448950, 522209402595, 357797608607] }
  ]
theorem check_lam3 : bernCoverOk poly_lam3 0 1 11 30 leaves_lam3 = true := by decide
theorem pos_lam3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_lam3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam3 hlo huB

def den_lam5 : Int := 24567801478
def poly_lam5 : List Int := [4071532685, -13658217122, 12200649250]
def leaves_lam5 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 990, bs := [33312540150, 12825214467, 5758602959] }
  ]
theorem check_lam5 : bernCoverOk poly_lam5 0 1 11 30 leaves_lam5 = true := by decide
theorem pos_lam5 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_lam5 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam5 hlo huB

def den_cf : Int := 8068801139979469175175147720
def poly_cf : List Int := [808584653958374348655012, 3336458713524610119582782720, -9098969361175525114426837995]
def leaves_cf : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 7260, bs := [48515079237502460919300720, 36749560928008213776329910640, 52253929963022502030694067] }
  ]
theorem check_cf : bernCoverOk poly_cf 0 1 11 30 leaves_cf = true := by decide
theorem pos_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_cf hlo huB

def den_one_minus_cf : Int := 8068801139979469175175147720
def poly_one_minus_cf : List Int := [8067992555325510800826492708, -3336458713524610119582782720, 9098969361175525114426837995]
def leaves_one_minus_cf : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 7260, bs := [484079553319530648049589562480, 447378507470759936734178952560, 484075814468805128008478169133] }
  ]
theorem check_one_minus_cf : bernCoverOk poly_one_minus_cf 0 1 11 30 leaves_one_minus_cf = true := by decide
theorem pos_one_minus_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_one_minus_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_one_minus_cf hlo huB

def den_v0 : Int := 58257864508
def poly_v0 : List Int := [9130181875, 22130704112, -51787745272]
def leaves_v0 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 27225, bs := [2054290921875, 2967182466495, 2313494716637] }
  ]
theorem check_v0 : bernCoverOk poly_v0 0 1 11 30 leaves_v0 = true := by decide
theorem pos_v0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_v0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v0 hlo huB

def den_v1 : Int := 1517668359
def poly_v1 : List Int := [823540970, -1026639276, 1416531456]
def leaves_v1 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 3025, bs := [20588524250, 15883094235, 15938783836] }
  ]
theorem check_v1 : bernCoverOk poly_v1 0 1 11 30 leaves_v1 = true := by decide
theorem pos_v1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_v1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v1 hlo huB

def den_v2 : Int := 33638921722
def poly_v2 : List Int := [17558058642, -30070486488, 27576808035]
def leaves_v2 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 7260, bs := [1053483518520, 722708167152, 614385733933] }
  ]
theorem check_v2 : bernCoverOk poly_v2 0 1 11 30 leaves_v2 = true := by decide
theorem pos_v2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_v2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v2 hlo huB

def den_P_d1 : Int := 12820421856
def poly_P_d1 : List Int := [5126273632, -16566521664, 26200675875]
def leaves_P_d1 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 7260, bs := [307576417920, 125344679616, 154465060037] }
  ]
theorem check_P_d1 : bernCoverOk poly_P_d1 0 1 11 30 leaves_P_d1 = true := by decide
theorem pos_P_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_P_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d1 hlo huB

def den_P_d2 : Int := 17462298877701260941948091255584080835200
def poly_P_d2 : List Int := [1681814665913991936692660946182442831200, -6369108115646131876139303228130068197600, 11473209053401156594973469647089936774000, -5172390368312823468957885170622744312915, 879137605372734728278126878996835324212]
def leaves_P_d2 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 7906140000, bs := [908179919593555645814036910938519128848000000, 592909067869072117945141401146080753066800000, 416464045690742584875424874083430612251000000, 344422595157445206418972603940074342998150675, 350943427488232948494349901995779359226994628] }
  ]
theorem check_P_d2 : bernCoverOk poly_P_d2 0 1 11 30 leaves_P_d2 = true := by decide
theorem pos_P_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_P_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d2 hlo huB

def den_P_d3 : Int := 107240538218080829102425239822011428703311684167517144660598809956096031356518400
def poly_P_d3 : List Int := [2488143468677917666819690121946785744091554262296220392290204772295915958272, 13601120880590923460036399687816117774786503895518762061437352613710855711066112, -91985346401611199136712311878344874019174815724784423450963899558170905101003520, 286335748863857245197997683123095596501491933659698349694631744097868006559028864, -474316759128576830185149180029750072980878049347090265043663017484155628870413952, 410481263369646872233713661058381369126243944452168067196511410379908733683343936, -153724465687678453941405089040795521845409996467959291215620683035391999156909393]
def leaves_P_d3 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 430489323000000, bs := [604618862888733993037184699633068935814247685737981555326519759667907577860096000000, 202581263939663947374577720063702417891393830534191598167671206073274114887191859200000, 204213824553729969036358840156736631233210664734064740503816519149184090886537955840000, 177003097487094095989721257285313816485833343950833735113362142114815878104428724012800, 153560446113733757831190300859700664803569751440159937135822353317877067823559888386560, 137788496977838180775995615439041414102384915877833262617401624914855935861519600599360, 124284413652673608510627678461146560366493407605457577526024823839891883212044292596269] }
  ]
theorem check_P_d3 : bernCoverOk poly_P_d3 0 1 11 30 leaves_P_d3 = true := by decide
theorem pos_P_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_P_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d3 hlo huB

def den_S_d1 : Int := 64855671521802309714064450207294993861835476211664000
def poly_S_d1 : List Int := [26117726906061441641610017985109919505841804101139488, -80051444813677000067537785484477466785100801925797152, 137031813186552490957373482022641937004827772530986152, 42347092507890132641421796795887414164049853097503480, 59560704650982936816180035571342992265553120765291740, 10667853906484551300630967787915097399390525638906550, -4409652116191854565913937544434553277080176380032875]
def leaves_S_d1 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 5739857640000, bs := [84621435175639070918816458271756139198927445287691941120000, 68771249102531024905443976745829600775477486506384105024000, 56900466884360463229473621137840584202647726239376106782080, 49347272401895396490179785917001046369952266613504609185520, 46682390409715846267617050059402952900174533286572844723024, 49747265837091472755320575225645200690506591970565538664810, 59657523232358700357154748111304291468630254135539443613065] }
  ]
theorem check_S_d1 : bernCoverOk poly_S_d1 0 1 11 30 leaves_S_d1 = true := by decide
theorem pos_S_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_S_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d1 hlo huB

def den_S_d2 : Int := 29660782165122036361555565732103142049772234483712580092293036795592541294982426304549828700297188221055798181809920000
def poly_S_d2 : List Int := [5670144792771593593588721979115018860740813670874055364928104251963517323009100648350670399498979405036252972073472, -32443663322638965694116244609559178262403050342032924361834250211488894121466462356658399750200217483741833411164928, -494116108195706204715729771008081453720429157690514395673926992784015730682021345886742419784020980763802566404749472, 6173665517781504964149464657895063846352756821181994505222150363968490967342918813428775028502888387557944883563513440, -21091472877369887113623453078849649751128539701639004587117247882576876597900931553100847388561021926008649142473385600, 28811176185301407453315566217587193813044373004744302637777034758498384155561257374440487914738746505432669570062399520, -27968470483652232438786173638319002677306407249035887663587742830372786399311300839651714380947437280912557638702607720, 36148903693527982048643491728580220833164832927760943940717528874328234340510542995082647845167011077878446503613639550, -19087368546124937036777382534504351253768611427436669454908353397139421567576411200315281911597921648832078930030149575, 12478793585008588060565733964325814325516245586628954051621490132288170818669551324988336999110656750300696003568079500, -5467727634468655283044591877991869796720966330594441004377947611837793897366658106340571138942069350489264400572790000]
def leaves_S_d2 : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 5294347109556120000000, bs := [1157389955100537684323329930376957649854414886498812181089124639910793155972617624341338841945731676155999956659637104640000000, 914568601328578609482286309221172936067285496518900961995412377627925676809914033479164714855333168420682578677114317516800000, 370415480134550062757402044513819828543289589013006443843912478065654044448086545041419590483847305776367843598319112389120000, 42610966180984579907502196213373115990644881707702411881017915693828131971740930290546541296326788184952103744702781741280000, 78275128853327676014738652445382320710041552603526651961141313483728152141641913846249231818718009185900552923773211774080000, 408636690120570411210054304666092870287462550534550106683935917071095432949289709065859085943080718011128455326698865907984000, 837638180344562712996662592750235201684321750884600343284592348550739134709696116855643479858906851117468065728609261039569440, 1119267059528765006907852667663687336104425723050672190297869300292722271904040279585679338653214727348216587987279689694603095, 1050115333235987244296375220405482313515317709775353254200173373967815849840683571698676361788131640593546705725355021602223078, 605897087127405032673322602317666809432773811356626107900380598062981630615299259657388124468178411620818610101274345370389100, 134370618309988129665761761374778419269778242027178760152248035735154075940310444481213398221786450477883347690102692879900970] }
  ]
theorem check_S_d2 : bernCoverOk poly_S_d2 0 1 11 30 leaves_S_d2 = true := by decide
theorem pos_S_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_S_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d2 hlo huB

def den_S_d3 : Int := 123409409724096321443196565601974062291898764066385744058565084246407827456582727520149112757041610752771085184633616049020020201983813768979063180609582990265408606365262551050791728306386532014529669246597361425736537292800000
def poly_S_d3 : List Int := [826688633259423537362293396710007491963369026422004759038171246223231215479970735202233380846301192759125816308946845750923723746280078733860424127160688203362697447722037137319278729607766970238344097167939065367674880, 2083204333122308283068101472454911225012078042275462528950292022377208065884283633919441560592785602222288653766091986142433482339675021335298603467287725285338292220270678984579636606898296282765929398397626400070867755008, -42325168299386353243832958424749459638283366083490611765054171485084551686381920204828855705761771231366408758316158549384915560134014839843362866718848354248301874432313855413296154636773616796261635194633714888585271905280, 422116033944713000521017613476237982783461028230319505179406240863469162689326571123310095915986085239034854971975733860893655350135752325041927044944931436037682354960966259810482245237587902801503302601293280708144429649920, -2622484613306740693259144209718153275755232380715281956529978730523744223995332428505853686993546718567851895130812357729140257291611710249756180556932195944718902525918112080143519915783127419122368691646387026804525385786240, 10378566927122140331099478329445667152151586808312726849373173228155855951857914540745018199022301127662260178281481011570473988371279864685646879758834070992253210526051397145835037850386790156930830662177668342885210210155904, -25377101845868541668644134881241333360145870509961628249505853497489458973414906708958631595588473948848390587741164430579655322755459302061756674270239496205811378061977877798198066640650121429083235390662627241526563190310784, 38351871867923124388568930191669001632790117679486686779435324168890597049214925573910778279140084254695973848967362087506032025599543536743974405653781779051539062653915772787644715814861681193134944371688242365782211804057952, -44096296450499292914299457726608372745371756825249668258817771193202329302635039145301400499149401804850767956207520311400257125576426899484973462833098565838173761368714001590969210457113035040900936001218271059236652387601400, 54475665205866692464682149975081147620465508512472685525295835626281008743923655060393680560591280544571676302201963036955050559147125428305085131210067554577986133503448741984623846989285220567170089525313750173511795334030400, -49138297939571766650838858362686496076552918642610625955966677201718633173381946272654770200753320157003957840986927020469565313929221252584549917386182081557343063657553773171816982270849659369806705379530074643552254406196080, 28800467440835871953168940362778416139975778265823656582942310347188826798749930485169411474166393815078625092128734203743263914167911950774285554174420714480030960792001851301731086144722117903439669866852943808519973117756080, -33220422928447498950359130596475327631976380755097153720375759827636384020832062444584696492206487371663962309324989606171852879243097429621778439039858669147468557195896857056875601608343667098399568736949162900965350713221160, 4623831177078905384142834800988817109041797068372009136211696854996027199251644996256194738381969265243933576768355077755209640174168344663471885272583009159118673976393695231873918428005137309423889681716084673102580095540350, -9907735373163300737082572108864628260187213502757580798251319385924153037357586446466532249779045224447966497801838193560588671442797157892667434113569273903843645379402777235942747999315036361942884272751989255500989182056125]
def leaves_S_d3 : List BernLeaf := [
    { A := 0, B := 11, L := 60, S := 8186764987595269826150400000000000, bs := [17822010597215214100572784345010609136422885030736650159244453062393591344094740296687995757384954104261519149104900081870393632825647028647324649700443188108554702592441735925089300777116279974580545146556027818061565549084672000000000000, 605933956027327748587952310109726778670852288178490185814418373527104924014774145172971830340993304705421800791666175506916686660441489398023204266308833910140572717441062830631878691629216863674806232955168354302859600264775598080000000000, 857026500552707321463509669130530706902455241749055372454489586824566363398228399060200502589366037417194363261449007278825465810960781987306166479672921474274560267689955244692226202462832563706315914083745591406651222860958269440000000000, 925152410379199143234192115108983960104793868454788942644901046420368088906912915665482075923387571597471837405953838582771769821574828096228632715782720409845639264438601474102502646413503940512968304228519086579684292258317729792000000000, 900558771674588229722185540929595102995519305929473447281051756071562257284862911830594352154504456490178561179693616545414799975908268127335996586194751255126893987794290127602287762620988276480794299449477595777166131655267214950400000000, 832834017786285952225436374392589145707135130542466497524101975628568619773155462310601344713495236805864143976529987453535224267011870672358810925845534938509405639218473628289606017765917423194875413732963596189686812073772981157888000000, 747137442719373496946967771592361273186718650545584178446199525639223684641159153230562769242956770894749186789765833249938090011511800253987123053133771699698940217300865039900604954458560800876014132319011342209027399877008145173708800000, 655188243346310110919320247226331051571945033156715456600791825664028183748012033986648399631797872899961196075987373002946563348710613101585744259700426581090209219431337747164102686581973114421917597772123715464699054783064864050339840000, 562287122002780625744774868775939979581873051094616270225549585571132107208957727140972732330462737247725686224491389623025078805225279108962845683545352466274186726740758087148191550875759217384275764222885665507508987730389526563205120000, 471376724656020638029199422170888333183385459607349531408122247470523464999101142855670697650575224257446213768425761645233658232197824834165371963881566697499009747434724111623626164813924885393919864107669482981056138575326305956331520000, 384972291971382417894991709767100115849279930062248033162262762064832790047703479462134009787107748283222880649592943449654668669815579592717770674083354032908164304620967790515973885599683665112192586468183246400908058926042554303229644800, 305678879928892280891611252230482819381014136905026385269739216812863696153709712757830317910392463286716284146212326064067600328412083590493319444952409262375775407184483872335067071161427510574125754236197473800696273564168781145310746880, 235926449192798205304625468318709731614964639546172932276617433156818075535374705335453402141002909297161153996926936464393272696323564742842505040659728333904211409133498454766190007152146628893784573063341207767232517276748749378999618176, 177461716884921738631953100521620286510068681096007592186901888325454258892469731764193494432700364275798880992131730882970340524999103446925349156158435216468902252986621775375165020497374253177242659826715090580418721927194253403550909924, 130973268579228631161293848126368167250429383087785587079342122537585314611008738745676063427489686220013926809133571225200953295627614164514901290008012540581904690206488315051175537174815145658565556875870473320434018859314627760472258743] },
    { A := 11, B := 22, L := 60, S := 8186764987595269826150400000000000, bs := [130973268579228631161293848126368167250429383087785587079342122537585314611008738745676063427489686220013926809133571225200953295627614164514901290008012540581904690206488315051175537174815145658565556875870473320434018859314627760472258743, 84484820273535523690634595731116047990790085079563581971782356749716370329547745727158632422279008164228972626135411567431566066256124882104453423857589864694907127426354854727186053852256038139888453925025856060449315791435002117393607562, 49972655970025775421988458737701254576407447513284911846378370005342298409530733261383678120160197074021337264934297833315723778837607613200713576058037630356221158012964613470232073861910198819076161259962738727293705005230246806685013452, 28125361242665136643055136433277470191384591922204798781879702523276167236971648049976669163138110946775482402837091928255575914560976819576731245168838468077903533428952072169497023181482389930194221230232472401146317844509696369854113032, 18573390117563560431315284902312627244990518262513768931780957512385782884127108926998310881461187816018940604062561430716766684354981027618583733355833669908637814080975955037525426840848902835300101657837116962463485133480225490661528304, 19514177067545836231460150091737010474265299636441383141128208375091988314222667014883330148677287855558725154901356008874094495515184411128869019215453829997299589753359333053045966701686061160426710084208550199165739580775757634543992736, 27470509227940950534007408300839113061588673003405859486490891311207101728698800855047724208799025723321621142707666945626324899847765184601365706010353262875268677088217040141531483468782454154574393758553610881101833516561504179644283584, 37558656651004612589092175662038956400792505018589558964906344146520670686915965635712812539623377980183347555232658872517010627593259664234080399256916240729021387117373494717333680616193703287089131433114319664273037056782982270351338624, 44480362582989777254728341784202799281108969356314338240423957522708572379715538942253689855100890737087365682242596403572154165158390444268228452750383906321169553286332601882903525049481650268718120965693708834011372054005342843149854464, 44220409633265523641691075972863833350659505948323853568112276948209459875532887545857360215184812258320716374438457946472048301890923696558904685966433975071691215133247120156223157058655729146355827028544437996055739718940474671522933248, 36066459131273224489804155390540316893853184736540919662225262268167288383299143609475604984038780830914818709247498723450529345803536181709913340742750638824268648805793217509234907615683152405490287813054205899494672205127945297693084672, 23982236907629569481376689383591505312768787688040313176063159984103958916104542209095593327341905863712019049609188478949816945283207146636795333989560760755688882072740239619458412308744386713521158691551420862886776579568800470044018688, 15427671832680437196150829633465360245259889803256033595553118173014139735335636605396873109476411364302989932265535659580845296841116721934075693717922592166018901942469398032547207158016369432921890542151196896506168710670949044780658688, 14229379874521497074639746772208530991298896940363489735160709272660030670930512819659699688751166998820730921805203987314917255089645143349330386071371987637899712547602158382524270472693664823177643353954798788412189041771118899443376128, 1746134428182878294826969904235360247084068345623360837564216734231229766713779926861166601209243341416441204085735784340754942977720454875680533864086191337812085040821893814901480196382679547331163793070103693264832373177889453384318976] }
  ]
theorem check_S_d3 : bernCoverOk poly_S_d3 0 1 11 30 leaves_S_d3 = true := by decide
theorem pos_S_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_S_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d3 hlo huB

def den_S_d4 : Int := 3096026780192984305786217268376276762509824256276599832727165010250724070556537009346242224986689791696192036065564528078262350250051242337349194530871804324722890766157018259101694752399459751692848220354269089527131371324462177403664166070182733417317494277784808732442624000000
def poly_S_d4 : List Int := [470993452716487450799320010968609849236653848726661062039324517982114288619023307870060542828950996882916456511025139585642380842620724091661726680230559017939926110380355077118655175799154840002165090674606135332225269591944013692367052664051588116488884500809318400, 1510774165185757753833428973186144752088933760810066450608785360178104057944634321652203491265607284096984983792528764320071080739758544330571462069604581021184438924459326141595436851945107277830878767352071828972262544578096810967233009519892834027406946515936189972480, 741418103393632192392286972106886976677721135893281545346377771240715129138655680582887957794838998092737754782665508682296041309616259625986957211671579867879277250964487880283388213330493414105192455534331283928066489360278517871470215181113630065010508223704336142209024, -28511887928135911223417979083845223054555371089106821180453405120920313958395403882056692265071883800899968192107548379233842274426579283940723377203022377292969616927312772144530535520489948773490342706727292200785776896046952250659436211376913703285457875087488441286651904, 479984636065713101547824648693124522324940814633264917079876402076972189538569513947338758401205325563105559523443119634575425251490563261884995641564089675974813773012432120301159370323104705099836420795371964293804855531976863096707786764039499488611328134910522023718139904, -4705477398535155806104976234207283793729760781623570455587682892118907291240429527356238414040109220283729261011498169597595638735617331000026339534038843589110032595617003426200201146306014490108633952173730649854868410388846225257346062006886072097119049296232402599709049856, 29673259617972018421560058370682405454436550119876559869740523023921574966826129514081940248107618562178713264875698811389617107846962237025051787621011087049967313789453517047095276123549032579416669004403872048562197324329617071449505429555897914408560003177524256626085720320, -125677834505166945950710523956398284761490735690282843408884466992619306481798085360522226233513975846667302468177157862850162428705575198159194310767959741370901626199164549699934356787940491349088279982919573708006061424707310175938698447891983809230445369455760521622708554752, 364589408101176273895984419486922940292971277132057895703321364501657258280506890181359029766599562072593332263653977290834163234239287350313785343467261101828813739630814595500788077406965472242499732619564451674207307315737605899451833118511778815689123265465741546863728218064, -737097924895047832411848852241484158288644937556396031662384884557610762452834388997865681592303601941256984131342610570898765712689269805247661724790898211659527512473805701207435338411235575089570199411705917298359843024962972960234046243128796420836369516734181875190522118000, 1094671106202690634641754897343831986045375857964185638389724293516107862347635154351774619981330949448967080803739981757593268763272907862999862975164753799400141640549819663610897555286758880183009264805750262729566537290332638483463773027608109332338701009845026994023115054820, -1366773006097399043225671034684224899789093860843812389865205454947692056251905607582163985135720584046081799552238769194676943148323338566630495707706827154452541059952707157499256092499630091661997064619024771049443055031659185813177103224378082421044838098638379015423905410480, 1599285604536739783039092769420400193714297839686901587987242644609756836100115404439922720631634724552317237390632331745760321964926474140927373353434608305241030030216149712158450599337325000363396358149644618341694045312549577091079385856846238397845166644388845944686628059880, -1540326736059838567392476557141911259885622777409247535487484350836278610998564945538257641972983306450869835702069438260394024850928519865285426751504152200279094345243516480520382953061422752009072480032962825843097701182150033188654721666443847360189132488086899231246433718200, 1128502021612270711341484205597204596176149989963447013583078462310701294067158334527040518739035408663473231112073402199836794741541818724587917129301531685677733391465507504602493002611568944927996066204922076970873289947549217440261133733744545474106316547345053793548643892025, -897530326462102014886415248150043823379839472324249562193059234886950851458599216504400824313511101431072719948569256424815687503085614151252239778163185303354461659550596201840999854678304285394874382682395450813128434424899615340760675972285374048454439260324744593319599154250, 591374893333742028834674251240641094070082228684223786210365745920814929541609068491918574210086549828811473413587973105217231809943224414837470829310065145782055467916481987475285751973961679850152508584208425784539321109429694668065714446893670953400301301257581223597415797775, -140177053613247255754316657169690166354066990702510181536811422551773022710355149650979576999476355849514753354832417648284986225520643584205958746333443837214260181655476271319082493158145564003707438715755595590500262906989961513883034014929812601373030873765651026362814250250, 164673785617229540467396367675963319378212542525778884222670586678270272537114459951771149349364217831886350126583156353814943855488795133820848950275195867089666931075591319686858260007945311274716190412697509612860738985098751008606304054390953169042808149857013638764761216250]
def leaves_S_d4 : List BernLeaf := [
    { A := 0, B := 11, L := 60, S := 880269657890759945533161839001600000000000000, bs := [74569678308959535718264965450238621288128924703955786382847252655564970019092506160074248239313581633794990821535966861927584481057562416588306580044806327198000327244828608484912446915412272253173085690258854378965009874236876905048623678521634229701354389099620161579898634240000000000000000, 2510786170204362095566700133387991511917631441500271623121163697025231911739217277439481996105741070200592549662494305617359614449523218218158529742704489579900510446677276953036158999916671232902891654543112854590681135810168739682556115882805852644619945023948510066667261893017600000000000000, 30734074157521148333048984467774971026200562516346374413185537349986211838944439978881434964438584214468642733131114014129583029744150917137414064686352527054564858398800801068919277942319919856622893488971191746999311901503224696107563746284847324384296385552469173292006298634682368000000000000, 50655962758511243160451095021589900759396602688713593005363698044729421200634725807676121406587910101147610696121711970255476440264406142576340747528211414827587300495728926668201037097249048600349078883262019026906461964391393333419151898017336301577324367041491879856497456494254489600000000000, 56243547971066364259662404349731565228435558515262064880962476874210819029754882560741221062039494301960094158204276372935895240386466188317904353156463214115813955063376846184004322298951688005565633706353717800782317624088462626881121847412344547783886391249126511159146105316629807104000000000, 51510940130304790981027078943235212406002270628713107198062245359372564505734632718015582163183585673507496443896951287766288313166836903474390877968103597592642318622531674671953165873967468544420834844616394189950737914176944051760883418651680705535226772553358834532429690855183351808000000000, 42119966065003656953107286785251751490340238678222192868159976490530400773237488775784055324440860478625660274225381271699163741692288573000884453436649820906830384634770322910382701949670296913839959915275804416394825673675635388203873353832964237421549552101705916408165833646980202496000000000, 32237600032388067748039527385920089300556186675637600859535859628705428519278290186735213427859543728179751663032208098941840207815064473193905014420734382650523172082897592906167612084624106717936077205217350646444030572134116340126861379716206527493982830986455592438281009089132279889920000000, 23981145348632692976546232191552178450586432021451952971924173597058379600648050279225073997865189272965723046345988828679732118814446023498639857556368721542005719933075627732776790760196482274476568100198040209156576987146603697966157112073614727476837009920727384436402627548829863968768000000, 17904132012283128008173767005704334512006150125351245590187500930023310905750222738038684732936786545282394135003833155380501260506388927183029428432467774501116034027780800986510178875364057815012040028480668654153376303341042887498665635313780105839552997261838227409694766077671422205952000000, 13706132411304655857337516220629033485971314507977871187175871809170777552264980687188192730053393819840220570003347012329198838687387400465193818383399023264868036214364034908876761810249003747654109837723412625728757545779652910032646709234338820531276043446556410222103276202352563968614400000, 10804651020081488821348528602810813287989002037169026048147198065538920508596529884567258120577808274954695870888694490054264449046393929910995326277731623201809756761272936968264399101967007859595741541734384513511388599786660986525234479061187707158935897081532745120389816313100466195246080000, 8669529408201372003836206350151862421283505412382167603049646324339720830059890879979025039702443978851906721404654914364708538853797856252455748200020287876447603777501757899202695553220004728680041246000978896831065311810251869985718172851383814896700815213769470914224887793493590844462592000, 6950872186132185142866799501738336539166492813614804065008444570412024437896952926535779296576950105586291514496814051974457953944479919301713521367866022235337443456447981074494825361446347745386891177801392661264634027644976649397325685609458360909483530574307502207089845305690747440090432000, 5477070442470179197782180115127402761470320937524703260354590853687705647686904235695618898396503435090853763914524595454769934597203482711674006472405369370715441421514475094257197628844509784601384950784425876304417912424367041842515912943236965860374198841485634166455355152106383907895388640, 4196621070634730442278765227009987842876396905454786148400490566395444411929246709145743960118327674736239497962416271060467441904101952391027849556096355686214159669168934808109535247602089316201616458624765741566535181410931734680758859378828774748394263350698496216544660531866985299062806300, 3113830395036905703209282949393086092278117528249439271422509195873779876404517908654364583476132153706039272566798813797142351985488880612819504789494333971571005219425116721092450079204157112928800711698021212192221968014913192995869526804193943249317636972367144939858237267745892288001462248, 2242525784338458817870995786004056834598256697100484943461149562717150836041313503173675039038687709965382117023756633161469636195861725508991302034664565244196680451383679121275981583868250968450826395875607671071697176597418939775216527421967977433687744509560819013995728022932411576498551298, 1582809743549876150023621271784677641357982087596476865659332844642471028971584525709068210972055584116750368740489842960770374829814967879426434016213672364624345792707775926126196037512907399188554054335800388677194761365217552501050830102179878754861132363156489826363881105157753398626588651] },
    { A := 11, B := 22, L := 60, S := 880269657890759945533161839001600000000000000, bs := [1582809743549876150023621271784677641357982087596476865659332844642471028971584525709068210972055584116750368740489842960770374829814967879426434016213672364624345792707775926126196037512907399188554054335800388677194761365217552501050830102179878754861132363156489826363881105157753398626588651, 923093702761293482176246757565298448117707478092468787857516126567791221901855548244461382905423458268118620457223052760071113463768210249861565997762779485052011134031872730976410491157563829926281712795993106282692346133016165226885132782391780076034520216752160638732034187383095220754626004, 474966231882575031819784892515569319317019090233406960215242323575060648125601998795937271209603650311512279433731652994345306521301850094560032715690762453281666584721503940493307893782782835879711345538792082614212307086107643899206737525041548534011188386749828189330849596647259576513611660, 238529835924207162713953211577267826477084599607845083875432613381193045774774910368888760050657400849413683077215757470914034297010368213405026894604244129846472572439823472142954521307100933469703495742472588143988598431260566000266613200158185582147683274026463865567075640681456699976060820, 200162156245408765080924280906589787717465466201068247083426530825577096184680680021907347191936353121658476905991184307744486025585268074220604121651209218402047573412480872787443465350053361870090563892169780926270224220904563507198085345164188056613672877266771764654566271758800357499809072, 309270062652176771623246337368202498325133638444388540525262991736651717949278325735997588756311446861250449290830485753012973587728192621814670017552457881175630801903215165051493850200705784833974989590932166430353517247926319483345582517593693164435556458122739308322219890820245352634915232, 478086224334380732271461251119053730075117570467766099204065102519016199164751553050031806692054819037397255189550342083916778715973398401520887015251931128295957253624202412447110637319722976282773056386943844982781844032130281081713516047704428741566641473910983535407922738957352131782482368, 609542651390524287904659914149702725599958739729423258575008055848623106543329963977619018601890525779695985186399992990872681209135288925762875567168040988024555771956306000323402154781863463227318220513234287605338177205654332640780702081620420673814594525734526714927222973774413685006207680, 639166502820789150766841175816275848982470270131548391769119703527439263032714833953287675508027894294259179092561229827234745026941441448262075535363430614062241497091717288812282470425370660248551986232413754192544070356306908770850199315600873392159036466363745738258299606319142998770789120, 564729787543646300980272750168248531220567817250539184804981873024586805359756590860883294876062034146588493053126592987656817071456548129463312859667532433450141573012847224761661453020621896633637128915579457310130136766908907519698425930678559690014334975382828840831162186945885197672157184, 441276703314415337314702998593185120908448406828401092778553705625321435063588218398577631569856955405574617703686403135611443512170689139678010476137910313716221895730247320851219267057892331529124612883153342854321621402688192965052501981415757305625189270789083209351376423870162076356455424, 339233690127436919118801262737675597205777588033926775753040469620347017477206038501365969421829076370966695506467319136090190503952555628830464174718580935113187271165286108081672964789335651240026194836482861291721751829137814426309932441875903327410044629271130597068125866480535643335033856, 290707733605932744874152869056991041084303065513623296177512638086241223035956044741510135368822446359605271856324454093128805080421372545941046575779426221075176096559498292283996840760942777811263917861460590802750026638931030101114326632356595942578092862851411436771905344393692164836372480, 266874215802707088278674746186303210054798396128489962720289333820754815170619268649825302433399476748059664762554062771101940266592951087571768006687530740552928246322148614969073204122584218213888268009013719845157936835995940822518756895510191961842393831397620573671333358705839911728537600, 216751334101986153440116324610632201519183825966327354991646565199528452634897744836190663013668851829254949068952869782095705778870885394680726100625554042333737735924478518210763859883727512997899250269263109242846385069173081048739567261596406967258392645361199529708158439833182695798325248, 141793462034795004220180689441336496576625906411064887481739105528275782546709823925312595080426593117721452634756397277508798982170735448064350058989171014939764882475042882822874433269038279456236908630395115387383810191803434953741655544286715734076737930615343170059632106848561549638483968, 103911740369547792989314669907426341616619049474212425538341267855689383449060156117301086093113053542792898145845714013599611129284422856552106356019540988272577753616312520069509857834900300184691253089335637430519599872790559739309142037021348726015901692455356013845604529841667409084874752, 80850638220137251591384793974039450511534600914370476033858554790290456551748056068094413449168431576766842965716296707125395560754551474646501212383389432147852685480429167995145105591348391932804515397971804890908280066893365965315204402972366042357638726384461515536164601249357405061120000, 9707991909766209143704269203895261326063744122016503911849672082718223345888753143616428095353877844542322385559773118895532041663610374407723400500972971148406854309732597847125916305029668081122641563657452558134535344633618469324508497478919246597953577657866016055652548875973657036062720] }
  ]
theorem check_S_d4 : bernCoverOk poly_S_d4 0 1 11 30 leaves_S_d4 = true := by decide
theorem pos_S_d4 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_S_d4 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d4 hlo huB

def den_branch1_margin : Int := 6692001434567391024481787380314
def poly_branch1_margin : List Int := [4034718632789507482180732272196, -11268070214152502033366188596174, 11883338385624180463030379399751, -8222641022464203129955931181852, 11566576509968660840507098750590]
def leaves_branch1_margin : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 131769000, bs := [36312467695105567339626590449764000, 27016309768429753162099484857920450, 20116625082854815377950172445026685, 14701385704972432790014374510828954, 11740188664512630460748528275155597] }
  ]
theorem check_branch1_margin : bernCoverOk poly_branch1_margin 0 1 11 30 leaves_branch1_margin = true := by decide
theorem pos_branch1_margin {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_branch1_margin u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_branch1_margin hlo huB

def den_gd_r : Int := 9809001088731805221
def poly_gd_r : List Int := [20750558041791692182, 4758786073001757840, -632079848883951954, -9960000965239199992, 12569920959748244826, 33018765112309428]
def leaves_gd_r : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 108709425000, bs := [14006626678209392222850000, 14242186588822979235930000, 14472010374807944385027450, 14662956132952454232168970, 14812554662173287681464091, 14949157177547505494263278] }
  ]
theorem check_gd_r : bernCoverOk poly_gd_r 0 1 11 30 leaves_gd_r = true := by decide
theorem pos_gd_r {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_gd_r u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_r hlo huB

def den_gd_sig : Int := 7949147800169833178378165381281257663747471108076719832963516595754
def poly_gd_sig : List Int := [11201020531510822103775099579481926397772025659698200242156179198, 337583062558115711221550201903037564994766336768062725773621625810, 1538788910380103004728710887753883554721343039023775739159215911047, -19655792255968216263170924748986709092307796414270940000284690446156, 42695071643374203535014664816074820669175575146501652296816385011336, -21973496609376300386105054278081295356280323761082280853395747257548, 9715308356409593503082717237191129389117439946464924052081939626134, 51389595972983471139170797189198011648243412812995436175858645800, 67554443936622630065038280390935514636186190678660072137886072]
def leaves_gd_sig : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 6077074276350000000, bs := [317548932068331806642024073078312613376836927452443976865127680263300000000, 756195923979783408910525866676072049391911436290445481167227280300168750000, 1404310556316726532697723429869328884293428766315558457962375146228310375000, 1771357963591154380885857371891183559296482473264133760868466472100844200000, 1679352552280381013335243155760812240324865910732487589142240798446374738000, 1189131884109610877020050158772232011793899263050941854060110377027838295250, 550535089038937969325073401915615451465081968475919194352641775943035097575, 176648077975849289178864570982571844405925745168744794202154840912164790150, 642278450951992797498794508464473080238053210232014507383430906349243013952] }
  ]
theorem check_gd_sig : bernCoverOk poly_gd_sig 0 1 11 30 leaves_gd_sig = true := by decide
theorem pos_gd_sig {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_gd_sig u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_sig hlo huB

def den_gd_tau : Int := 1443948137525109779521386498279036240669080783039810596508287248043962806067498585771
def poly_gd_tau : List Int := [618900025503071519651021727813016901125880418742049576532710124336863421785118617, 179753162197069775343415766080490026062070398262675388445054876046498812784155963024, -1408721287692789293530573530859348679954826390488272309615573819241094240059299746684, 4783291209286534162516603964995976293220948566553790935043955261799240369453834092496, -8580138379105697116579937579840627287416662248242107160478541611447525359258032131788, 8971022719252565358632738295811012279197489167432414704779028622772540610412262650580, -6906859427442356672541978995528450794220647375470682513374786638610939362108036381774, 2783757032361262759219993687907829597880592486840155774435671052197218167315224411072, -742233338243344157868547147123361737089012996496401169921735844137928399875786221102, -5952970547300990806184432453786363537858922801231049406893559047833886537710472196, -15706715904529363544035597037105707701046876177033623688683361128656264057739144, -13768915534790237488762898337607777510715286172466460576686125409788900465968]
def leaves_gd_tau : List BernLeaf := [
    { A := 0, B := 11, L := 30, S := 35098685078976956250000000, bs := [76136307512355979508069129178397572905379401763123511343083333608265517068728060865068750000000, 813236618246715227025663404962206986026156828639006776085586484696439711241757606740358750000000, 1126716828755756574112445087847474509226018524565185453922816393666076353750954977540936400000000, 1192380828322794975744008810812671006191933927919635938433644831220529275325134028043876560000000, 1128217925056785117406224228685004973830642616227507759754546564958666734411423131641241835750000, 1010234578383748084087312053307842916514425385850008430828269374856042598921159110302639846875000, 883816841556572506564462042130951294987705570367840811507346164787846825495039310829793994881250, 771548188319191488300302914830636990405152648966676559238183238564554278040101913579297066679750, 678226597511333505174331230394643785118641313151099887920422997413546612812177862019091278232475, 593642373960110927436754058705917405815723983832622087813776857531083141466790972947190236680430, 493494185758890817795851073872099356550818968630832409800692538312627807230285876347664178867820, 338635189239155410726079165678560022936318260059924902300964868032398484999310876843399141444728] }
  ]
theorem check_gd_tau : bernCoverOk poly_gd_tau 0 1 11 30 leaves_gd_tau = true := by decide
theorem pos_gd_tau {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 11 / ofInt K 30) :
    0 < evalIPoly K poly_gd_tau u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_tau hlo huB

def c1Den : Int := 743555714951932336053531931146
def c1Poly : List Int := [1816227721687622186719783896397, -1770410225456664113736370038768, 1285175167774295648945233194510]

private def pS_scaled : List Int := [1, 3]  -- s * 3
private def pS2_scaled : List Int := ipolyMul pS_scaled pS_scaled  -- s^2 * 9
private def p1pS2_scaled : List Int := ipolyAdd [9] pS2_scaled  -- (1 + s^2) * 9
private def p1mS2_scaled : List Int := ipolySub [9] pS2_scaled  -- (1 - s^2) * 9
private def p2pS2_scaled : List Int := ipolyAdd [18] pS2_scaled  -- (2 + s^2) * 9

theorem alg_id_c1_sum :
    ipolyEq (ipolyScale 2 c1Poly)
      (ipolyAdd (ipolyAdd (ipolyScale 51052727128357194198 poly_v0)
        (ipolyScale 1959731743875494042776 poly_v1))
        (ipolyScale 88416117626700702372 poly_v2)) = true := by decide

theorem alg_id_f_balance :
    ipolyEq (ipolyScale 1 poly_lam2)
      (ipolyAdd (ipolyAdd (ipolyAdd (ipolySub [8874119287383937727070262911729214680] (ipolyScale 7765523245245318631871863896 poly_lam0))
        (ipolyScale 127591492156750352085848305 poly_lam1))
        (ipolyScale 122254562726961654169320420 poly_lam3))
        (ipolyScale 722418674323019350724034120 poly_lam5)) = true ∧
    ipolyEq (ipolyScale 1099806419 poly_cf)
      (ipolySub (ipolySub (ipolyScale 7765523245245318631871863896 poly_lam0)
        (ipolyScale 127591492156750352085848305 poly_lam1))
        (ipolyScale 361209337161509675362017060 poly_lam5)) = true ∧
    ipolyEq (ipolyAdd (ipolyScale 1099806419 poly_cf)
      (ipolyScale 1099806419 poly_one_minus_cf)) [8874119287383937727070262911729214680] = true := by decide

theorem alg_id_branch1 :
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul p1pS2_scaled c1Poly) (ipolyScale 743555714951932336053531931146 p2pS2_scaled)))
      (ipolyScale 1 poly_branch1_margin) = true := by decide

theorem alg_id_gd_r :
    ipolyEq (ipolyScale 1 poly_gd_r)
      (ipolyScale 1
        (ipolyAdd (ipolyScale (2 * pivotDen) p1mS2_scaled)
          (ipolyScale 2 (ipolyMul pS2_scaled pivotPoly)))) = true := by decide

theorem alg_id_gd_sig :
    ipolyEq (ipolyScale 1 poly_gd_sig)
      (ipolyAdd
        (ipolySub
          (ipolySub [-31796591200679332713512661525125030654989884432306879331854066383016]
            (ipolyScale 1187858053811626421759527157746701961 (ipolyMul c1Poly p1mS2_scaled)))
          (ipolyScale 743555714951932336053531931146 (ipolyMul pS2_scaled (ipolyPow pivotPoly 2))))
        (ipolyScale 1487111429903864672107063862292 (ipolyMul poly_gd_r pivotPoly))) = true := by decide

theorem alg_id_gd_tau :
    ipolyEq (ipolyScale 2 poly_gd_tau)
      (ipolySub (ipolyScale 7767800628731391229116663953765411429594040439060492254 c1Poly)
        (ipolyScale 247851904983977445351177310382 (ipolyMul poly_gd_r (ipolyPow pivotPoly 2)))) = true := by decide

def PScale : Int := 98500667078256444166737115373106276425838660161760
def P0S : List Int := ipolyScale 7683106545527423880640290482271808671585 P0Poly
def P1S : List Int := ipolyScale 3404679793672577085435012193515622902768 P1Poly
def P2S : List Int := ipolyScale 10789004068630796327548866418893606073040 P2Poly
def P3S : List Int := ipolyScale 15132332518976900175946558208491499896680 P3Poly
def P4S : List Int := ipolyScale 1567631245309176869729565792530204570924547 P4Poly
def P5S : List Int := ipolyScale 122181093588769580127846745465652507973160 P5Poly
theorem alg_id_P_minors :
    ipolyEq (ipolyScale 1 P0S) (ipolyScale 7683106545527423880640290482271808671585 poly_P_d1) = true ∧
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul P0S P3S) (ipolyMul P1S P1S)))
      (ipolyScale 555618792394574769787289601925195101459327219613730640314088 poly_P_d2) = true ∧
    ipolyEq (ipolyScale 1
      (ipolyAdd (ipolySub
        (ipolyMul P0S (ipolySub (ipolyMul P3S P5S) (ipolyMul P4S P4S)))
        (ipolyMul P1S (ipolySub (ipolyMul P1S P5S) (ipolyMul P4S P2S))))
        (ipolyMul P2S (ipolySub (ipolyMul P1S P4S) (ipolyMul P3S P2S)))))
      (ipolyScale 8911658384892425228283182950137585784599193420393993741714980087592515 poly_P_d3) = true := by decide

def c1Eval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K c1Poly u / ofInt K c1Den

def alphaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K alphaPoly u / ofInt K alphaDen

def betaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K betaPoly u / ofInt K betaDen

theorem patch_beats_gd {K : Type u} [OrderedField K] {s : K}
    (hlo : ofInt K 1 / ofInt K 3 ≤ s)
    (hhi : s ≤ ofInt K 7 / ofInt K 10) :
    let u := s - ofInt K 1 / ofInt K 3
    0 < evalIPoly K poly_P_d1 u ∧ 0 < evalIPoly K poly_P_d2 u ∧ 0 < evalIPoly K poly_P_d3 u ∧
    0 < evalIPoly K poly_S_d1 u ∧ 0 < evalIPoly K poly_S_d2 u ∧
    0 < evalIPoly K poly_S_d3 u ∧ 0 < evalIPoly K poly_S_d4 u ∧
    (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1Eval u) := by
  intro u
  have hu0 : 0 ≤ u := sub_nonneg.mpr hlo
  have huB : u ≤ ofInt K 11 / ofInt K 30 := by
    have hdiff := add_le_add_right hhi (-(ofInt K 1 / ofInt K 3))
    rw [← OrderedField.sub_eq_add_neg, ← OrderedField.sub_eq_add_neg] at hdiff
    have heq : ofInt K 7 / ofInt K 10 - ofInt K 1 / ofInt K 3 = ofInt K 11 / ofInt K 30 := by
      rw [OrderedField.sub_eq_add_neg, neg_div (ne_of_gt (ofInt_pos (by decide))),
          div_add_div (ne_of_gt (ofInt_pos (by decide))) (ne_of_gt (ofInt_pos (by decide)))]
      rw [div_eq_div_iff (mul_ne_zero (ne_of_gt (ofInt_pos (by decide))) (ne_of_gt (ofInt_pos (by decide)))) (ne_of_gt (ofInt_pos (by decide)))]
      simp only [← ofInt_neg, ← ofInt_mul, ← ofInt_add]; exact congrArg (ofInt K) (by decide)
    rw [heq] at hdiff; exact hdiff
  have hP1 := pos_P_d1 hu0 huB; have hP2 := pos_P_d2 hu0 huB; have hP3 := pos_P_d3 hu0 huB
  have hS1 := pos_S_d1 hu0 huB; have hS2 := pos_S_d2 hu0 huB
  have hS3 := pos_S_d3 hu0 huB; have hS4 := pos_S_d4 hu0 huB
  have hb1p := pos_branch1_margin hu0 huB
  have hrp := pos_gd_r hu0 huB; have hsigp := pos_gd_sig hu0 huB; have htaup := pos_gd_tau hu0 huB
  refine ⟨hP1, hP2, hP3, hS1, hS2, hS3, hS4, ?_⟩
  -- Evaluate scaled s = s_lo + u:
  have hsld : (0 : K) < ofInt K 3 := ofInt_pos (by decide)
  have hs_ev : evalIPoly K pS_scaled u = ofInt K 3 * s := by
    simp only [pS_scaled, evalIPoly, mul_zero, add_zero, u, OrderedField.sub_eq_add_neg]
    rw [right_distrib, neg_mul, div_mul_cancel _ (ne_of_gt hsld), OrderedField.mul_comm s]
    have hre : ofInt K 1 + (ofInt K 3 * s + -(ofInt K 1)) =
        ofInt K 3 * s + (ofInt K 1 + -(ofInt K 1)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, add_zero]
  have hs2_ev : evalIPoly K pS2_scaled u = ofInt K 9 * (s * s) := by
    simp only [pS2_scaled, evalIPoly_mul, hs_ev]
    have hsq : ofInt K 9 = ofInt K 3 * ofInt K 3 := by rw [← ofInt_mul]; rfl
    rw [hsq]; ac_rfl
  have h1ps2_ev : evalIPoly K p1pS2_scaled u = ofInt K 9 * (1 + s * s) := by
    simp only [p1pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero]
    rw [OrderedField.left_distrib, mul_one]
  have h1ms2_ev : evalIPoly K p1mS2_scaled u = ofInt K 9 * (1 - s * s) := by
    simp only [p1mS2_scaled, evalIPoly_sub, hs2_ev, evalIPoly, mul_zero, add_zero]
    rw [left_distrib_sub, mul_one]
  have h2ps2_ev : evalIPoly K p2pS2_scaled u = ofInt K 9 * (twoK K + s * s) := by
    simp only [p2pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero]
    have h2s : ofInt K 18 = ofInt K 9 * twoK K := by
      have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK; rw [← h2, ← ofInt_mul]; rfl
    rw [h2s, OrderedField.left_distrib]
  have hq0 : -(s * s) ≤ 0 := by have h := neg_le_neg (sq_nonneg s); rw [neg_zero] at h; exact h
  have hc1d : (0 : K) < ofInt K c1Den := ofInt_pos (by decide)
  have hsld2 : (0 : K) < ofInt K 9 := ofInt_pos (by decide)
  have hb1 : twoK K - (-(s * s)) < (1 - (-(s * s))) * c1Eval u := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_branch1 u
    simp only [evalIPoly_scale, evalIPoly_sub, evalIPoly_mul, h1ps2_ev, h2ps2_ev] at hid
    have hpos : 0 < ofInt K 1 * evalIPoly K poly_branch1_margin u :=
      OrderedField.mul_pos (ofInt_pos (by decide)) hb1p
    rw [← hid] at hpos
    have hsub := pos_of_mul_pos_left (ofInt_pos (K := K) (by decide : (0 : Int) < 1)) hpos
    have hlt := sub_pos.mp hsub
    have hrew1 : twoK K - (-(s * s)) = twoK K + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    have hrew2 : 1 - (-(s * s)) = 1 + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    rw [hrew1, hrew2]; unfold c1Eval
    have hsc : (0 : K) < ofInt K 9 * ofInt K c1Den := OrderedField.mul_pos hsld2 hc1d
    have hm : (twoK K + s * s) * (ofInt K 9 * ofInt K c1Den) < ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 9 * ofInt K c1Den) := by
      have hL : (twoK K + s * s) * (ofInt K 9 * ofInt K c1Den) = ofInt K c1Den * (ofInt K 9 * (twoK K + s * s)) := by ac_rfl
      have hR : ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 9 * ofInt K c1Den) = ofInt K 9 * (1 + s * s) * evalIPoly K c1Poly u := by
        have ha : ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 9 * ofInt K c1Den) = ofInt K 9 * (1 + s * s) * ((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
      rw [hL, hR]; exact hlt
    have hsd := sub_pos.mpr hm; rw [← right_distrib_sub] at hsd
    exact sub_pos.mp (pos_of_mul_pos_left hsc (by rw [OrderedField.mul_comm]; exact hsd))
  let h0 := evalIPoly K pivotPoly u / ofInt K pivotDen
  let r := evalIPoly K poly_gd_r u / ofInt K den_gd_r
  let sig := evalIPoly K poly_gd_sig u / ofInt K den_gd_sig
  let tau := evalIPoly K poly_gd_tau u / ofInt K den_gd_tau
  have hpivd : (0 : K) < ofInt K pivotDen := ofInt_pos (by decide)
  have hrd : (0 : K) < ofInt K den_gd_r := ofInt_pos (by decide)
  have hsigd : (0 : K) < ofInt K den_gd_sig := ofInt_pos (by decide)
  have htaud : (0 : K) < ofInt K den_gd_tau := ofInt_pos (by decide)
  have hr_pos : 0 < r := div_pos hrp hrd
  have hsig_pos : 0 < sig := div_pos hsigp hsigd
  have htau_pos : 0 < tau := div_pos htaup htaud
  have h1pq : 1 + -(s * s) = 1 - s * s := (OrderedField.sub_eq_add_neg _ _).symm
  have h2eq : ofInt K 2 = twoK K := ofNat_two_eq_twoK
  have hr_eq : r = twoK K * (1 + -(s * s)) + twoK K * -(-(s * s)) * h0 := by
    rw [h1pq, neg_neg]
    have hLr : (0 : K) < ofInt K 9809001088731805221 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLr)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_r u
    simp only [evalIPoly_scale, evalIPoly_add, evalIPoly_mul, h1ms2_ev, hs2_ev] at hid
    dsimp only [r, h0]; rw [right_distrib]
    have hL : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K 9809001088731805221 = ofInt K 1 * evalIPoly K poly_gd_r u := by
      have hf : ofInt K 9809001088731805221 = ofInt K den_gd_r * ofInt K 1 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hrd), OrderedField.mul_comm]
    have hf2 : ofInt K 9809001088731805221 = ofInt K 1 * (ofInt K 9 * ofInt K pivotDen) := by
      rw [← ofInt_mul, ← ofInt_mul]; rfl
    have hR1 : twoK K * (1 - s * s) * ofInt K 9809001088731805221 = ofInt K 1 * (ofInt K (2 * pivotDen) * (ofInt K 9 * (1 - s * s))) := by
      rw [hf2, ofInt_mul, h2eq]; ac_rfl
    have hR2 : twoK K * (s * s) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K 9809001088731805221 = ofInt K 1 * (ofInt K 2 * (ofInt K 9 * (s * s) * evalIPoly K pivotPoly u)) := by
      rw [hf2, h2eq]
      have ha : twoK K * (s * s) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * (ofInt K 1 * (ofInt K 9 * ofInt K pivotDen)) =
          ofInt K 1 * (twoK K * (ofInt K 9 * (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hR1, hR2, ← OrderedField.left_distrib]; exact hid
  have hsig_eq : sig = -(ofNat K 4 + c1Eval u * (1 + -(s * s))) - -(-(s * s)) * (h0 * h0) + twoK K * r * h0 := by
    rw [h1pq, neg_neg]
    have hLs : (0 : K) < ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLs)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_sig u
    simp only [evalIPoly_scale, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_pow, h1ms2_ev, hs2_ev, kpow, mul_one, evalIPoly, mul_zero, add_zero] at hid
    dsimp only [sig, c1Eval, h0, r]
    conv => rhs; rw [right_distrib, right_distrib_sub, neg_add, right_distrib, neg_mul, neg_mul]
    have hL : (evalIPoly K poly_gd_sig u / ofInt K den_gd_sig) * ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K 1 * evalIPoly K poly_gd_sig u := by
      have hf : ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K den_gd_sig * ofInt K 1 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hsigd), OrderedField.mul_comm]
    have hT0 : -(ofNat K 4 * ofInt K 7949147800169833178378165381281257663747471108076719832963516595754) = ofInt K (-31796591200679332713512661525125030654989884432306879331854066383016) := by
      have h4 : ofInt K (-31796591200679332713512661525125030654989884432306879331854066383016) = -(ofNat K 4 * ofInt K 7949147800169833178378165381281257663747471108076719832963516595754) := by
        have hs : (-31796591200679332713512661525125030654989884432306879331854066383016 : Int) = -(4 * 7949147800169833178378165381281257663747471108076719832963516595754) := rfl
        rw [hs, ofInt_neg, ofInt_mul]; rfl
      exact h4.symm
    have hT1 : (evalIPoly K c1Poly u / ofInt K c1Den) * (1 - s * s) * ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K 1187858053811626421759527157746701961 * (evalIPoly K c1Poly u * (ofInt K 9 * (1 - s * s))) := by
      have hf : ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K 1187858053811626421759527157746701961 * (ofInt K 9 * ofInt K c1Den) := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (evalIPoly K c1Poly u / ofInt K c1Den) * (1 - s * s) * (ofInt K 1187858053811626421759527157746701961 * (ofInt K 9 * ofInt K c1Den)) =
          ofInt K 1187858053811626421759527157746701961 * (((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) * (ofInt K 9 * (1 - s * s))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
    have hT2 : (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K 743555714951932336053531931146 * (ofInt K 9 * (s * s) * (evalIPoly K pivotPoly u * evalIPoly K pivotPoly u)) := by
      have hf : ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K 743555714951932336053531931146 * (ofInt K 9 * (ofInt K pivotDen * ofInt K pivotDen)) := by rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * (ofInt K 743555714951932336053531931146 * (ofInt K 9 * (ofInt K pivotDen * ofInt K pivotDen))) =
          ofInt K 743555714951932336053531931146 * (ofInt K 9 * (s * s) * (((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hpivd)]
    have hT3 : twoK K * (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K 1487111429903864672107063862292 * (evalIPoly K poly_gd_r u * evalIPoly K pivotPoly u) := by
      have hf : ofInt K 7949147800169833178378165381281257663747471108076719832963516595754 = ofInt K 743555714951932336053531931146 * (ofInt K den_gd_r * ofInt K pivotDen) := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      have h2k : ofInt K 1487111429903864672107063862292 = twoK K * ofInt K 743555714951932336053531931146 := by rw [← h2eq, ← ofInt_mul]; rfl
      rw [hf, h2k]
      have ha : twoK K * (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * (ofInt K 743555714951932336053531931146 * (ofInt K den_gd_r * ofInt K pivotDen)) =
          twoK K * ofInt K 743555714951932336053531931146 * (((evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hrd), div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hT0, hT1, hT2, hT3, ← OrderedField.sub_eq_add_neg]; exact hid
  have htau_eq : tau = twoK K * c1Eval u - r * (h0 * h0) := by
    have hLt : (0 : K) < ofInt K 2887896275050219559042772996558072481338161566079621193016574496087925612134997171542 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLt)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_tau u
    simp only [evalIPoly_scale, evalIPoly_sub, evalIPoly_mul, evalIPoly_pow, kpow, mul_one] at hid
    dsimp only [tau, c1Eval, r, h0]; conv => rhs; rw [right_distrib_sub]
    have hL : (evalIPoly K poly_gd_tau u / ofInt K den_gd_tau) * ofInt K 2887896275050219559042772996558072481338161566079621193016574496087925612134997171542 = ofInt K 2 * evalIPoly K poly_gd_tau u := by
      have hf : ofInt K 2887896275050219559042772996558072481338161566079621193016574496087925612134997171542 = ofInt K den_gd_tau * ofInt K 2 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt htaud), OrderedField.mul_comm]
    have hR1 : twoK K * (evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K 2887896275050219559042772996558072481338161566079621193016574496087925612134997171542 = ofInt K 7767800628731391229116663953765411429594040439060492254 * evalIPoly K c1Poly u := by
      have hf : ofInt K 2887896275050219559042772996558072481338161566079621193016574496087925612134997171542 = ofInt K 3883900314365695614558331976882705714797020219530246127 * ofInt K c1Den := by rw [← ofInt_mul]; rfl
      have h2k : ofInt K 7767800628731391229116663953765411429594040439060492254 = twoK K * ofInt K 3883900314365695614558331976882705714797020219530246127 := by rw [← h2eq, ← ofInt_mul]; rfl
      rw [hf, h2k]
      have ha : twoK K * (evalIPoly K c1Poly u / ofInt K c1Den) * (ofInt K 3883900314365695614558331976882705714797020219530246127 * ofInt K c1Den) =
          twoK K * ofInt K 3883900314365695614558331976882705714797020219530246127 * ((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
    have hR2 : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * ofInt K 2887896275050219559042772996558072481338161566079621193016574496087925612134997171542 = ofInt K 247851904983977445351177310382 * (evalIPoly K poly_gd_r u * (evalIPoly K pivotPoly u * evalIPoly K pivotPoly u)) := by
      have hf : ofInt K 2887896275050219559042772996558072481338161566079621193016574496087925612134997171542 = ofInt K 247851904983977445351177310382 * (ofInt K den_gd_r * (ofInt K pivotDen * ofInt K pivotDen)) := by rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * (ofInt K 247851904983977445351177310382 * (ofInt K den_gd_r * (ofInt K pivotDen * ofInt K pivotDen))) =
          ofInt K 247851904983977445351177310382 * (((evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K den_gd_r) * (((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hrd), div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hR1, hR2]; exact hid
  exact gd_all_h_dom_cubic hq0 hb1 hr_pos hsig_pos htau_pos hr_eq hsig_eq htau_eq

def patchData : HB1PatchData := {
  sLoNum := sLoNum, sLoDen := sLoDen,
  alphaDen := alphaDen, alphaPoly := alphaPoly, betaDen := betaDen, betaPoly := betaPoly,
  P0Den := P0Den, P0Poly := P0Poly, P1Den := P1Den, P1Poly := P1Poly,
  P2Den := P2Den, P2Poly := P2Poly, P3Den := P3Den, P3Poly := P3Poly,
  P4Den := P4Den, P4Poly := P4Poly, P5Den := P5Den, P5Poly := P5Poly,
  den_lam0 := den_lam0, poly_lam0 := poly_lam0, den_lam1 := den_lam1, poly_lam1 := poly_lam1,
  den_lam2 := den_lam2, poly_lam2 := poly_lam2, den_lam3 := den_lam3, poly_lam3 := poly_lam3,
  den_lam5 := den_lam5, poly_lam5 := poly_lam5,
  den_v0 := den_v0, poly_v0 := poly_v0, den_v1 := den_v1, poly_v1 := poly_v1, den_v2 := den_v2, poly_v2 := poly_v2,
  den_cf := den_cf, poly_cf := poly_cf, den_one_minus_cf := den_one_minus_cf, poly_one_minus_cf := poly_one_minus_cf,
  c1Den := c1Den, c1Poly := c1Poly,
  den_P_d1 := den_P_d1, poly_P_d1 := poly_P_d1, den_P_d2 := den_P_d2, poly_P_d2 := poly_P_d2, den_P_d3 := den_P_d3, poly_P_d3 := poly_P_d3,
  den_S_d1 := den_S_d1, poly_S_d1 := poly_S_d1, den_S_d2 := den_S_d2, poly_S_d2 := poly_S_d2,
  den_S_d3 := den_S_d3, poly_S_d3 := poly_S_d3, den_S_d4 := den_S_d4, poly_S_d4 := poly_S_d4,
  L_P := 98500667078256444166737115373106276425838660161760,
  L_plv := 106921740379495096247473106623863570880177630784253975690132454063792884014945524173515185949931048552480,
  L_fb := 8874119287383937727070262911729214680,
  L_c1 := 1487111429903864672107063862292
}

theorem check_reconstruct : hb1PatchReconstructOk patchData = true := by decide

theorem patch_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {s : K} (hsLo : ofInt K 1 / ofInt K 3 ≤ s) (hsHi : s ≤ ofInt K 7 / ofInt K 10)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1))
    (hhb : ∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
      InnerSpace.smul (-(alphaEval (s - ofInt K 1 / ofInt K 3))) (g (x (k + 1))) +
      InnerSpace.smul (betaEval (s - ofInt K 1 / ofInt K 3)) (x (k + 1) - x k))
    (hgmin : ∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) :
    (1 + c1Eval (s - ofInt K 1 / ofInt K 3) * ofNat K M) * gmin ≤
      twoK K * hb1ContPot
        (evalIPoly K poly_cf (s - ofInt K 1 / ofInt K 3) / ofInt K den_cf)
        (evalIPoly K P0Poly (s - ofInt K 1 / ofInt K 3) / ofInt K P0Den)
        (evalIPoly K P1Poly (s - ofInt K 1 / ofInt K 3) / ofInt K P1Den)
        (evalIPoly K P2Poly (s - ofInt K 1 / ofInt K 3) / ofInt K P2Den)
        (evalIPoly K P3Poly (s - ofInt K 1 / ofInt K 3) / ofInt K P3Den)
        (evalIPoly K P4Poly (s - ofInt K 1 / ofInt K 3) / ofInt K P4Den)
        (evalIPoly K P5Poly (s - ofInt K 1 / ofInt K 3) / ofInt K P5Den)
        f g x f_star 0 := by
  let u : K := s - ofInt K 1 / ofInt K 3
  have hu0 : 0 ≤ u := sub_nonneg.mpr hsLo
  have h13_pos : (0 : K) < ofInt K 1 / ofInt K 3 := div_pos (ofInt_pos (by decide)) (ofInt_pos (by decide))
  have hs0 : 0 < s := lt_of_lt_of_le h13_pos hsLo
  have huB : u ≤ ofInt K 11 / ofInt K 30 := by
    have hsub : ofInt K 7 / ofInt K 10 - ofInt K 1 / ofInt K 3 = ofInt K 11 / ofInt K 30 := by
      have h10 : ofInt K 10 ≠ (0 : K) := ne_of_gt (ofInt_pos (by decide))
      have h3 : ofInt K 3 ≠ (0 : K) := ne_of_gt (ofInt_pos (by decide))
      have h30 : ofInt K 30 ≠ (0 : K) := ne_of_gt (ofInt_pos (by decide))
      apply mul_right_cancel h30
      rw [right_distrib_sub, div_mul_cancel _ h30]
      have f1 : ofInt K 30 = ofInt K 10 * ofInt K 3 := by rw [← ofInt_mul]; rfl
      have f2 : ofInt K 30 = ofInt K 3 * ofInt K 10 := by rw [← ofInt_mul]; rfl
      rw [f1, ← OrderedField.mul_assoc, div_mul_cancel _ h10]
      rw [← f1, f2, ← OrderedField.mul_assoc, div_mul_cancel _ h3]
      rw [← ofInt_mul, ← ofInt_mul, ← ofInt_sub]; rfl
    rw [← hsub]; simp only [u, OrderedField.sub_eq_add_neg]; exact add_le_add hsHi (OrderedField.le_refl _)
  have hs_eq : s = ofInt K patchData.sLoNum / ofInt K patchData.sLoDen + u := by
    change s = ofInt K 1 / ofInt K 3 + (s - ofInt K 1 / ofInt K 3)
    rw [OrderedField.add_comm, sub_add_cancel]
  exact hb1Patch_trajectory_with_lb patchData check_reconstruct hs0 hs_eq
    (pos_lam0 hu0 huB) (pos_lam1 hu0 huB) (pos_lam2 hu0 huB) (pos_lam3 hu0 huB) (pos_lam5 hu0 huB)
    (pos_cf hu0 huB) (pos_one_minus_cf hu0 huB)
    (pos_v0 hu0 huB) (pos_v1 hu0 huB) (pos_v2 hu0 huB)
    (pos_P_d1 hu0 huB) (pos_P_d2 hu0 huB) (pos_P_d3 hu0 huB)
    (pos_S_d1 hu0 huB) (pos_S_d2 hu0 huB) (pos_S_d3 hu0 huB) (pos_S_d4 hu0 huB)
    M hlb hinterp hhb hgmin

end Patch2

namespace Patch3

def sLoNum : Int := 7
def sLoDen : Int := 10
def sHiNum : Int := 1
def sHiDen : Int := 1
def uBNum : Int := 3
def uBDen : Int := 10
def alphaDen : Int := 24638
def alphaPoly : List Int := [30861, -10282, 6477]
def betaDen : Int := 23735655
def betaPoly : List Int := [869193, -2171890, 1792395]
def pivotDen : Int := 17235945736618896
def pivotPoly : List Int := [21756897136874223, -8102792064061296, 7524637396915520, -3704640387457968]
def P0Den : Int := 53460949020
def P0Poly : List Int := [6431836030, -991037160, 3986918232, 129759585]
def P1Den : Int := 2266925678
def P1Poly : List Int := [208227142, 254511238, -101655860, 49280993]
def P2Den : Int := 13891930668
def P2Poly : List Int := [98245620, 535128300, -2147385240, 596370761]
def P3Den : Int := 65426900292
def P3Poly : List Int := [15259079056, 2052868329, 1326781248, -590495490]
def P4Den : Int := 30065418680
def P4Poly : List Int := [1912808040, -4308840752, 1293954728, -1856449045]
def P5Den : Int := 274014045
def P5Poly : List Int := [13916070, -57600550, 48549035, -9363294]

def den_lam0 : Int := 5938348160
def poly_lam0 : List Int := [574209920, -943275520, 528657824, 9278669]
def leaves_lam0 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 27000, bs := [574209920000, 479882368000, 401414550720, 339056992223] }
  ]
theorem check_lam0 : bernCoverOk poly_lam0 0 1 3 10 leaves_lam0 = true := by decide
theorem pos_lam0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_lam0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam0 hlo huB

def den_lam1 : Int := 594044022
def poly_lam1 : List Int := [39708825, -110158334, 59135604, 26354471]
def leaves_lam1 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 27000, bs := [39708825000, 28692991600, 19451226320, 12695099877] }
  ]
theorem check_lam1 : bernCoverOk poly_lam1 0 1 3 10 leaves_lam1 = true := by decide
theorem pos_lam1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_lam1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam1 hlo huB

def den_lam2 : Int := 924188130925663434885622881456000
def poly_lam2 : List Int := [1003964505315058348425234926979040, -326317512280405036551913572476800, 424660462583137999011790729537728, -113565963586836741801506436168275]
def leaves_lam2 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 5400, bs := [200792901063011669685046985395808000, 194266550817403568954008713946272000, 190288163347294296217041186873962368, 188244482449314933068416269423570419] }
  ]
theorem check_lam2 : bernCoverOk poly_lam2 0 1 3 10 leaves_lam2 = true := by decide
theorem pos_lam2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_lam2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam2 hlo huB

def den_lam3 : Int := 10686369300
def poly_lam3 : List Int := [605560927, -1063572300, 1185893850, 114224850]
def leaves_lam3 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 540, bs := [12111218540, 9984073940, 8568465650, 7926075089] }
  ]
theorem check_lam3 : bernCoverOk poly_lam3 0 1 3 10 leaves_lam3 = true := by decide
theorem pos_lam3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_lam3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam3 hlo huB

def den_lam5 : Int := 6472169000
def poly_lam5 : List Int := [192560400, -734482100, 1093796561, -570757000]
def leaves_lam5 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 2700, bs := [19256040000, 11911219000, 7847787683, 5524702149] }
  ]
theorem check_lam5 : bernCoverOk poly_lam5 0 1 3 10 leaves_lam5 = true := by decide
theorem pos_lam5 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_lam5 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_lam5 hlo huB

def den_cf : Int := 25944867849335791760976000
def poly_cf : List Int := [2548837734080147390400, 3634263127676552455198400, -4657703652017736418730544, 1177490902983988025386525]
def leaves_cf : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 5400, bs := [509767546816029478080000, 73195030100347078582048000, 117934070741771709173632736, 141085340347203456589921443] }
  ]
theorem check_cf : bernCoverOk poly_cf 0 1 3 10 leaves_cf = true := by decide
theorem pos_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_cf hlo huB

def den_one_minus_cf : Int := 25944867849335791760976000
def poly_one_minus_cf : List Int := [25942319011601711613585600, -3634263127676552455198400, 4657703652017736418730544, -1177490902983988025386525]
def leaves_one_minus_cf : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 5400, bs := [5188463802320342322717120000, 5115778539766811273613152000, 5071039499125386643021567264, 5047888229519954895605278557] }
  ]
theorem check_one_minus_cf : bernCoverOk poly_one_minus_cf 0 1 3 10 leaves_one_minus_cf = true := by decide
theorem pos_one_minus_cf {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_one_minus_cf u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_one_minus_cf hlo huB

def den_v0 : Int := 24065438880
def poly_v0 : List Int := [3927922208, -3043294800, 2399381555, -1652777280]
def leaves_v0 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 2700, bs := [392792220800, 362359272800, 339124469465, 318625312139] }
  ]
theorem check_v0 : bernCoverOk poly_v0 0 1 3 10 leaves_v0 = true := by decide
theorem pos_v0 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_v0 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v0 hlo huB

def den_v1 : Int := 260439787272
def poly_v1 : List Int := [102722003475, -24921157352, 31200773184, -20251195032]
def leaves_v1 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 3375, bs := [12840250434375, 12528735967475, 12334224400015, 12188367948762] }
  ]
theorem check_v1 : bernCoverOk poly_v1 0 1 3 10 leaves_v1 = true := by decide
theorem pos_v1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_v1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v1 hlo huB

def den_v2 : Int := 4357749000
def poly_v2 : List Int := [1488273000, -1468561413, 1253509125, -499958800]
def leaves_v2 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 180, bs := [9921820000, 8942779058, 8214439941, 7646810065] }
  ]
theorem check_v2 : bernCoverOk poly_v2 0 1 3 10 leaves_v2 = true := by decide
theorem pos_v2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_v2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_v2 hlo huB

def den_P_d1 : Int := 53460949020
def poly_P_d1 : List Int := [6431836030, -991037160, 3986918232, 129759585]
def leaves_P_d1 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 5400, bs := [1286367206000, 1266546462800, 1270647228992, 1299370206335] }
  ]
theorem check_P_d1 : bernCoverOk poly_P_d1 0 1 3 10 leaves_P_d1 = true := by decide
theorem pos_P_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_P_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d1 hlo huB

def den_P_d2 : Int := 4493736279052668836972017214894555606640
def poly_P_d2 : List Int := [88174485240414751514476123035295225840, -95149444300392453751270416170972688210, 66885551277962550617657866922951207592, 33792013045462923238742719758174413148, -23082018917488818360121664009798593959, 5958007789153874998128683584984758000, -2222133667075802487059379976054544190]
def leaves_P_d2 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 72900000, bs := [8817448524041475151447612303529522584000000, 8341701302539512882691260222674659142950000, 7906085411804328144305502861973566426455200, 7515162773597058430927570488593597980290580, 7172248880657296841003246799845578226157334, 6879654096018552808724293134868994344381870, 6638762958779383009964566057516933780343359] }
  ]
theorem check_P_d2 : bernCoverOk poly_P_d2 0 1 3 10 leaves_P_d2 = true := by decide
theorem pos_P_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_P_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d2 hlo huB

def den_P_d3 : Int := 3482483019298175762879829837688018960942480774242654638545435977329862117829728000
def poly_P_d3 : List Int := [2021660092884680960963957099079167271168615133004604172298360984051363123280000, -9383914889955269419231343980976037022565532349935517421203956931021190664547200, 8973250368828300932945956142171369297087504224386794261169400190139584781334080, 3646700423731747257970293428943821391184879143045121644177391387787756876694720, -15980274974382634280964170798222058461571349454487093319470508085228539601094528, 8942511740962223766039492141701195792741259069266015946418690454674073726024544, 1615168652726270567592967077404367141049721070343836047261184570579607775311522, -3086585369786749078998062621329044692137091511367046484543945381064317321086340, 597401433985832796365130393755233303207125517026014491027647241575852978372600, -316815643337601738921132276807346876994360981972782867963782912773870901326025]
def leaves_P_d3 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 5511240000000, bs := [566064826007710669069907987742166835927212237241289168243541075534381674518400000000000, 478481620368128154490415443919723823716600601975224338978970810844850561649292800000000, 397179689986725450563985069396800770013950219666230265697219126288417158127119456000000, 322487237901638414543834190582002618744467729437181009346261987089982362070782492800000, 254444822201464016266122778809566316781051486120769863194324889328912957886364733696000, 192853645588661534158290063596926000401572363058483389315993520867496856265249833017600, 137327769802779876084870396812276274358307305721776390599919266957904842629136815664060, 87345004621797017770604992047614702854504310962786982932049351276565643618185455774480, 42292440575664603422570103996904364905276013086536285709090488768410625849628780818880, 1502067874911617130738541442107828019835197919144314657840775598053749937022217506059] }
  ]
theorem check_P_d3 : bernCoverOk poly_P_d3 0 1 3 10 leaves_P_d3 = true := by decide
theorem pos_P_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_P_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_P_d3 hlo huB

def den_S_d1 : Int := 92785099455915540315242533096269156856340158984149360000000
def poly_S_d1 : List Int := [12131127047817735748437595390388190536819997128710050267840, 11275978264815843435474825936856018009560635782476124598400, 31475808000487235110925972942813515121555936484514490950176, 6570382427740509851508508323287771808251850439376064490400, -5563724834080393616261763461046043142325843308418519144620, 2464804008793097434214861692755579240782981882044256409150, -1477767786263029979957342157213792300546772004557824563900, 992741564935909774674186932476823840011317464282327832875, -288027399898317519538547965769463730605809831207063947500, 51726796610873992043920553217886435453365154844844187500]
def leaves_S_d1 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 4898880000, bs := [3019302731901303119611134852718838533608532618701168066662400000, 3112851588616812339223963038269051423761924560007636655923200000, 3225985392532624727350256273650348278879840195126692039552998400, 3359229774242959524778135239528592120706939672093484302711027200, 3513021344744690685997860428354269234297605925450228834250204480, 3687719526496589086069516375698614394796300434559240139147898320, 3883615192500146399345939183730676512426549800888435806035632696, 4100937614427226833146466644205966600646209241381316624707418659, 4339860698222878523969782817595900880311656283842071106389567760, 4600509216418091409405203618367342488618076052866584683768311600] }
  ]
theorem check_S_d1 : bernCoverOk poly_S_d1 0 1 3 10 leaves_S_d1 = true := by decide
theorem pos_S_d1 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_S_d1 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d1 hlo huB

def den_S_d2 : Int := 186865666314979531615539750317303249504005061859288734139149741872621504229653355766008575281700590766080000000000
def poly_S_d2 : List Int := [4548744312028933013425896278647726324576616196949685944542379167313769116274637557971146510460008511978782720, 196171655115676132178142797487377196424613738838759767641940095985304292287906374298588209960928656050380288000, -962605432954043452842101536448496506456513169401074981666651467899618924109662844835601238753956622443400586752, 565307231757795474207688011929413034351613725708689063043103595914584579388307918409858087772448064719240747520, -745247810024259918223321350150190483409217508879900066797299946018730372230346740683198934278760366541358793984, 5682642557246729884617144690631631218267523195094611354213489911407035636080422382279756220842432751669137824320, 4415833389789092006110973060181950247631244245780603913093106563711186081880219917747872672731064177126593103755, 3141126680627394148609774092682777142554959479256728893710101521739420687749974046870466188843613265764890269000, -517697419811784874306410889489160062310236640618044137504382190244810216195136889772897460513532354004788032400, 1230403011717811182452654814409212159700591699636771875799409254962531309257819392687465306813783972065763000, 261608074261123940891790609082005385804487793448640296847897047641990980621875607560871390928032112380333542500, -199107902074732878801428017940081490486084160499358054641004731164414194508293386281313640458664908003319450000, 128811513943620703510796564484915941913300210900072978441881863180052260431463196264999539255806780350957250000, -34177223269706037202185537566901236421377342358857662470261538163145465753017586906971635122813856250430000000, 6214418931067992726330565767936101137828863473322651055802155107265565928984272687476708333829357916000000000]
def leaves_S_d2 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 1418593176000000, bs := [1349123868545470206352391755533740459526279352043447594218347124883283817893603613490108935398657339404670074880000000, 2595903721058434068640143757342404419024935558885343006342677512700995542212297459032247336483670575635975905280000000, 3560319313238211851427545975126176069963014569369589757178123469934819048792156870089276040867523202617217563566080000, 4254807404183475055147167545147502499096251885461779006111633275694875198379724620866211926481209077772218346183680000, 4690016158248836956427841632428470336020200887106190152369841689220839898828190653390432193813453033645102288472678400, 4876850896365461430853127602839433140408809140576024895106586806250050637926381029569295078150214153690895054284147200, 4828837787365736590344213185247971889670824156409337496972169619058200221625642259081838408646625684686877940300577560, 4564864846606277092916665348458540271512022885664819203340447401091378592715619477614041866042340730055417951485659820, 4112356254504238602194453112130582596134055472898163564443841008711630818629726005460093062455708740699342953063252128, 3510932656510502675867817413352289691860752671613233598881151954012683938161642169820853187393312526930271015942486780, 2816607216249207073516299445345326785736690876514514742059791019008731899872882621268837922389734624403621067198609198, 2106564935369513809436074636602447091894836942786613811870276387918781806957016774689236984874846015500210145567326599, 1484571233114194484953452826642058505552822506332447818900928927101975285669703381639802859496297124446109217257463314, 1087055145138802837722966114694978900301896896754058018319202209050773592263256951490964446124173022811881588703562260, 1089913027937686842170386831132974228221170811940068935707249205567641125496787672142896115136623252568599958271935800] }
  ]
theorem check_S_d2 : bernCoverOk poly_S_d2 0 1 3 10 leaves_S_d2 = true := by decide
theorem pos_S_d2 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_S_d2 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d2 hlo huB

def den_S_d3 : Int := 4236527645113310321766968845850851042637159059991680768684447753164310122868956585918502912411258553314075082425215786423400693008298099001995805355926683431006631135888502906452735978260371424018432000000000000000
def poly_S_d3 : List Int := [9626299655914421365253331642610208017013323641089795341904283986545665978815767507837123138993965357269238967090322761619433692344258844226948240916974841831060156744415041068321880875528120460094157619200, 4808033116738249249295126051919508776096886066716215416779190386482346887096013030161074848718440549522822262623431901920890972786656938873171258322323782529843359875003969292986552149841986402302467735552000, -29493898300397979011375062653363913197263975085501234643902471304179856325552945552646747551099124019609438020100276798288894409229665860365684600698791641203965301979421621300777297258557173869890429380689920, -362438265646643675684360585875069534362248144786791395275956682546685505574145835692533768144520209644414247860570133429234989459195710882114721009597731183622627264122589541910018308093422086697324338115379200, 4651379878650907991121347936680733527258735255266231584951476795170079068146306225307479452216908529061524959465822803757427309874115758849586039982113272090450390968944932795527358111882558629284388928457084928, -19656984098882733440709027448665125989894053522347525901604226715883661154798558389129419403597498938897134921329898425223026100620479396503543720040173635975605696497155094901742497994790672445019439758836497920, 34935703969126960931289519574467400715429551794291004054670323774390977840507812252125860220305109896725754669396708226172626141345141593359682321226951796760128065409978310337551864296567533983556929553397126656, -20017163277036898781089377063947350589774801093707935815247238242361849000741336303097027668376737598859323333799985538309382044621183486365232860059007889235770037774552808209185672501612168960527441239283944960, 11445238167323192607092155788904787114168801043377059871621832983368007374657787287133056568086893770089086498021044116124834328747313260929084942227783171120022040063389025697363056337438141333683462792419574520, -42373866827261696378750586705962474934459006603998935631920950768933867020870279047106957705371842706374630518017904344558893264760597048263847855815288079786107990880108368392012444712621516124724771902724428175, 19533433342924762768339781306812962854485109144971668623112916985635528231874106187406787157302712565376731810857464289137041489886698491673251475309952153925804694268433023933961033370667498196247280013556495400, -20844775739053005365169694920656131752633998480974303892935268221356409493535971092212852576606330010821866356361831288085171351895065940056842544397075771939699428128346156151018847825154205748649585126963835250, -5398371138919504510331819064578531756578045535417753747774173835431020895611398276857502467070712633891953887927839874566674524605058929916119881885022308476293629071213127776602804208834152867955930629012242500, -8076564605186603000146335873852397378895965620425714965550589979151967393091289346375877265410611384261421917408794060141692244658538685146125803619640050596996458122085272157964614356816879795285766579452746875, 1398150353214695297652554071922812664384587455249655542208090080677985237961728471173416736262980956654554909502159797481569565229184708571165809044662666375596885669557925230251821374244656523671006126576812500, 1970311522170346487023564036436480702450198243756578867419897184636377387776496589444374606676766907476554774609897290742614421534212655083072826937449454613459174188253948153931119827691136756660941512348437500, -3442856127895255589791725750830932812969607886406249063220311446730337739903534101722621715903677187028609862863260329153933053798218635383894709346890505946958117101661708668803549437732680766208757077537500000, 1730657839841049512550695614715143226218963837499176257671998984526086488612111060338562633176997589457918739328963537945981634380462661525396176568522694539186885684617964136953430361779751312304361344718750000, -495459527683773251430917272663366585424451503995179595681632254948974315349848661658162789713931339262129632842467737314168689284862625013290661197161879950902180382925446240581048277959946414983692291875000000, 57415945191680766789831216375008007876960463785356554958023067771582806470593368827424513444286559378061513766193570043994004672325622712159851946898745596234885024771475979128835899768100849059056265625000000]
def leaves_S_d3 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 48586455181555200000000, bs := [402411841118282790668645229470210622924903284312963348600309502885741169941805303975618219270328353772394298253775440970353798427128604740782491939943312392448499466223774296350129841172477219105489884303851520000000000, 3575970126598420001830057497126522122283573255602557055163470048118035840592485691243536210083097433286764875439247079272910954651537472767148758233120866130546708629586394241416880209516179817233241388047400960000000000, 6100610215872823189445198164075221551012307305722082708476964842487166241225311404450021049442706052593692954959365783076582142505055061348384868760523761465906651877753775101650884211865387155247634751319095377920000000, 7554164017116281800076924019889027915485958795623885691323359542162753094947517374180409404214417071499364820906139460962994446265610206449003596490172561115844692973475924578635352522952881186563626585082141081600000000, 7920807984702528602392452809889089103020704198160369377746580816140475232259599842862899346209162478908781577830510301650023800001734496726617550842925243247498941834549879702970765822165504186450457717089755318190080000, 7419339706116400127825329171353443341226328646512767146775501821652109927206996158681115744273715642095553780069616781349046631557541765524084219754206244593946363169220559925213252331061667437551963366151970628321280000, 6370694271564120513755414958111522441842081955195262051901733387238969179842222944208263422580310255407698428718722053801828600219666445899312606918937615828440860954650107844984103604866764569577214459676814852936499200, 5101068512176723174292063096950214221765096373724011778437302444582037811114778131704034160415555713139501300622124053620979573787984721160965356369543182805349400642801902716728953929527797041225291995547411113807872000, 3877436517504240547758960279406269270895156290492898587626520663257419694557723938800509093125241368500636566528202831206789928760063985881902851171280169072076834337875252131569654586496892207680713054894353410287260160, 2872277741457775747121257345988737548881305566325954743488079464920448153314259074647249392168430892337051185506506084159902881380067950513705097109929212491132238333372291635140474227228760522665265429292199671544504160, 2154051673579794899282091110875206769893898459950316056077153204328795095786510897536587634486469529928641233185206504888938195216185308970158831207599847204631797713762027450963290431888857077654257088100146709068003392, 1699372261905824424424596883365430224407629458894636568362379878861543595436515531936199553675662193187896052656235205390519475599601300990270319013680287654775591613363027009040755974803796541769844543934054706039499408, 1421969993770571641309388681370248939709067278124053154049483645364511536803953740017106442050731913745752433473468091277955026081654764746293176154089903682858740239304362228084321922972392123462544493082749892741919768, 1212361573311307014663347536126267447991913637753437508339254793709127850360502225349667153380914714357736164090194549598713914015816747058925522132381916800613412828443029489377092241656232589658144189292313674262599069, 980625005648489632374552728067918206732807427044737246094714780149653293354127646031125466034416219511552577403574122059116645548781457747585252012911773367288282074770817343795415446152468148323588434330948720943225660, 692709553352739866289970947965892194078602656115349327967399207162423491197535393872726582115049686310805559478839025763386160170719069358608748255972603766608761152283217853056126784981946096268470201066650865966707616, 388154542282458865244132092061099042744088304917904185107499335095812701504830278497149893603443598704545952377030142477801347883092832543064333764636830538463239152306698047431325135290440643176017471240365612630983680, 163749061442130562654290747457097717512826702626654428039011483222563199370335848953644118002427463769611361473278655258806606828375139070006387422104802034584141613475212484113018285850252489173378663692921504283937600, 103267240330795421299120335288742715519759215756209155642119585605539538639347208310456918000340039562601856388839282242639919447219774869433048984931063899397398503942263791879319701564447024082865520217321491895840000, 127608199134141502995153169238706398079399442802060395779373368833325060638533756970070227478196015012713057534880809036507291574093110545435451842253458242320128054562511700687667976881411726318476387115518256096960000] }
  ]
theorem check_S_d3 : bernCoverOk poly_S_d3 0 1 3 10 leaves_S_d3 = true := by decide
theorem pos_S_d3 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_S_d3 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d3 hlo huB

def den_S_d4 : Int := 876960121851611713257212667061951000712182821673873656235517007803092258022016861572116010598576452309711109225634322974927682888234405932201417998186194100553379210060387780616957254285284916050153307755621147310329353425449042684516761600000000000000000000
def poly_S_d4 : List Int := [233562823561437477559935750469346776393880821903359978271870924885156912621148414000227937840934748200410168129982932017688808423626520106127025323617565599359163079587239068232150458216664653467328019876209543030077184472675764227706152550400000, 222011625847038848371683679795018038424165396949405658286040512540020951510942574639956590972513979023368915425028598160959098388398734865307100789310726288737707211586881828940501392816884260383623280253897725788206634159035139353880281805409484800, 7791355160748068561104875283175897676856706621764041904368464070333236648550384386864924178422224362058404410411994785889333819815738845527056999211768684278190788798384117839696632265983205473470160126863636220039132011316604721709628891109081088000, -317773143836848659566765189221819523094897511726796671130645075639047455490891596792994444557605924060450172310156541130002771978161310864500480232439723682779557273297130639108724823796688636876356260438609662804055438558201779501187235019747749396480, 4073492008296071279605271818889953775756219053561664296136966076045365805554465111682985819692965064414675193933652376420528098786937236975823526980834549513538612673504136754488087065347582594056848123020307016634684989950877640246746157774119856128000, -25684409096871882869248913157051902723796646685669489970306873287854006676184021698411512913165340355940933999810007896589059785059814625038597723313885800540392986581618340668986413544215072979737010872531624870269850088322320591480013393828574056839168, 78381903782162780679189298673342082198722444352217511478701693866958566278520663763195792105336537371376753921107814190924770962892148193702791564375798742164799155383946935221899568955146822969524683792635340213652582075747474093694542908399482114202880, -29207719811955997361969894060770574858832675049575794786584205861553285665510752009484948549180393449085561278857484191650794875130793272677208018980039772790507015229016725635716565275738857495549146008810540913324937012349222483682999784042167868604416, -587801459178060449775904969839219392094425511253786621774291586139812840158091422570288758523996042069025205760061965426445035190683529139090019340789581115614913875683892306859673802978830634130476531880400602203412077856848161128942005253428274994755840, 1929622876588207943136644988659352342196220469840952452243557841843446918042686612284791449396733055838546967252851107221905459002283700238718109460022010700767463585677721830931565180601667307508186850713367608906632133100906559364118892959358157057539520, -2648718517913174384478966442217246296533653522106508880273451354403559477260149675784818126068322720466810623297772110427553698940658777280495487503786948197790235903567659955415297291222854550629603099109262142492252749254137468203548280267591663285076840, 1943127249736200518268613671129439404482479250782448070850546109200951273907209497757911577596947725360851870960871237889587773413323996750188861532081799871578762212626355591519808341266189192035850307734870388258066107320792542433722179741823320456170800, -2109914752073834637877632849017765363837405196503807249308006788623809578364351001817662485683385005051323491589857529962111915178507218815345432280792912863696463046622067071016219365452109667582561612585941214134136259946278183564960021875653176950421675, 2705549187134394255926427031123038173978274827227997193494631127583931636829470799287942344434625497320253848662829494344938886756659747613890077886318140922047888013398415654627872042563764700053500059443172803907812843409431111121680058177644472789105000, -1335553332235801526328642995419004466833326605395303324215967140729495657255719865148265324964792312061298027433078681458482490893498793140296009973312815228097279941282553016652169088472834047248190597656885919611714643772639248322843255768790193025011250, 1103528747639086954646793501620119527876255515715129304166342937073770044292514127032012034975468520599343366827316980223658986088587297140997737347741381661426978324829590082232493177642716639080120484898895751527292552543038542341488207619895583624262500, -446727173905463204096391783073010858543081142764186463851277398975052768249640486925257111660685917595839683182124134924232787284291814799822620209986661933211237629218044392213046486671929683503463214321526269197452478085241777739126693240726303780234375, 30852676581168686762669920416275695254288799874546759321744114354196409099301167687537180361209817831356864311662889726518475643829229630470857911409726569673963329659900237209370916397421978990541147547578103940053807473742120008107534966637121450312500, -41943267251733707714257185307441681608650385031951981539113765883347463985332990883412186590599822245189113835760778881291174004033492170112615513449562424200349611418204102718200274215657751692206663080754733637326088483847231667194446250159221289062500, -128247078709195393163918236850974152637209652234306471159327049248893918435998636004926113005568370222753096835042629736076015032081029519142308950010481825755357091983132104513346298656031942384340128426677125258032577832800597508461864759819618687500000, 139369842774424723611122152136120255963365762734351343347056510138914098301742543996548844471107202318864030709717323456955879670441308681518935355625256280802279427753063300298450090547223187882268974699176007421160917447712867591934006702969537343750000, -106439181253677264785759751653520577875966173890907365346563272173947539807517668223924346466196113606176922772194158447860578006768441574976557864399716359300737986297980619029306150704701947457494619901567293475363359960391427983267204362163921875000000, 41458139840996549310259539214593298342624401298197795580063302912219375288832351512190850237253059107326890011554929165606344606390297189646441357215136445806688655197411097524464142807745780791066267197362047809202962918187761012216957999623265625000000, -9957014072600919665411219879301940906684510907225600548815461265553940122781443513466363564491670219409901185175182022517942159180298105250822964182187001261421636593998643009530943620556436787713568765829144026733426670852632928946644549087500000000000, 817117837773771424155513678656861241352704475745831127936941835148495483229004039570372615820217114522983351269185340236548137134086798077632060891235607432433519986121971657118338204100142209831785702743669123247996840616715437327734980000000000000000]
def leaves_S_d4 : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 66378815069040714240000000000, bs := [54893775153119034147193851351767355386689446448860644815338218826992277635677995588750255204204232647908440056942011896458099924919325686085091201589224287841244025387357317908054673377839196043674505150262393864394709233807984535706125789367894016000000000000000, 707130295759961209419407696390537210778522674565827270017274796655130732716593424482473811490284689542633291559255095627224680495523420704625661360820108232387005724845658178078398903336898871524297630623926556268530085926208783473083544118620022269542400000000000, 1956492582207051745315529474153995839995384869810169378631626167635826953230221370381075087513256132491001873831971116284355013036328198568166444890396873375600022039215946743679080136942651985416486405329692989148923188081108803373381813875442265987481600000000000, 2806681326036098092433326735917136177188921625548741951507133589554838607523892318133995607659069396062740915972430744434870806693563482184412762806628767908633410095535816521342338507970451166658188609206542618500283188440777387716238652506720428048672358400000000, 2991193184349776375634568584635758235098527390867031580350314130472674980692593243426169481141014421194605249022610653998958463383863338005026543690306075688020495431127399480936487860591147681518326113652113187932211730053776582334191494429730893769578905600000000, 2628204511658883278307501878637794098532234688383152664892441273730360257672418150020807585288100209895670664000476408145081199274374358871907693798076095510973659511497476735664879107860182340982664613830666321612361004608191778089078847061944847017338411417600000, 1975232119968029859922708244953850454803289054824442413468453631180080382863924271146179464351843978564894522602748748337570762707787135828131372723606937157509289981075138312824932865503820107906969502461727669887963021644005858170751052191508691074920150630400000, 1279233370215164097802121029380215501508974746129692046572446571059802494724637602223960315152533631329033525702437603844428305723795494523029337091224370532662169868941300283269629822460297874733068890317339666533610355599038842288593723024473003823878187614208000, 705483817666498057406799776407940062575847685800900211127633059819314161838060824134532728659310164192572034690450375821146949142666124695561697783200233568550213441421248757951304644810879527956011555497849195387131038653697198740873277585896878225345352204288000, 323073713461903915594331199093441615368001175909218098434125397222557337706434536861647729302980693465079576890431254339891243257166083988924222989082488548168199210691456134320628897047220207990422946130907184619083025368080829540975141265810666403388369488025600, 124320628603758939396202398471418685906968576789775201647765212644031475783128134582076951593222515645216806043721022122638763687817716830931594826501435485391137237826066550535279353059006661165727952219304519394574992229365007714521023167788126724231103310242560, 58254143980036509626611572972724475999346072291761238392158640100207369422750304781967797002845586859520497910913801662512232425684232166467423424075381323844150728366543303642117672517779975116950142783078087841961935314376836874695601695383409346847995003560320, 63266417723031095016489415682432449366339840761975197676454206452434431220562037808069437241961569087748795618552241761421863248993574617785680016957169328961060444930782819709409235540213774651297908417259508331457682137741868589349062128435497220948533627190768, 89885783813495603205590651064562768184207230742580972930043988006880303478450855133806049211784349840659765306412440182559483982221922802284709934793854627088783077589268076271881475443258747624618692565701736708801272124459791271507784845855339548759717319137824, 110411563416548162953104562897175613772910985685703462487581658737304562825884034537550390494510889565670689393745390675138409454703877825459191265389984275087916094717275379241952606970042675543985676672569701404132684507472450491636744560498880171573511143445260, 116989387818653968689739351835222639483033540978365311304287645997491099739899722847922013796558647057963084073227167212340913098578260885567338558523806550619066925373945956412948700851730945488970649740009975506204689839979043412534264557888625200460934810505214, 112929981760251765782386833930962611535214966389749652098877717643259395141192295040023828012139560954100216430906177984581758223557972737175710019663146292161141590089252471258434321925064208633151552012371559504460406355308789364910798727347305854474662646704524, 103237503519111010699134360355879220766340209544382373860717140130056015882372387311663859483897125000707086785268203337292467346164259701348850016925530280916857891569705932948397944477640443805626496186983267876009544472279940302588164357689734551580870870682597, 89286919436115940618691793690365679488653125862612565073377352079878922786967267772578924745191908264304470585256269412711095711425015121015882523933451396439101533173909663972966163057811556223120618254587826165316712617871329059228774326693153488106803579513553, 69662503324790671518948736034193944809397553476929456656092993593911121558877657773514385989188020078779463647740658636934275695265464313555760658851396778142649923674759789090959259323717888128295481533311677812908322616394396151882080956437681680211913263376710, 45178320109220419688316440159552156349238477680248074850343717102847794750289452397882029251307577977655159378934812625597794692966006206892612942114094506753346279776325190605573932142267636038414494054229700834911450831246252408771127606394628014224414541889000, 22584380912373252235443894906044434375255659134797204651129405417300611515394600511138457079518075828316251244687011961054951970092431577603021452324766223969675813401093630865200224566740312836959957897872486048206060394840161673366766557709169186131803656910000, 10829269010717846710038871472213847108681389892555012490555110147267830636275680188315754455915030412284019077699593448439277449381291381885130230382256940278359022791059823759793257756674534771000046437002457828079209095278396991514381588873163397835181718360000, 9463049202099617496244318911949712205443041857996958633445145915093529395033561707880608700739107599955652205259495836556105236888850923578860357535693614459058578750741001523799400555818491408824394381776244515728167065699156529335345916708502853639882300000000, 5503839257723243637658803152856490730305482105693795784650077823769462292544703840381470880235574762630772018549823035270043269129447638128312107696806206167380283622693068119083629127437282011577739986854321225824889668452798650282965472854323331285383632000000] }
  ]
theorem check_S_d4 : bernCoverOk poly_S_d4 0 1 3 10 leaves_S_d4 = true := by decide
theorem pos_S_d4 {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_S_d4 u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_S_d4 hlo huB

def den_branch1_margin : Int := 67739627899689628021570200000
def poly_branch1_margin : List Int := [12836282855145200011528270100, -37162971730068144330188549052, 50399719154772891011680046905, -32280485526288908087539684500, 19173370795438155368836120500, -35382416465352951539539280000]
def leaves_branch1_margin : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 48600, bs := [2567256571029040002305654020000, 2121300910268222270343391431376, 1766064743985995742202152927181, 1484116609998164407514667077785, 1264237218258254218253165356600, 1084223596455351554281166050000] }
  ]
theorem check_branch1_margin : bernCoverOk poly_branch1_margin 0 1 3 10 leaves_branch1_margin = true := by decide
theorem pos_branch1_margin {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_branch1_margin u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_branch1_margin hlo huB

def den_gd_r : Int := 861797286830944800
def poly_gd_r : List Int := [1945121192274400623, 235896384896742276, -313588516494188260, 61642650176602768, 233814085447436480, -370464038745796800]
def leaves_gd_r : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 33750, bs := [270155721149222308750, 272121524356695161050, 273695341918550278025, 274900289828603885713, 275812092249897883360, 276434049901623137000] }
  ]
theorem check_gd_r : bernCoverOk poly_gd_r 0 1 3 10 leaves_gd_r = true := by decide
theorem pos_gd_r {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_gd_r u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_r hlo huB

def den_gd_sig : Int := 19964227532005268745038603778423355244195699787400310400000
def poly_gd_sig : List Int := [4733571495116763981772554152338756658718929073716613075, 153623458485066128305046597833527135588913604292444795396, -1398719333898952291155813702562043098594997337585710483940, 3214495967525854163034965742537053901027414590621993004000, 5672358299175064344758804579748572640932032175003609704000, -22928875242403538550065208703574952926372226110606843440000, 9138389166014928517767501522297214420744400362911742432000, -7366290725458357548935316780421225985661673367432964480000, 2766913888938382482267049909255422183309918327224956800000]
def leaves_gd_sig : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 850500, bs := [613611119737358293933479241969838826130231546592894287500, 1360391820706429750971900203660595735243006011903389820675, 1524372799217604420028732122617168019941198253219839318875, 1306460053241248186293660357748121549039021682456117344850, 992644955235352900127752336658250780964670194151152606910, 825029328907016472719340756690969653549474393596764464575, 903692589409223355487372103608455572487070176190326564933, 1093296654214582348668180959068928778875891103016417041830, 931856934533099627533331827538666741927346873034662967600] }
  ]
theorem check_gd_sig : bernCoverOk poly_gd_sig 0 1 3 10 leaves_gd_sig = true := by decide
theorem pos_gd_sig {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_gd_sig u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_sig hlo huB

def den_gd_tau : Int := 20646140544909347755093807605320335820883552682043413702774761414319104000
def poly_gd_tau : List Int := [5362449432518828753080529198471971001035251030708314285435549420084715, 124066806792481041915250890030543607852478469104377903972565492929074228, -1097400194971931283824662917132052284731467258957671934370839836535980660, 4098514633275976638253432473129402584942946346766032773735851739633133680, -10144533756723519942026872010104714409312715471998294342274867832028333760, 18201590521687960492560464061515750192576104571993253454814558095837375680, -14679765612741797367291833274549860967628171547224128451309635439294979840, 14831238195072208442329442338501696678750521692327942287111487004013706240, -10034337126262147764011711025473986994847008439888868877453441442782182400, 4468113606051762339835868718372644948306833390150831103271964156593623040, -1924379274001631778513905400852199184922214748688101089007459155460505600, 410016837663180892725966302472447937274701118366205330883713624631296000]
def leaves_gd_tau : List BernLeaf := [
    { A := 0, B := 3, L := 10, S := 1423828125, bs := [43100963160034310322470817245948840993403187939720890282886038934580078125, 70297145204542114474067270061987615862861325983434481045671333926398046875, 83059928220063027792532108332413329327496925372927849607661702616974687500, 86779824929234856251999160541455519719779139026401270555525721052755093750, 84845980126048878060261726446602738470087332245262425684289985357514628125, 79415650794630618503729983060640384513526563325428878524480555104240575000, 71997508194173960357433898024179738714909305905298262337566577649887995000, 63927763533937000061291444983407433201882552903150712522286587859522637725, 56786048892699409533650230431808288691153297338523997733849525596298059825, 52778767240942093303152035344426083766745379037535476571993785348274950789, 55102956815381578152015333073634496470183805084257422608569602497186170200, 68291130623566659201951911018594918622532782345157401538790154728421185500] }
  ]
theorem check_gd_tau : bernCoverOk poly_gd_tau 0 1 3 10 leaves_gd_tau = true := by decide
theorem pos_gd_tau {K : Type u} [OrderedField K] {u : K}
    (hu0 : 0 ≤ u) (huB : u ≤ ofInt K 3 / ofInt K 10) :
    0 < evalIPoly K poly_gd_tau u := by
  have hlo : ofInt K 0 / ofInt K 1 ≤ u := by rw [zero_div_one_eq_zero]; exact hu0
  exact bernCover_sound check_gd_tau hlo huB

def c1Den : Int := 677396278996896280215702000
def c1Poly : List Int := [1218174203525989085806966900, -757529403786182128274937148, 687087538469322875241911125, -353824164653529515395392800]

private def pS_scaled : List Int := [7, 10]  -- s * 10
private def pS2_scaled : List Int := ipolyMul pS_scaled pS_scaled  -- s^2 * 100
private def p1pS2_scaled : List Int := ipolyAdd [100] pS2_scaled  -- (1 + s^2) * 100
private def p1mS2_scaled : List Int := ipolySub [100] pS2_scaled  -- (1 - s^2) * 100
private def p2pS2_scaled : List Int := ipolyAdd [200] pS2_scaled  -- (2 + s^2) * 100

theorem alg_id_c1_sum :
    ipolyEq (ipolyScale 2 c1Poly)
      (ipolyAdd (ipolyAdd (ipolyScale 112592383188965350 poly_v0)
        (ipolyScale 10403883156139000 poly_v1))
        (ipolyScale 621785494297075192 poly_v2)) = true := by decide

theorem alg_id_f_balance :
    ipolyEq (ipolyScale 1 poly_lam2)
      (ipolyAdd (ipolyAdd (ipolyAdd (ipolySub [924188130925663434885622881456000] (ipolyScale 155630506333543002450975 poly_lam0))
        (ipolyScale 1555756975407562362248000 poly_lam1))
        (ipolyScale 86482892831119305869920 poly_lam3))
        (ipolyScale 285588380317529852785248 poly_lam5)) = true ∧
    ipolyEq (ipolyScale 35621231 poly_cf)
      (ipolySub (ipolySub (ipolyScale 155630506333543002450975 poly_lam0)
        (ipolyScale 1555756975407562362248000 poly_lam1))
        (ipolyScale 142794190158764926392624 poly_lam5)) = true ∧
    ipolyEq (ipolyAdd (ipolyScale 35621231 poly_cf)
      (ipolyScale 35621231 poly_one_minus_cf)) [924188130925663434885622881456000] = true := by decide

theorem alg_id_branch1 :
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul p1pS2_scaled c1Poly) (ipolyScale 677396278996896280215702000 p2pS2_scaled)))
      (ipolyScale 1 poly_branch1_margin) = true := by decide

theorem alg_id_gd_r :
    ipolyEq (ipolyScale 2 poly_gd_r)
      (ipolyScale 1
        (ipolyAdd (ipolyScale (2 * pivotDen) p1mS2_scaled)
          (ipolyScale 2 (ipolyMul pS2_scaled pivotPoly)))) = true := by decide

theorem alg_id_gd_sig :
    ipolyEq (ipolyScale 3 poly_gd_sig)
      (ipolyAdd
        (ipolySub
          (ipolySub [-239570730384063224940463245341080262930348397448803724800000]
            (ipolyScale 884160194749021123335827215056 (ipolyMul c1Poly p1mS2_scaled)))
          (ipolyScale 2016060354157429405403875 (ipolyMul pS2_scaled (ipolyPow pivotPoly 2))))
        (ipolyScale 8064241416629717621615500 (ipolyMul poly_gd_r pivotPoly))) = true := by decide

theorem alg_id_gd_tau :
    ipolyEq (ipolyScale 1 poly_gd_tau)
      (ipolySub (ipolyScale 60957348556690093715293885442101073285221192704 c1Poly)
        (ipolyScale 80642414166297176216155 (ipolyMul poly_gd_r (ipolyPow pivotPoly 2)))) = true := by decide

def PScale : Int := 17803715907602374200665145953501692048583593686840
def P0S : List Int := ipolyScale 333022818224605736725194145337708261442 P0Poly
def P1S : List Int := ipolyScale 7853683109412629892432294356631171411780 P1Poly
def P2S : List Int := ipolyScale 1281586867447672623287033090273532025130 P2Poly
def P3S : List Int := ipolyScale 272116145318583942806989703835283324270 P3Poly
def P4S : List Int := ipolyScale 592165906521890291556224087596896623313 P4Poly
def P5S : List Int := ipolyScale 64973734859475448423328614244943875225752 P5Poly
theorem alg_id_P_minors :
    ipolyEq (ipolyScale 1 P0S) (ipolyScale 333022818224605736725194145337708261442 poly_P_d1) = true ∧
    ipolyEq (ipolyScale 1 (ipolySub (ipolyMul P0S P3S) (ipolyMul P1S P1S)))
      (ipolyScale 70536471309223163475742753569876452214269113583138611440540 poly_P_d2) = true ∧
    ipolyEq (ipolyScale 1
      (ipolyAdd (ipolySub
        (ipolyMul P0S (ipolySub (ipolyMul P3S P5S) (ipolyMul P4S P4S)))
        (ipolyMul P1S (ipolySub (ipolyMul P1S P5S) (ipolyMul P4S P2S))))
        (ipolyMul P2S (ipolySub (ipolyMul P1S P4S) (ipolyMul P3S P2S)))))
      (ipolyScale 1620477329140967139492422328469469867663405256189019914865857690818 poly_P_d3) = true := by decide

def c1Eval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K c1Poly u / ofInt K c1Den

def alphaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K alphaPoly u / ofInt K alphaDen

def betaEval {K : Type u} [OrderedField K] (u : K) : K :=
  evalIPoly K betaPoly u / ofInt K betaDen

theorem patch_beats_gd {K : Type u} [OrderedField K] {s : K}
    (hlo : ofInt K 7 / ofInt K 10 ≤ s)
    (hhi : s ≤ ofInt K 1 / ofInt K 1) :
    let u := s - ofInt K 7 / ofInt K 10
    0 < evalIPoly K poly_P_d1 u ∧ 0 < evalIPoly K poly_P_d2 u ∧ 0 < evalIPoly K poly_P_d3 u ∧
    0 < evalIPoly K poly_S_d1 u ∧ 0 < evalIPoly K poly_S_d2 u ∧
    0 < evalIPoly K poly_S_d3 u ∧ 0 < evalIPoly K poly_S_d4 u ∧
    (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1Eval u) := by
  intro u
  have hu0 : 0 ≤ u := sub_nonneg.mpr hlo
  have huB : u ≤ ofInt K 3 / ofInt K 10 := by
    have hdiff := add_le_add_right hhi (-(ofInt K 7 / ofInt K 10))
    rw [← OrderedField.sub_eq_add_neg, ← OrderedField.sub_eq_add_neg] at hdiff
    have heq : ofInt K 1 / ofInt K 1 - ofInt K 7 / ofInt K 10 = ofInt K 3 / ofInt K 10 := by
      rw [OrderedField.sub_eq_add_neg, neg_div (ne_of_gt (ofInt_pos (by decide))),
          div_add_div (ne_of_gt (ofInt_pos (by decide))) (ne_of_gt (ofInt_pos (by decide)))]
      rw [div_eq_div_iff (mul_ne_zero (ne_of_gt (ofInt_pos (by decide))) (ne_of_gt (ofInt_pos (by decide)))) (ne_of_gt (ofInt_pos (by decide)))]
      simp only [← ofInt_neg, ← ofInt_mul, ← ofInt_add]; exact congrArg (ofInt K) (by decide)
    rw [heq] at hdiff; exact hdiff
  have hP1 := pos_P_d1 hu0 huB; have hP2 := pos_P_d2 hu0 huB; have hP3 := pos_P_d3 hu0 huB
  have hS1 := pos_S_d1 hu0 huB; have hS2 := pos_S_d2 hu0 huB
  have hS3 := pos_S_d3 hu0 huB; have hS4 := pos_S_d4 hu0 huB
  have hb1p := pos_branch1_margin hu0 huB
  have hrp := pos_gd_r hu0 huB; have hsigp := pos_gd_sig hu0 huB; have htaup := pos_gd_tau hu0 huB
  refine ⟨hP1, hP2, hP3, hS1, hS2, hS3, hS4, ?_⟩
  -- Evaluate scaled s = s_lo + u:
  have hsld : (0 : K) < ofInt K 10 := ofInt_pos (by decide)
  have hs_ev : evalIPoly K pS_scaled u = ofInt K 10 * s := by
    simp only [pS_scaled, evalIPoly, mul_zero, add_zero, u, OrderedField.sub_eq_add_neg]
    rw [right_distrib, neg_mul, div_mul_cancel _ (ne_of_gt hsld), OrderedField.mul_comm s]
    have hre : ofInt K 7 + (ofInt K 10 * s + -(ofInt K 7)) =
        ofInt K 10 * s + (ofInt K 7 + -(ofInt K 7)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, add_zero]
  have hs2_ev : evalIPoly K pS2_scaled u = ofInt K 100 * (s * s) := by
    simp only [pS2_scaled, evalIPoly_mul, hs_ev]
    have hsq : ofInt K 100 = ofInt K 10 * ofInt K 10 := by rw [← ofInt_mul]; rfl
    rw [hsq]; ac_rfl
  have h1ps2_ev : evalIPoly K p1pS2_scaled u = ofInt K 100 * (1 + s * s) := by
    simp only [p1pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero]
    rw [OrderedField.left_distrib, mul_one]
  have h1ms2_ev : evalIPoly K p1mS2_scaled u = ofInt K 100 * (1 - s * s) := by
    simp only [p1mS2_scaled, evalIPoly_sub, hs2_ev, evalIPoly, mul_zero, add_zero]
    rw [left_distrib_sub, mul_one]
  have h2ps2_ev : evalIPoly K p2pS2_scaled u = ofInt K 100 * (twoK K + s * s) := by
    simp only [p2pS2_scaled, evalIPoly_add, hs2_ev, evalIPoly, mul_zero, add_zero]
    have h2s : ofInt K 200 = ofInt K 100 * twoK K := by
      have h2 : ofInt K 2 = twoK K := ofNat_two_eq_twoK; rw [← h2, ← ofInt_mul]; rfl
    rw [h2s, OrderedField.left_distrib]
  have hq0 : -(s * s) ≤ 0 := by have h := neg_le_neg (sq_nonneg s); rw [neg_zero] at h; exact h
  have hc1d : (0 : K) < ofInt K c1Den := ofInt_pos (by decide)
  have hsld2 : (0 : K) < ofInt K 100 := ofInt_pos (by decide)
  have hb1 : twoK K - (-(s * s)) < (1 - (-(s * s))) * c1Eval u := by
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_branch1 u
    simp only [evalIPoly_scale, evalIPoly_sub, evalIPoly_mul, h1ps2_ev, h2ps2_ev] at hid
    have hpos : 0 < ofInt K 1 * evalIPoly K poly_branch1_margin u :=
      OrderedField.mul_pos (ofInt_pos (by decide)) hb1p
    rw [← hid] at hpos
    have hsub := pos_of_mul_pos_left (ofInt_pos (K := K) (by decide : (0 : Int) < 1)) hpos
    have hlt := sub_pos.mp hsub
    have hrew1 : twoK K - (-(s * s)) = twoK K + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    have hrew2 : 1 - (-(s * s)) = 1 + s * s := by rw [OrderedField.sub_eq_add_neg, neg_neg]
    rw [hrew1, hrew2]; unfold c1Eval
    have hsc : (0 : K) < ofInt K 100 * ofInt K c1Den := OrderedField.mul_pos hsld2 hc1d
    have hm : (twoK K + s * s) * (ofInt K 100 * ofInt K c1Den) < ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 100 * ofInt K c1Den) := by
      have hL : (twoK K + s * s) * (ofInt K 100 * ofInt K c1Den) = ofInt K c1Den * (ofInt K 100 * (twoK K + s * s)) := by ac_rfl
      have hR : ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 100 * ofInt K c1Den) = ofInt K 100 * (1 + s * s) * evalIPoly K c1Poly u := by
        have ha : ((1 + s * s) * (evalIPoly K c1Poly u / ofInt K c1Den)) * (ofInt K 100 * ofInt K c1Den) = ofInt K 100 * (1 + s * s) * ((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
      rw [hL, hR]; exact hlt
    have hsd := sub_pos.mpr hm; rw [← right_distrib_sub] at hsd
    exact sub_pos.mp (pos_of_mul_pos_left hsc (by rw [OrderedField.mul_comm]; exact hsd))
  let h0 := evalIPoly K pivotPoly u / ofInt K pivotDen
  let r := evalIPoly K poly_gd_r u / ofInt K den_gd_r
  let sig := evalIPoly K poly_gd_sig u / ofInt K den_gd_sig
  let tau := evalIPoly K poly_gd_tau u / ofInt K den_gd_tau
  have hpivd : (0 : K) < ofInt K pivotDen := ofInt_pos (by decide)
  have hrd : (0 : K) < ofInt K den_gd_r := ofInt_pos (by decide)
  have hsigd : (0 : K) < ofInt K den_gd_sig := ofInt_pos (by decide)
  have htaud : (0 : K) < ofInt K den_gd_tau := ofInt_pos (by decide)
  have hr_pos : 0 < r := div_pos hrp hrd
  have hsig_pos : 0 < sig := div_pos hsigp hsigd
  have htau_pos : 0 < tau := div_pos htaup htaud
  have h1pq : 1 + -(s * s) = 1 - s * s := (OrderedField.sub_eq_add_neg _ _).symm
  have h2eq : ofInt K 2 = twoK K := ofNat_two_eq_twoK
  have hr_eq : r = twoK K * (1 + -(s * s)) + twoK K * -(-(s * s)) * h0 := by
    rw [h1pq, neg_neg]
    have hLr : (0 : K) < ofInt K 1723594573661889600 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLr)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_r u
    simp only [evalIPoly_scale, evalIPoly_add, evalIPoly_mul, h1ms2_ev, hs2_ev] at hid
    dsimp only [r, h0]; rw [right_distrib]
    have hL : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K 1723594573661889600 = ofInt K 2 * evalIPoly K poly_gd_r u := by
      have hf : ofInt K 1723594573661889600 = ofInt K den_gd_r * ofInt K 2 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hrd), OrderedField.mul_comm]
    have hf2 : ofInt K 1723594573661889600 = ofInt K 1 * (ofInt K 100 * ofInt K pivotDen) := by
      rw [← ofInt_mul, ← ofInt_mul]; rfl
    have hR1 : twoK K * (1 - s * s) * ofInt K 1723594573661889600 = ofInt K 1 * (ofInt K (2 * pivotDen) * (ofInt K 100 * (1 - s * s))) := by
      rw [hf2, ofInt_mul, h2eq]; ac_rfl
    have hR2 : twoK K * (s * s) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K 1723594573661889600 = ofInt K 1 * (ofInt K 2 * (ofInt K 100 * (s * s) * evalIPoly K pivotPoly u)) := by
      rw [hf2, h2eq]
      have ha : twoK K * (s * s) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * (ofInt K 1 * (ofInt K 100 * ofInt K pivotDen)) =
          ofInt K 1 * (twoK K * (ofInt K 100 * (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hR1, hR2, ← OrderedField.left_distrib]; exact hid
  have hsig_eq : sig = -(ofNat K 4 + c1Eval u * (1 + -(s * s))) - -(-(s * s)) * (h0 * h0) + twoK K * r * h0 := by
    rw [h1pq, neg_neg]
    have hLs : (0 : K) < ofInt K 59892682596015806235115811335270065732587099362200931200000 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLs)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_sig u
    simp only [evalIPoly_scale, evalIPoly_add, evalIPoly_sub, evalIPoly_mul, evalIPoly_pow, h1ms2_ev, hs2_ev, kpow, mul_one, evalIPoly, mul_zero, add_zero] at hid
    dsimp only [sig, c1Eval, h0, r]
    conv => rhs; rw [right_distrib, right_distrib_sub, neg_add, right_distrib, neg_mul, neg_mul]
    have hL : (evalIPoly K poly_gd_sig u / ofInt K den_gd_sig) * ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K 3 * evalIPoly K poly_gd_sig u := by
      have hf : ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K den_gd_sig * ofInt K 3 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hsigd), OrderedField.mul_comm]
    have hT0 : -(ofNat K 4 * ofInt K 59892682596015806235115811335270065732587099362200931200000) = ofInt K (-239570730384063224940463245341080262930348397448803724800000) := by
      have h4 : ofInt K (-239570730384063224940463245341080262930348397448803724800000) = -(ofNat K 4 * ofInt K 59892682596015806235115811335270065732587099362200931200000) := by
        have hs : (-239570730384063224940463245341080262930348397448803724800000 : Int) = -(4 * 59892682596015806235115811335270065732587099362200931200000) := rfl
        rw [hs, ofInt_neg, ofInt_mul]; rfl
      exact h4.symm
    have hT1 : (evalIPoly K c1Poly u / ofInt K c1Den) * (1 - s * s) * ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K 884160194749021123335827215056 * (evalIPoly K c1Poly u * (ofInt K 100 * (1 - s * s))) := by
      have hf : ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K 884160194749021123335827215056 * (ofInt K 100 * ofInt K c1Den) := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (evalIPoly K c1Poly u / ofInt K c1Den) * (1 - s * s) * (ofInt K 884160194749021123335827215056 * (ofInt K 100 * ofInt K c1Den)) =
          ofInt K 884160194749021123335827215056 * (((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) * (ofInt K 100 * (1 - s * s))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
    have hT2 : (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K 2016060354157429405403875 * (ofInt K 100 * (s * s) * (evalIPoly K pivotPoly u * evalIPoly K pivotPoly u)) := by
      have hf : ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K 2016060354157429405403875 * (ofInt K 100 * (ofInt K pivotDen * ofInt K pivotDen)) := by rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (s * s) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * (ofInt K 2016060354157429405403875 * (ofInt K 100 * (ofInt K pivotDen * ofInt K pivotDen))) =
          ofInt K 2016060354157429405403875 * (ofInt K 100 * (s * s) * (((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hpivd)]
    have hT3 : twoK K * (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K 8064241416629717621615500 * (evalIPoly K poly_gd_r u * evalIPoly K pivotPoly u) := by
      have hf : ofInt K 59892682596015806235115811335270065732587099362200931200000 = ofInt K 4032120708314858810807750 * (ofInt K den_gd_r * ofInt K pivotDen) := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      have h2k : ofInt K 8064241416629717621615500 = twoK K * ofInt K 4032120708314858810807750 := by rw [← h2eq, ← ofInt_mul]; rfl
      rw [hf, h2k]
      have ha : twoK K * (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * (evalIPoly K pivotPoly u / ofInt K pivotDen) * (ofInt K 4032120708314858810807750 * (ofInt K den_gd_r * ofInt K pivotDen)) =
          twoK K * ofInt K 4032120708314858810807750 * (((evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen)) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hrd), div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hT0, hT1, hT2, hT3, ← OrderedField.sub_eq_add_neg]; exact hid
  have htau_eq : tau = twoK K * c1Eval u - r * (h0 * h0) := by
    have hLt : (0 : K) < ofInt K 20646140544909347755093807605320335820883552682043413702774761414319104000 := ofInt_pos (by decide)
    apply mul_right_cancel (ne_of_gt hLt)
    have hid := evalIPoly_eq_of_ipolyEq (K := K) alg_id_gd_tau u
    simp only [evalIPoly_scale, evalIPoly_sub, evalIPoly_mul, evalIPoly_pow, kpow, mul_one] at hid
    dsimp only [tau, c1Eval, r, h0]; conv => rhs; rw [right_distrib_sub]
    have hL : (evalIPoly K poly_gd_tau u / ofInt K den_gd_tau) * ofInt K 20646140544909347755093807605320335820883552682043413702774761414319104000 = ofInt K 1 * evalIPoly K poly_gd_tau u := by
      have hf : ofInt K 20646140544909347755093807605320335820883552682043413702774761414319104000 = ofInt K den_gd_tau * ofInt K 1 := by rw [← ofInt_mul]; rfl
      rw [hf, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt htaud), OrderedField.mul_comm]
    have hR1 : twoK K * (evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K 20646140544909347755093807605320335820883552682043413702774761414319104000 = ofInt K 60957348556690093715293885442101073285221192704 * evalIPoly K c1Poly u := by
      have hf : ofInt K 20646140544909347755093807605320335820883552682043413702774761414319104000 = ofInt K 30478674278345046857646942721050536642610596352 * ofInt K c1Den := by rw [← ofInt_mul]; rfl
      have h2k : ofInt K 60957348556690093715293885442101073285221192704 = twoK K * ofInt K 30478674278345046857646942721050536642610596352 := by rw [← h2eq, ← ofInt_mul]; rfl
      rw [hf, h2k]
      have ha : twoK K * (evalIPoly K c1Poly u / ofInt K c1Den) * (ofInt K 30478674278345046857646942721050536642610596352 * ofInt K c1Den) =
          twoK K * ofInt K 30478674278345046857646942721050536642610596352 * ((evalIPoly K c1Poly u / ofInt K c1Den) * ofInt K c1Den) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hc1d)]
    have hR2 : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * ofInt K 20646140544909347755093807605320335820883552682043413702774761414319104000 = ofInt K 80642414166297176216155 * (evalIPoly K poly_gd_r u * (evalIPoly K pivotPoly u * evalIPoly K pivotPoly u)) := by
      have hf : ofInt K 20646140544909347755093807605320335820883552682043413702774761414319104000 = ofInt K 80642414166297176216155 * (ofInt K den_gd_r * (ofInt K pivotDen * ofInt K pivotDen)) := by rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]; rfl
      rw [hf]
      have ha : (evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * (evalIPoly K pivotPoly u / ofInt K pivotDen)) * (ofInt K 80642414166297176216155 * (ofInt K den_gd_r * (ofInt K pivotDen * ofInt K pivotDen))) =
          ofInt K 80642414166297176216155 * (((evalIPoly K poly_gd_r u / ofInt K den_gd_r) * ofInt K den_gd_r) * (((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen) * ((evalIPoly K pivotPoly u / ofInt K pivotDen) * ofInt K pivotDen))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hrd), div_mul_cancel _ (ne_of_gt hpivd)]
    rw [hL, hR1, hR2]; exact hid
  exact gd_all_h_dom_cubic hq0 hb1 hr_pos hsig_pos htau_pos hr_eq hsig_eq htau_eq

def patchData : HB1PatchData := {
  sLoNum := sLoNum, sLoDen := sLoDen,
  alphaDen := alphaDen, alphaPoly := alphaPoly, betaDen := betaDen, betaPoly := betaPoly,
  P0Den := P0Den, P0Poly := P0Poly, P1Den := P1Den, P1Poly := P1Poly,
  P2Den := P2Den, P2Poly := P2Poly, P3Den := P3Den, P3Poly := P3Poly,
  P4Den := P4Den, P4Poly := P4Poly, P5Den := P5Den, P5Poly := P5Poly,
  den_lam0 := den_lam0, poly_lam0 := poly_lam0, den_lam1 := den_lam1, poly_lam1 := poly_lam1,
  den_lam2 := den_lam2, poly_lam2 := poly_lam2, den_lam3 := den_lam3, poly_lam3 := poly_lam3,
  den_lam5 := den_lam5, poly_lam5 := poly_lam5,
  den_v0 := den_v0, poly_v0 := poly_v0, den_v1 := den_v1, poly_v1 := poly_v1, den_v2 := den_v2, poly_v2 := poly_v2,
  den_cf := den_cf, poly_cf := poly_cf, den_one_minus_cf := den_one_minus_cf, poly_one_minus_cf := poly_one_minus_cf,
  c1Den := c1Den, c1Poly := c1Poly,
  den_P_d1 := den_P_d1, poly_P_d1 := poly_P_d1, den_P_d2 := den_P_d2, poly_P_d2 := poly_P_d2, den_P_d3 := den_P_d3, poly_P_d3 := poly_P_d3,
  den_S_d1 := den_S_d1, poly_S_d1 := poly_S_d1, den_S_d2 := den_S_d2, poly_S_d2 := poly_S_d2,
  den_S_d3 := den_S_d3, poly_S_d3 := poly_S_d3, den_S_d4 := den_S_d4, poly_S_d4 := poly_S_d4,
  L_P := 17803715907602374200665145953501692048583593686840,
  L_plv := 839048838775410096537852180542839920367075741452977309782525211615552541054576000,
  L_fb := 924188130925663434885622881456000,
  L_c1 := 1354792557993792560431404000
}

theorem check_reconstruct : hb1PatchReconstructOk patchData = true := by decide

theorem patch_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {s : K} (hsLo : ofInt K 7 / ofInt K 10 ≤ s) (hsHi : s ≤ 1)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M : Nat)
    (hlb : DescentLBUpTo f g x f_star (M + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1))
    (hhb : ∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
      InnerSpace.smul (-(alphaEval (s - ofInt K 7 / ofInt K 10))) (g (x (k + 1))) +
      InnerSpace.smul (betaEval (s - ofInt K 7 / ofInt K 10)) (x (k + 1) - x k))
    (hgmin : ∀ k : Nat, k ≤ M + 1 → gmin ≤ nsq (g (x k))) :
    (1 + c1Eval (s - ofInt K 7 / ofInt K 10) * ofNat K M) * gmin ≤
      twoK K * hb1ContPot
        (evalIPoly K poly_cf (s - ofInt K 7 / ofInt K 10) / ofInt K den_cf)
        (evalIPoly K P0Poly (s - ofInt K 7 / ofInt K 10) / ofInt K P0Den)
        (evalIPoly K P1Poly (s - ofInt K 7 / ofInt K 10) / ofInt K P1Den)
        (evalIPoly K P2Poly (s - ofInt K 7 / ofInt K 10) / ofInt K P2Den)
        (evalIPoly K P3Poly (s - ofInt K 7 / ofInt K 10) / ofInt K P3Den)
        (evalIPoly K P4Poly (s - ofInt K 7 / ofInt K 10) / ofInt K P4Den)
        (evalIPoly K P5Poly (s - ofInt K 7 / ofInt K 10) / ofInt K P5Den)
        f g x f_star 0 := by
  let u : K := s - ofInt K 7 / ofInt K 10
  have hu0 : 0 ≤ u := sub_nonneg.mpr hsLo
  have h710_pos : (0 : K) < ofInt K 7 / ofInt K 10 := div_pos (ofInt_pos (by decide)) (ofInt_pos (by decide))
  have hs0 : 0 < s := lt_of_lt_of_le h710_pos hsLo
  have huB : u ≤ ofInt K 3 / ofInt K 10 := by
    have hsub : (1 : K) - ofInt K 7 / ofInt K 10 = ofInt K 3 / ofInt K 10 := by
      have h10 : ofInt K 10 ≠ (0 : K) := ne_of_gt (ofInt_pos (by decide))
      apply mul_right_cancel h10
      rw [right_distrib_sub, OrderedField.one_mul, div_mul_cancel _ h10, div_mul_cancel _ h10, ← ofInt_sub]; rfl
    rw [← hsub]; simp only [u, OrderedField.sub_eq_add_neg]; exact add_le_add hsHi (OrderedField.le_refl _)
  have hs_eq : s = ofInt K patchData.sLoNum / ofInt K patchData.sLoDen + u := by
    change s = ofInt K 7 / ofInt K 10 + (s - ofInt K 7 / ofInt K 10)
    rw [OrderedField.add_comm, sub_add_cancel]
  exact hb1Patch_trajectory_with_lb patchData check_reconstruct hs0 hs_eq
    (pos_lam0 hu0 huB) (pos_lam1 hu0 huB) (pos_lam2 hu0 huB) (pos_lam3 hu0 huB) (pos_lam5 hu0 huB)
    (pos_cf hu0 huB) (pos_one_minus_cf hu0 huB)
    (pos_v0 hu0 huB) (pos_v1 hu0 huB) (pos_v2 hu0 huB)
    (pos_P_d1 hu0 huB) (pos_P_d2 hu0 huB) (pos_P_d3 hu0 huB)
    (pos_S_d1 hu0 huB) (pos_S_d2 hu0 huB) (pos_S_d3 hu0 huB) (pos_S_d4 hu0 huB)
    M hlb hinterp hhb hgmin

end Patch3

/-! ### Master Continuum Theorem II (`∀ q ∈ [-1, 0)` — ZERO GAP!) -/

/-- **Continuum Theorem II (Zero-Gap Full Continuum `q ∈ [-1, 0)`)**:
    For EVERY `[OrderedField K]` and EVERY `s ∈ K` with `0 < s ≤ 1` (covering EVERY
    `q = -s^2 ∈ [-1, 0)` with ZERO GAP via the 4 abutting patches `(0, 1/7] ∪ [1/7, 1/3] ∪
    [1/3, 7/10] ∪ [7/10, 1]`), there exist explicit Heavy-Ball parameters `(α, β)` and a
    strictly positive-definite Lyapunov certificate (`P ≻ 0`, `S_step ≻ 0`) whose certified
    asymptotic slope `c1` strictly beats `gdOptSlope (-s^2) h` for EVERY admissible
    constant-stepsize GD `h ∈ (0, 2/(1 - s^2))`! -/
theorem continuum_all_q_heavy_ball_beats_gd {K : Type u} [OrderedField K] {s : K}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (α β c1 : K),
      (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1) ∧
      (α = Patch0.alphaEval s ∧ β = Patch0.betaEval s ∧ c1 = Patch0.c1Eval s ∨
       α = Patch1.alphaEval (s - ofInt K 1 / ofInt K 7) ∧ β = Patch1.betaEval (s - ofInt K 1 / ofInt K 7) ∧ c1 = Patch1.c1Eval (s - ofInt K 1 / ofInt K 7) ∨
       α = Patch2.alphaEval (s - ofInt K 1 / ofInt K 3) ∧ β = Patch2.betaEval (s - ofInt K 1 / ofInt K 3) ∧ c1 = Patch2.c1Eval (s - ofInt K 1 / ofInt K 3) ∨
       α = Patch3.alphaEval (s - ofInt K 7 / ofInt K 10) ∧ β = Patch3.betaEval (s - ofInt K 7 / ofInt K 10) ∧ c1 = Patch3.c1Eval (s - ofInt K 7 / ofInt K 10)) := by
  rcases OrderedField.le_total s (ofInt K 1 / ofInt K 7) with h0 | h0g
  · have hp := Patch0.patch_beats_gd hs0 h0
    exact ⟨Patch0.alphaEval s, Patch0.betaEval s, Patch0.c1Eval s, hp.2.2.2.2.2.2.2, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · rcases OrderedField.le_total s (ofInt K 1 / ofInt K 3) with h1 | h1g
    · have hp := Patch1.patch_beats_gd h0g h1
      exact ⟨Patch1.alphaEval (s - ofInt K 1 / ofInt K 7), Patch1.betaEval (s - ofInt K 1 / ofInt K 7), Patch1.c1Eval (s - ofInt K 1 / ofInt K 7), hp.2.2.2.2.2.2.2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · rcases OrderedField.le_total s (ofInt K 7 / ofInt K 10) with h2 | h2g
      · have hp := Patch2.patch_beats_gd h1g h2
        exact ⟨Patch2.alphaEval (s - ofInt K 1 / ofInt K 3), Patch2.betaEval (s - ofInt K 1 / ofInt K 3), Patch2.c1Eval (s - ofInt K 1 / ofInt K 3), hp.2.2.2.2.2.2.2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
      · have h1eq : (1 : K) = ofInt K 1 / ofInt K 1 := by
          have hne := ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))
          apply mul_right_cancel hne; rw [div_mul_cancel _ hne, ofInt_one, OrderedField.one_mul]
        have hs1' : s ≤ ofInt K 1 / ofInt K 1 := by rw [← h1eq]; exact hs1
        have hp := Patch3.patch_beats_gd h2g hs1'
        exact ⟨Patch3.alphaEval (s - ofInt K 7 / ofInt K 10), Patch3.betaEval (s - ofInt K 7 / ofInt K 10), Patch3.c1Eval (s - ofInt K 7 / ofInt K 10), hp.2.2.2.2.2.2.2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

/-- **End-to-End Continuum Theorem II (Full Trajectory Guarantee on `∀ q ∈ [-1, 0)` — ZERO GAP!)**:
    For EVERY `[OrderedField K]`, EVERY `[InnerSpace K E]`, and EVERY `s ∈ K` with `0 < s ≤ 1`
    (covering EVERY `q = -s² ∈ [-1, 0)` with ZERO GAP via the 4 abutting patches), there exist
    explicit Heavy-Ball parameters `(α, β)`, certified slope `c1`, and Lyapunov weights
    `(cf, P0..P5)` such that:
    1. `c1` strictly beats `gdOptSlope (-s²) h` for EVERY admissible constant-stepsize GD `h`, AND
    2. For EVERY objective `f` on `ℱ_{-s², 1}` satisfying `DescentLB` and `SmoothHypoconvexInterp`,
       EVERY Heavy-Ball trajectory `x` generated by `(α, β)`, EVERY lower bound `gmin ≤ ‖g(x_k)‖²`,
       and EVERY `M : Nat`,
       `(1 + c1 * M) * gmin ≤ 2 * V_0`. -/
theorem continuum_all_q_heavy_ball_trajectory {K : Type u} {E : Type v}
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
          twoK K * hb1ContPot cf P0 P1 P2 P3 P4 P5 f g x f_star 0) := by
  rcases OrderedField.le_total s (ofInt K 1 / ofInt K 7) with h0 | h0g
  · have hp := Patch0.patch_beats_gd hs0 h0
    refine ⟨Patch0.alphaEval s, Patch0.betaEval s, Patch0.c1Eval s,
      evalIPoly K Patch0.poly_cf s / ofInt K Patch0.den_cf,
      evalIPoly K Patch0.P0Poly s / ofInt K Patch0.P0Den,
      evalIPoly K Patch0.P1Poly s / ofInt K Patch0.P1Den,
      evalIPoly K Patch0.P2Poly s / ofInt K Patch0.P2Den,
      evalIPoly K Patch0.P3Poly s / ofInt K Patch0.P3Den,
      evalIPoly K Patch0.P4Poly s / ofInt K Patch0.P4Den,
      evalIPoly K Patch0.P5Poly s / ofInt K Patch0.P5Den,
      hp.2.2.2.2.2.2.2, ?_⟩
    intro f g x f_star gmin M hlb hinterp hhb hgmin
    exact Patch0.patch_trajectory_with_lb hs0 h0 M hlb hinterp hhb hgmin
  · rcases OrderedField.le_total s (ofInt K 1 / ofInt K 3) with h1 | h1g
    · have hp := Patch1.patch_beats_gd h0g h1
      let u := s - ofInt K 1 / ofInt K 7
      refine ⟨Patch1.alphaEval u, Patch1.betaEval u, Patch1.c1Eval u,
        evalIPoly K Patch1.poly_cf u / ofInt K Patch1.den_cf,
        evalIPoly K Patch1.P0Poly u / ofInt K Patch1.P0Den,
        evalIPoly K Patch1.P1Poly u / ofInt K Patch1.P1Den,
        evalIPoly K Patch1.P2Poly u / ofInt K Patch1.P2Den,
        evalIPoly K Patch1.P3Poly u / ofInt K Patch1.P3Den,
        evalIPoly K Patch1.P4Poly u / ofInt K Patch1.P4Den,
        evalIPoly K Patch1.P5Poly u / ofInt K Patch1.P5Den,
        hp.2.2.2.2.2.2.2, ?_⟩
      intro f g x f_star gmin M hlb hinterp hhb hgmin
      exact Patch1.patch_trajectory_with_lb h0g h1 M hlb hinterp hhb hgmin
    · rcases OrderedField.le_total s (ofInt K 7 / ofInt K 10) with h2 | h2g
      · have hp := Patch2.patch_beats_gd h1g h2
        let u := s - ofInt K 1 / ofInt K 3
        refine ⟨Patch2.alphaEval u, Patch2.betaEval u, Patch2.c1Eval u,
          evalIPoly K Patch2.poly_cf u / ofInt K Patch2.den_cf,
          evalIPoly K Patch2.P0Poly u / ofInt K Patch2.P0Den,
          evalIPoly K Patch2.P1Poly u / ofInt K Patch2.P1Den,
          evalIPoly K Patch2.P2Poly u / ofInt K Patch2.P2Den,
          evalIPoly K Patch2.P3Poly u / ofInt K Patch2.P3Den,
          evalIPoly K Patch2.P4Poly u / ofInt K Patch2.P4Den,
          evalIPoly K Patch2.P5Poly u / ofInt K Patch2.P5Den,
          hp.2.2.2.2.2.2.2, ?_⟩
        intro f g x f_star gmin M hlb hinterp hhb hgmin
        exact Patch2.patch_trajectory_with_lb h1g h2 M hlb hinterp hhb hgmin
      · have h1eq : (1 : K) = ofInt K 1 / ofInt K 1 := by
          have hne := ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 1))
          apply mul_right_cancel hne; rw [div_mul_cancel _ hne, ofInt_one, OrderedField.one_mul]
        have hs1' : s ≤ ofInt K 1 / ofInt K 1 := by rw [← h1eq]; exact hs1
        have hp := Patch3.patch_beats_gd h2g hs1'
        let u := s - ofInt K 7 / ofInt K 10
        refine ⟨Patch3.alphaEval u, Patch3.betaEval u, Patch3.c1Eval u,
          evalIPoly K Patch3.poly_cf u / ofInt K Patch3.den_cf,
          evalIPoly K Patch3.P0Poly u / ofInt K Patch3.P0Den,
          evalIPoly K Patch3.P1Poly u / ofInt K Patch3.P1Den,
          evalIPoly K Patch3.P2Poly u / ofInt K Patch3.P2Den,
          evalIPoly K Patch3.P3Poly u / ofInt K Patch3.P3Den,
          evalIPoly K Patch3.P4Poly u / ofInt K Patch3.P4Den,
          evalIPoly K Patch3.P5Poly u / ofInt K Patch3.P5Den,
          hp.2.2.2.2.2.2.2, ?_⟩
        intro f g x f_star gmin M hlb hinterp hhb hgmin
        exact Patch3.patch_trajectory_with_lb h2g hs1 M hlb hinterp hhb hgmin

/-- Explicit `finMin` corollary of Continuum Theorem II directly bounding `min_{0 ≤ k ≤ M+1} ‖g(x_k)‖²`
    for EVERY `q = -s² ∈ [-1, 0)` with zero gap and strictly finite-horizon hypotheses on `0..M+1`! -/
theorem continuum_all_q_heavy_ball_trajectory_finMin {K : Type u} {E : Type v}
    [OrderedField K] [InnerSpace K E] {s : K} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (α β c1 cf P0 P1 P2 P3 P4 P5 : K),
      (∀ h : K, 0 < h → (1 + -(s * s)) * h < twoK K → gdOptSlope (-(s * s)) h < c1) ∧
      (∀ (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (M : Nat),
        DescentLBUpTo f g x f_star (M + 1) →
        SmoothHypoconvexInterpUpTo (-(s * s)) f g x (M + 1) →
        (∀ k : Nat, k < M → x (k + 2) - x (k + 1) =
          InnerSpace.smul (-α) (g (x (k + 1))) + InnerSpace.smul β (x (k + 1) - x k)) →
        (1 + c1 * ofNat K M) * finMin (fun k => nsq (g (x k))) (M + 1) ≤
          twoK K * hb1ContPot cf P0 P1 P2 P3 P4 P5 f g x f_star 0) := by
  obtain ⟨α, β, c1, cf, P0, P1, P2, P3, P4, P5, hdom, htraj⟩ :=
    continuum_all_q_heavy_ball_trajectory (E := E) hs0 hs1
  exact ⟨α, β, c1, cf, P0, P1, P2, P3, P4, P5, hdom,
    fun f g x f_star M hlb hinterp hhb =>
      htraj f g x f_star (finMin (fun k => nsq (g (x k))) (M + 1)) M hlb hinterp hhb
        (finMin_le (fun k => nsq (g (x k))) (M + 1))⟩

end NonconvexCyclicPEP.ContinuumHeavyBall
