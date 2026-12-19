import NonconvexCyclicPEP.SmoothClass

/-!
# Pure-Kernel Discrete Periodic PEP Certificate Engine

Provides sound pure-kernel reflection theorems lifting exact rational / integer-scaled
decidable certificate checks to EVERY `[OrderedField K]` and `[InnerSpace K E]`:
1. `gdDomRat_sound`: exact rational cubic SOS proving `∀ h ∈ (0, 2/(1+q)), gdOptSlope q h < c1`.
2. `crossoverRat_sound`: exact integer crossover theorem proving `∀ N ≥ N0, ∀ h, 1 + gdOptSlope q h * N < c0_lb + c1 * N`.
3. `matFactor_sound`: exact integer-scaled `Wᵀ D W` factored PSD theorem (from exact rational
   pivoted `L D Lᵀ`) proving `∀ z : Fin d → E, 0 ≤ quadMat d M z`.
4. Exact rational periodic GD and periodic Heavy-Ball matrix assembly & `f`-balance verifiers.
-/

namespace NonconvexCyclicPEP

/-! ## Section 1: Exact Rational Cubic GD-Dominance & Crossover Reflection -/

def qdivPos (a b : QRat) : QRat :=
  QRat.norm ⟨a.num * Int.ofNat b.den, a.den * b.num.natAbs⟩

theorem QRat.toField_div_pos {K : Type u} [OrderedField K] {a b : QRat}
    (ha : 0 < a.den) (hb : 0 < b.den) (hbn : 0 < b.num) :
    QRat.toField K (qdivPos a b) = QRat.toField K a / QRat.toField K b := by
  have hb_abs : 0 < b.num.natAbs := by omega
  have hb_val : Int.ofNat b.num.natAbs = b.num := by
    cases hb_eq : b.num with
    | ofNat k => rfl
    | negSucc _ => rw [hb_eq] at hbn; exact absurd hbn (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _)))
  unfold qdivPos
  rw [QRat.toField_norm _ (Nat.mul_pos ha hb_abs)]
  unfold QRat.toField
  have hbK : (0 : K) < NonconvexCyclicPEP.ofInt K b.num / ofNat K b.den := div_pos (ofInt_pos hbn) (ofNat_pos hb)
  apply mul_right_cancel (ne_of_gt hbK)
  rw [div_mul_cancel _ (ne_of_gt hbK), div_mul_div (ofNat_ne_zero (Nat.mul_pos ha hb_abs)) (ofNat_ne_zero hb),
      div_eq_div_iff (mul_ne_zero (ofNat_ne_zero (Nat.mul_pos ha hb_abs)) (ofNat_ne_zero hb)) (ofNat_ne_zero ha)]
  rw [ofInt_mul, ofNat_mul]
  have hbnK : ofNat K b.num.natAbs = NonconvexCyclicPEP.ofInt K b.num := by
    have := congrArg (NonconvexCyclicPEP.ofInt K) hb_val; exact this
  have hbdK : NonconvexCyclicPEP.ofInt K (Int.ofNat b.den) = ofNat K b.den := rfl
  rw [hbnK, hbdK]; ac_rfl

/-- Decidable exact rational check for all-`h` GD dominance (`Branch 1` + `Branch 2` cubic SOS). -/
def gdDomRatOk (q c1 h0 r sig tau : QRat) : Bool :=
  let one := QRat.one
  let two := QRat.ofInt 2
  let four := QRat.ofInt 4
  let nq := QRat.neg q
  let onemq := QRat.sub one q
  let onepq := QRat.add one q
  q.den > 0 && c1.den > 0 && h0.den > 0 && r.den > 0 && sig.den > 0 && tau.den > 0 &&
  QRat.ble q QRat.zero &&
  QRat.blt (QRat.sub two q) (QRat.mul onemq c1) &&
  QRat.blt QRat.zero r &&
  QRat.blt QRat.zero sig &&
  QRat.blt QRat.zero tau &&
  QRat.beq r (QRat.add (QRat.mul two onepq) (QRat.mul (QRat.mul two nq) h0)) &&
  QRat.beq sig (QRat.add (QRat.sub (QRat.neg (QRat.add four (QRat.mul c1 onepq)))
                  (QRat.mul nq (QRat.mul h0 h0)))
                (QRat.mul (QRat.mul two r) h0)) &&
  QRat.beq tau (QRat.sub (QRat.mul two c1) (QRat.mul r (QRat.mul h0 h0)))

private theorem qrat_add_den_pos {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (QRat.add a b).den := QRat.norm_den_pos _ (Nat.mul_pos ha hb)

private theorem qrat_sub_den_pos {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (QRat.sub a b).den := QRat.norm_den_pos _ (Nat.mul_pos ha hb)

private theorem qrat_mul_den_pos {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (QRat.mul a b).den := QRat.norm_den_pos _ (Nat.mul_pos ha hb)

/-- Soundness of `gdDomRatOk`: lifts exact rational `decide` to EVERY `[OrderedField K]`. -/
theorem gdDomRat_sound {K : Type u} [OrderedField K] {q c1 h0 r sig tau : QRat}
    (hok : gdDomRatOk q c1 h0 r sig tau = true) :
    ∀ h : K, 0 < h → (1 + q.toField K) * h < twoK K →
      gdOptSlope (q.toField K) h < c1.toField K := by
  unfold gdDomRatOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqd, hc1d⟩, hh0d⟩, hrd⟩, hsigd⟩, htaud⟩, hq0⟩, hb1⟩, hr0⟩, hsig0⟩, htau0⟩, hr_eq⟩, hsig_eq⟩, htau_eq⟩ := hok
  have h1d : 0 < QRat.one.den := by decide
  have h2d : 0 < (QRat.ofInt 2).den := by decide
  have h4d : 0 < (QRat.ofInt 4).den := by decide
  have hnqd : 0 < (QRat.neg q).den := hqd
  have homqd : 0 < (QRat.sub QRat.one q).den := qrat_sub_den_pos h1d hqd
  have hopqd : 0 < (QRat.add QRat.one q).den := qrat_add_den_pos h1d hqd
  have h1K : QRat.one.toField K = 1 := by rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
  have h0K : QRat.zero.toField K = 0 := by rw [show QRat.zero = QRat.ofInt 0 from rfl, QRat.toField_ofInt, ofInt_zero]
  have h2K : (QRat.ofInt 2).toField K = twoK K := by rw [QRat.toField_ofInt]; exact ofNat_two_eq_twoK
  have h4K : (QRat.ofInt 4).toField K = ofNat K 4 := by rw [QRat.toField_ofInt]; rfl
  have hq0K : q.toField K ≤ 0 := by have := QRat.toField_le_of_ble (K := K) hq0; rw [h0K] at this; exact this
  have hb1K : twoK K - q.toField K < (1 - q.toField K) * c1.toField K := by
    have := QRat.toField_lt_of_blt (K := K) hb1
    rw [QRat.toField_sub h2d hqd, QRat.toField_mul homqd hc1d, QRat.toField_sub h1d hqd, h2K, h1K] at this
    exact this
  have hr0K : 0 < r.toField K := by have := QRat.toField_lt_of_blt (K := K) hr0; rw [h0K] at this; exact this
  have hsig0K : 0 < sig.toField K := by have := QRat.toField_lt_of_blt (K := K) hsig0; rw [h0K] at this; exact this
  have htau0K : 0 < tau.toField K := by have := QRat.toField_lt_of_blt (K := K) htau0; rw [h0K] at this; exact this
  have hrK : r.toField K = twoK K * (1 + q.toField K) + twoK K * -(q.toField K) * h0.toField K := by
    have := QRat.toField_eq_of_beq (K := K) hr_eq
    rw [QRat.toField_add (qrat_mul_den_pos h2d hopqd) (qrat_mul_den_pos (qrat_mul_den_pos h2d hnqd) hh0d),
        QRat.toField_mul h2d hopqd, QRat.toField_add h1d hqd,
        QRat.toField_mul (qrat_mul_den_pos h2d hnqd) hh0d, QRat.toField_mul h2d hnqd,
        QRat.toField_neg hqd, h2K, h1K] at this
    exact this
  have hsigK : sig.toField K = -(ofNat K 4 + c1.toField K * (1 + q.toField K)) -
      -(q.toField K) * (h0.toField K * h0.toField K) + twoK K * r.toField K * h0.toField K := by
    have := QRat.toField_eq_of_beq (K := K) hsig_eq
    have hc1op := qrat_mul_den_pos hc1d hopqd
    have h4p := qrat_add_den_pos h4d hc1op
    have hh02 := qrat_mul_den_pos hh0d hh0d
    have hnqh02 := qrat_mul_den_pos hnqd hh02
    have h4pn : 0 < (QRat.neg (QRat.add (QRat.ofInt 4) (QRat.mul c1 (QRat.add QRat.one q)))).den := h4p
    have hsub1 := qrat_sub_den_pos h4pn hnqh02
    have h2r := qrat_mul_den_pos h2d hrd
    have h2rh0 := qrat_mul_den_pos h2r hh0d
    rw [QRat.toField_add hsub1 h2rh0, QRat.toField_sub h4pn hnqh02,
        QRat.toField_neg h4p, QRat.toField_add h4d hc1op, QRat.toField_mul hc1d hopqd,
        QRat.toField_add h1d hqd, QRat.toField_mul hnqd hh02, QRat.toField_neg hqd,
        QRat.toField_mul hh0d hh0d, QRat.toField_mul h2r hh0d, QRat.toField_mul h2d hrd,
        h4K, h2K, h1K] at this
    exact this
  have htauK : tau.toField K = twoK K * c1.toField K - r.toField K * (h0.toField K * h0.toField K) := by
    have := QRat.toField_eq_of_beq (K := K) htau_eq
    have hh02 := qrat_mul_den_pos hh0d hh0d
    rw [QRat.toField_sub (qrat_mul_den_pos h2d hc1d) (qrat_mul_den_pos hrd hh02),
        QRat.toField_mul h2d hc1d, QRat.toField_mul hrd hh02, QRat.toField_mul hh0d hh0d, h2K] at this
    exact this
  exact gd_all_h_dom_cubic hq0K hb1K hr0K hsig0K htau0K hrK hsigK htauK

/-- Decidable exact rational crossover check for `N ≥ N0`. -/
def crossoverRatOk (q c1 c0_lb : QRat) (N0 : Nat) (h0 r sig tau : QRat) : Bool :=
  let c1_eff := QRat.add c1 (qdivPos (QRat.sub c0_lb QRat.one) (QRat.ofInt (Int.ofNat N0)))
  (N0 > 0) && c1.den > 0 && c0_lb.den > 0 && gdDomRatOk q c1_eff h0 r sig tau

/-- Soundness of `crossoverRatOk`: proves `1 + gdOptSlope q h * N < c0_lb + c1 * N` for EVERY `N ≥ N0`
    and EVERY admissible constant GD stepsize `h ∈ (0, 2/(1 + q))`! -/
theorem crossoverRat_sound {K : Type u} [OrderedField K]
    {q c1 c0_lb h0_s r_s sig_s tau_s h0_c r_c sig_c tau_c : QRat} {N0 : Nat}
    (hslope_ok : gdDomRatOk q c1 h0_s r_s sig_s tau_s = true)
    (hcross_ok : crossoverRatOk q c1 c0_lb N0 h0_c r_c sig_c tau_c = true) :
    ∀ N : Nat, N0 ≤ N → ∀ h : K, 0 < h → (1 + q.toField K) * h < twoK K →
      1 + gdOptSlope (q.toField K) h * ofNat K N < c0_lb.toField K + c1.toField K * ofNat K N := by
  unfold crossoverRatOk at hcross_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcross_ok
  obtain ⟨⟨⟨hN0, hc1d⟩, hc0d⟩, hdom_eff⟩ := hcross_ok
  intro N hN h hh0 hden
  have hslope := gdDomRat_sound (K := K) hslope_ok h hh0 hden
  have heff := gdDomRat_sound (K := K) hdom_eff h hh0 hden
  have h1d : 0 < QRat.one.den := by decide
  have hN0_int_pos : (0 : Int) < Int.ofNat N0 := Int.ofNat_lt.mpr hN0
  have hN0_den : 0 < (QRat.ofInt (Int.ofNat N0)).den := by show 0 < 1; omega
  have hdiv_d : 0 < (qdivPos (QRat.sub c0_lb QRat.one) (QRat.ofInt (Int.ofNat N0))).den := by
    unfold qdivPos
    exact QRat.norm_den_pos _ (Nat.mul_pos (qrat_sub_den_pos hc0d h1d) hN0)
  rw [QRat.toField_add hc1d hdiv_d,
      QRat.toField_div_pos (qrat_sub_den_pos hc0d h1d) hN0_den hN0_int_pos,
      QRat.toField_sub hc0d h1d, QRat.toField_ofInt,
      show QRat.one.toField K = 1 from by rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]] at heff
  have hN0K : (0 : K) < ofNat K N0 := ofNat_pos hN0
  have hmul := mul_lt_mul_of_pos_right heff hN0K
  have hcast : ofInt K (Int.ofNat N0) = ofNat K N0 := rfl
  rw [hcast, right_distrib, div_mul_cancel _ (ne_of_gt hN0K)] at hmul
  have hcross0 : 1 + gdOptSlope (q.toField K) h * ofNat K N0 < c0_lb.toField K + c1.toField K * ofNat K N0 := by
    have hadd := add_lt_add_left hmul (1 : K)
    have hrhs : 1 + (c1.toField K * ofNat K N0 + (c0_lb.toField K - 1)) =
        c0_lb.toField K + c1.toField K * ofNat K N0 := by
      rw [OrderedField.sub_eq_add_neg]
      have hre : 1 + (c1.toField K * ofNat K N0 + (c0_lb.toField K + -1)) =
          (c0_lb.toField K + c1.toField K * ofNat K N0) + (1 + -1) := by ac_rfl
      rw [hre, OrderedField.add_neg_cancel, add_zero]
    rw [hrhs] at hadd
    exact hadd
  exact crossover_beats_gd hslope hcross0 N hN

/-- Decidable exact rational unconditional ALL-INTEGER crossover check (`∀ N ≥ N0_all`, all residue
    classes mod `T`, using `c0_all_lb = c0_lb - (T - 1) * c1`). -/
def crossoverAllRatOk (q c1 c0_lb : QRat) (T N0_all : Nat) (h0 r sig tau : QRat) : Bool :=
  let c0_all := QRat.sub c0_lb (QRat.mul (QRat.ofInt (Int.ofNat (T - 1))) c1)
  (T > 0) && (T + 1 ≤ N0_all) && c1.den > 0 && c0_lb.den > 0 &&
  crossoverRatOk q c1 c0_all N0_all h0 r sig tau

/-- Soundness of `crossoverAllRatOk`: proves `1 + gdOptSlope q h * N < (c0_lb - (T - 1) * c1) + c1 * N`
    for EVERY integer `N ≥ N0_all` and EVERY admissible constant GD stepsize `h ∈ (0, 2/(1 + q))`! -/
theorem crossoverAllRat_sound {K : Type u} [OrderedField K]
    {q c1 c0_lb h0_s r_s sig_s tau_s h0_c r_c sig_c tau_c : QRat} {T N0_all : Nat}
    (hslope_ok : gdDomRatOk q c1 h0_s r_s sig_s tau_s = true)
    (hcross_ok : crossoverAllRatOk q c1 c0_lb T N0_all h0_c r_c sig_c tau_c = true) :
    ∀ N : Nat, N0_all ≤ N → ∀ h : K, 0 < h → (1 + q.toField K) * h < twoK K →
      1 + gdOptSlope (q.toField K) h * ofNat K N <
        (c0_lb.toField K - ofNat K (T - 1) * c1.toField K) + c1.toField K * ofNat K N := by
  unfold crossoverAllRatOk at hcross_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcross_ok
  obtain ⟨⟨⟨⟨_, _⟩, hc1d⟩, hc0d⟩, hcr⟩ := hcross_ok
  intro N hN h hh0 hden
  have hbase := crossoverRat_sound (K := K) hslope_ok hcr N hN h hh0 hden
  have hTm1d : 0 < (QRat.ofInt (Int.ofNat (T - 1))).den := by show 0 < 1; omega
  have hmuld : 0 < (QRat.mul (QRat.ofInt (Int.ofNat (T - 1))) c1).den := qrat_mul_den_pos hTm1d hc1d
  rw [QRat.toField_sub hc0d hmuld, QRat.toField_mul hTm1d hc1d, QRat.toField_ofInt] at hbase
  exact hbase

/-! ## Section 2: Exact Integer-Scaled `Wᵀ D W` PSD Matrix Reflection -/

def intListGet (xs : List Int) (i : Nat) : Int := xs.getD i 0
def intMatGet (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def intDotRow (D : List Int) (W : List (List Int)) (r i j : Nat) : Int :=
  let rec go : Nat → Int
    | 0 => 0
    | k + 1 => go k + intListGet D k * (intMatGet W k i * intMatGet W k j)
  go r

/-- Pure-`Int` decidable check that `M / sM == Wᵀ D W` with `D ≥ 0` (from exact rational pivoted `L D Lᵀ`). -/
def matFactorOk (d r : Nat) (sM : Int) (M : List (List Int))
    (sD : Int) (D : List Int) (sW : Int) (W : List (List Int)) : Bool :=
  decide (sM > 0) && decide (sD > 0) && decide (sW > 0) &&
  (List.range r).all (fun k => decide (intListGet D k ≥ 0)) &&
  (List.range d).all (fun i =>
    (List.range d).all (fun j =>
      sD * sW * sW * intMatGet M i j == sM * intDotRow D W r i j))

private theorem list_range_all_iff {n : Nat} {p : Nat → Bool} :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h i.val (List.mem_range.mpr i.isLt)
  · intro h x hx
    exact h ⟨x, List.mem_range.mp hx⟩

private theorem intDotRow_toField {K : Type u} [OrderedField K]
    (D : List Int) (W : List (List Int)) (r i j : Nat) :
    ofInt K (intDotRow D W r i j) =
      kSum r (fun k => ofInt K (intListGet D k.val) *
        (ofInt K (intMatGet W k.val i) * ofInt K (intMatGet W k.val j))) := by
  unfold intDotRow kSum
  suffices ∀ (k : Nat) (hk : k ≤ r),
      ofInt K (intDotRow.go D W i j k) =
        kSum.go r (fun idx => ofInt K (intListGet D idx.val) *
          (ofInt K (intMatGet W idx.val i) * ofInt K (intMatGet W idx.val j))) k hk from
    this r (Nat.le_refl r)
  intro k
  induction k with
  | zero => intro _; exact ofInt_zero
  | succ m ih =>
    intro hk
    simp only [intDotRow.go, kSum.go, ofInt_add, ofInt_mul, ih (Nat.le_of_succ_le hk)]

/-- Soundness of `matFactorOk`: lifts pure-`Int` `decide` directly to ANY `[InnerSpace K E]`! -/
theorem matFactor_sound {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d r : Nat} {sM sD sW : Int} {M : List (List Int)} {D : List Int} {W : List (List Int)}
    (hok : matFactorOk d r sM M sD D sW W = true) (z : Fin d → E) :
    0 ≤ quadMat d (fun i j => ofInt K (intMatGet M i.val j.val) / ofInt K sM) z := by
  unfold matFactorOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hsM, hsD⟩, hsW⟩, hDnn⟩, hmat⟩ := hok
  have hD_all := list_range_all_iff.mp hDnn
  have hM_all := list_range_all_iff.mp hmat
  let D_K : Fin r → K := fun k => ofInt K (intListGet D k.val) / ofInt K sD
  let W_K : Fin r → Fin d → K := fun k i => ofInt K (intMatGet W k.val i.val) / ofInt K sW
  have hD_nonneg : ∀ k, 0 ≤ D_K k := by
    intro k
    have hk := hD_all k
    simp only [decide_eq_true_eq] at hk
    exact div_nonneg (ofInt_nonneg hk) (ofInt_pos hsD)
  have hfac : ∀ i j : Fin d,
      ofInt K (intMatGet M i.val j.val) / ofInt K sM =
        kSum r (fun k => D_K k * (W_K k i * W_K k j)) := by
    intro i j
    have hij := list_range_all_iff.mp (hM_all i) j
    simp only [beq_iff_eq] at hij
    have hsMK : (0 : K) < ofInt K sM := ofInt_pos hsM
    have hsDK : (0 : K) < ofInt K sD := ofInt_pos hsD
    have hsWK : (0 : K) < ofInt K sW := ofInt_pos hsW
    have hden : ofInt K sM * (ofInt K sD * (ofInt K sW * ofInt K sW)) ≠ 0 :=
      mul_ne_zero (ne_of_gt hsMK) (mul_ne_zero (ne_of_gt hsDK) (mul_ne_zero (ne_of_gt hsWK) (ne_of_gt hsWK)))
    apply mul_right_cancel hden
    have hL : (ofInt K (intMatGet M i.val j.val) / ofInt K sM) *
        (ofInt K sM * (ofInt K sD * (ofInt K sW * ofInt K sW))) =
        ofInt K (sD * sW * sW * intMatGet M i.val j.val) := by
      rw [← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hsMK),
          ofInt_mul, ofInt_mul, ofInt_mul]; ac_rfl
    have hR : kSum r (fun k => D_K k * (W_K k i * W_K k j)) *
        (ofInt K sM * (ofInt K sD * (ofInt K sW * ofInt K sW))) =
        ofInt K (sM * intDotRow D W r i.val j.val) := by
      rw [OrderedField.mul_comm, kSum_mul_left, ofInt_mul, intDotRow_toField, kSum_mul_left]
      apply kSum_congr; intro k
      dsimp only [D_K, W_K]
      have ha : (ofInt K sM * (ofInt K sD * (ofInt K sW * ofInt K sW))) *
            (ofInt K (intListGet D k.val) / ofInt K sD *
              (ofInt K (intMatGet W k.val i.val) / ofInt K sW *
                (ofInt K (intMatGet W k.val j.val) / ofInt K sW))) =
          ofInt K sM *
            (((ofInt K (intListGet D k.val) / ofInt K sD) * ofInt K sD) *
              (((ofInt K (intMatGet W k.val i.val) / ofInt K sW) * ofInt K sW) *
                ((ofInt K (intMatGet W k.val j.val) / ofInt K sW) * ofInt K sW))) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt hsDK), div_mul_cancel _ (ne_of_gt hsWK), div_mul_cancel _ (ne_of_gt hsWK)]
    rw [hL, hR]
    exact congrArg (ofInt K) hij
  exact factored_quadMat_nonneg hD_nonneg hfac z

/-! ## Section 3: Exact Rational Matrix Assembly & `f`-Balance Verifiers (Periodic GD & Periodic HB) -/

def qMatGet (M : List (List QRat)) (i j : Nat) : QRat := (M.getD i []).getD j QRat.zero
def qVecGet (v : List QRat) (i : Nat) : QRat := v.getD i QRat.zero

def qRawAdd (a b : QRat) : QRat :=
  if a.num == 0 then b
  else if b.num == 0 then a
  else if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩

def qRawSub (a b : QRat) : QRat :=
  if b.num == 0 then a
  else if a.num == 0 then ⟨-b.num, b.den⟩
  else if a.den == b.den then ⟨a.num - b.num, a.den⟩
  else ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩

def qRawMul (a b : QRat) : QRat :=
  if a.num == 0 || b.num == 0 then QRat.zero
  else ⟨a.num * b.num, a.den * b.den⟩

def qRawDivPos (a b : QRat) : QRat :=
  if a.num == 0 then QRat.zero
  else ⟨a.num * Int.ofNat b.den, a.den * b.num.natAbs⟩

def qSumList : List QRat → QRat
  | [] => QRat.zero
  | x :: xs => qRawAdd x (qSumList xs)

def qInterpEntry (q : QRat) (xi xj gi gj : List QRat) (a b : Nat) : QRat :=
  let dxa := qRawSub (qVecGet xi a) (qVecGet xj a)
  let dxb := qRawSub (qVecGet xi b) (qVecGet xj b)
  let dga := qRawSub (qVecGet gi a) (qVecGet gj a)
  let dgb := qRawSub (qVecGet gi b) (qVecGet gj b)
  let gja := qVecGet gj a
  let gjb := qVecGet gj b
  let half := QRat.mk 1 2
  let onemq := qRawSub QRat.one q
  let c := qRawDivPos half onemq
  let t1 := qRawMul (QRat.neg half) (qRawAdd (qRawMul gja dxb) (qRawMul dxa gjb))
  let t2 := qRawMul (QRat.neg c) (qRawMul dga dgb)
  let t3 := qRawMul (QRat.neg (qRawMul c q)) (qRawMul dxa dxb)
  let t4 := qRawMul (qRawMul c q) (qRawAdd (qRawMul dga dxb) (qRawMul dxa dgb))
  qRawAdd (qRawAdd (qRawAdd t1 t2) t3) t4

def qVecSub (u v : List QRat) : List QRat := List.zipWith qRawSub u v
def qVecAdd (u v : List QRat) : List QRat := List.zipWith qRawAdd u v
def qVecScale (c : QRat) (u : List QRat) : List QRat := u.map (qRawMul c)
def qBasis (d k : Nat) : List QRat := (List.range d).map (fun i => if i == k then QRat.one else QRat.zero)

def qBuildGDX (steps : List QRat) : List (List QRat) :=
  let d := steps.length + 1
  let rec go : List QRat → Nat → List QRat → List (List QRat)
    | [], _, cur => [cur]
    | h :: hs, k, cur =>
      let nxt := qVecSub cur (qVecScale h (qBasis d k))
      cur :: go hs (k + 1) nxt
  go steps 0 (List.replicate d QRat.zero)

def qFlowBalanceOk (nNodes : Nat) (pairs : List (Nat × Nat)) (lam : List QRat) (rhs : List QRat) : Bool :=
  (List.range nNodes).all (fun k =>
    let bal := (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
      let a1 := if i == k then qRawAdd acc l else acc
      if j == k then qRawSub a1 l else a1) QRat.zero
    QRat.beq bal (qVecGet rhs k))

/-- Exact rational verification of Periodic GD block assembly (`f`-balance, `lam ≥ 0`, `v ≥ 0`, `p ≥ 0`,
    `c1 == (2/T)*∑ v`, and `S == M / sM` entrywise!). -/
def periodicGDAssemblyOk (q : QRat) (steps : List QRat) (c1 p : QRat)
    (v : List QRat) (pairs : List (Nat × Nat)) (lam : List QRat)
    (sM : Int) (M : List (List Int)) : Bool :=
  let T := steps.length
  let d := T + 1
  let X := qBuildGDX steps
  let G := (List.range d).map (fun r => qBasis d r)
  let rhs := (List.range d).map (fun k =>
    if k == 0 then QRat.one else if k == T then QRat.neg QRat.one else QRat.zero)
  (T > 0) && decide (sM > 0) &&
  (q.den > 0) && QRat.blt q QRat.one && (p.den > 0) && (c1.den > 0) &&
  steps.all (fun s => s.den > 0) &&
  (v.length == d) && v.all (fun x => x.den > 0) &&
  (pairs.length == lam.length) &&
  pairs.all (fun (i, j) => i < d && j < d) &&
  lam.all (fun l => l.den > 0) &&
  QRat.ble QRat.zero p &&
  lam.all (QRat.ble QRat.zero) &&
  v.all (QRat.ble QRat.zero) &&
  qFlowBalanceOk d pairs lam rhs &&
  QRat.beq c1 (qRawDivPos (qRawMul (QRat.ofInt 2) (qSumList v)) (QRat.ofInt (Int.ofNat T))) &&
  (List.range d).all (fun a =>
    (List.range d).all (fun b =>
      let sInterp := (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
        if l.num == 0 then acc
        else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a b)))
        QRat.zero
      let sP := if a == 0 && b == 0 then qRawAdd sInterp p
                else if a == T && b == T then qRawSub sInterp p
                else sInterp
      let sFinal := if a == b then qRawSub sP (qVecGet v a) else sP
      QRat.beq sFinal (QRat.mk (intMatGet M a b) sM.natAbs)))

def qBuildHBX (alphas betas : List QRat) : List (List QRat) × List QRat :=
  let T := alphas.length
  let d := T + 3
  let e0 := qBasis d 0
  let x0 := qVecScale (QRat.neg QRat.one) e0
  let x1 := List.replicate d QRat.zero
  let rec go : List QRat → List QRat → Nat → List QRat → List QRat → List (List QRat) × List QRat
    | [], [], _, xcur, dprev => ([xcur], dprev)
    | a :: as, b :: bs, k, xcur, dprev =>
      let gk1 := qBasis d (k + 2)
      let dnext := qVecAdd (qVecScale (QRat.neg a) gk1) (qVecScale b dprev)
      let xnext := qVecAdd xcur dnext
      let (rest, dT) := go as bs (k + 1) xnext dnext
      (xcur :: rest, dT)
    | _, _, _, xcur, dprev => ([xcur], dprev)
  let (tailX, dT) := go alphas betas 0 x1 e0
  (x0 :: tailX, dT)

def qMat3Entry (P_up : List QRat) (i j : Nat) : QRat :=
  let (r, c) := if i ≤ j then (i, j) else (j, i)
  match r, c with
  | 0, 0 => qVecGet P_up 0
  | 0, 1 => qVecGet P_up 1
  | 0, 2 => qVecGet P_up 2
  | 1, 1 => qVecGet P_up 3
  | 1, 2 => qVecGet P_up 4
  | 2, 2 => qVecGet P_up 5
  | _, _ => QRat.zero

def qPullback3Entry (U : List (List QRat)) (P_up : List QRat) (a b : Nat) : QRat :=
  (List.range 3).foldl (fun acc1 i =>
    (List.range 3).foldl (fun acc2 j =>
      let uia := qVecGet (U.getD i []) a
      let ujb := qVecGet (U.getD j []) b
      if uia.num == 0 || ujb.num == 0 then acc2
      else qRawAdd acc2 (qRawMul uia (qRawMul (qMat3Entry P_up i j) ujb))) acc1) QRat.zero

/-- Exact rational verification of Periodic HB step block assembly (`P`, `S_step`, `f`-balance, `0 ≤ cf ≤ 1`,
    `lam ≥ 0`, `v ≥ 0`, `c1 == (2/T)*∑ v`). -/
def periodicHBStepAssemblyOk (q : QRat) (alphas betas : List QRat) (c1 cf : QRat)
    (v P_up : List QRat) (pairs : List (Nat × Nat)) (lam : List QRat)
    (sP : Int) (MP : List (List Int)) (sS : Int) (MS : List (List Int)) : Bool :=
  let T := alphas.length
  let d := T + 3
  let (X, dT) := qBuildHBX alphas betas
  let G := (List.range (T + 2)).map (fun r => qBasis d (r + 1))
  let U0 := [qBasis d 0, G.getD 0 [], G.getD 1 []]
  let UT := [dT, G.getD T [], G.getD (T + 1) []]
  let rhs := (List.range (T + 2)).map (fun k =>
    let r0 := if k == 0 then cf else QRat.zero
    let r1 := if k == 1 then qRawAdd r0 (qRawSub QRat.one cf) else r0
    let r2 := if k == T then qRawSub r1 cf else r1
    if k == T + 1 then qRawSub r2 (qRawSub QRat.one cf) else r2)
  (T > 0) && decide (sP > 0) && decide (sS > 0) &&
  (q.den > 0) && QRat.blt q QRat.one && (c1.den > 0) && (cf.den > 0) &&
  (alphas.length == betas.length) &&
  alphas.all (fun a => a.den > 0) && betas.all (fun b => b.den > 0) &&
  (v.length == T + 2) && v.all (fun x => x.den > 0) &&
  (P_up.length == 6) && P_up.all (fun p => p.den > 0) &&
  (pairs.length == lam.length) &&
  pairs.all (fun (i, j) => i < T + 2 && j < T + 2) &&
  lam.all (fun l => l.den > 0) &&
  QRat.ble QRat.zero cf && QRat.ble cf QRat.one &&
  lam.all (QRat.ble QRat.zero) &&
  v.all (QRat.ble QRat.zero) &&
  qFlowBalanceOk (T + 2) pairs lam rhs &&
  QRat.beq c1 (qRawDivPos (qRawMul (QRat.ofInt 2) (qSumList v)) (QRat.ofInt (Int.ofNat T))) &&
  (List.range 3).all (fun i =>
    (List.range 3).all (fun j =>
      QRat.beq (qMat3Entry P_up i j) (QRat.mk (intMatGet MP i j) sP.natAbs))) &&
  (List.range d).all (fun a =>
    (List.range d).all (fun b =>
      let s0 := qRawSub (qPullback3Entry U0 P_up a b) (qPullback3Entry UT P_up a b)
      let sInterp := (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
        if l.num == 0 then acc
        else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a b))) s0
      let sFinal := if a == b && a > 0 then qRawSub sInterp (qVecGet v (a - 1)) else sInterp
      QRat.beq sFinal (QRat.mk (intMatGet MS a b) sS.natAbs)))

/-- Exact rational verification of direct `S_init` boundary & STRICT zero-weight-slack check
    (`w0_eff = v[0] - c_g0 ≥ 0`, `w1_eff = v[1] - c_g1 ≥ 0`, `c0_no = -c1 - 2*(c_g0 + c_g1)`, `c0_lb = c0_no + 1`,
     and `2 × 2` `S_init == diag(c_g0, c_g1) - (1 - cf)*A_{01} - U_1^T P U_1 == MI / sI`). -/
def periodicHBInitAssemblyOk (q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb : QRat)
    (v P_up : List QRat) (sI : Int) (MI : List (List Int)) : Bool :=
  let z := QRat.zero
  let one := QRat.one
  let U1 := [[QRat.neg alpha0, z], [one, z], [z, one]]
  let x0 := [z, z]
  let x1 := [QRat.neg alpha0, z]
  let g0 := [one, z]
  let g1 := [z, one]
  let w0 := qRawSub (qVecGet v 0) c_g0
  let w1 := qRawSub (qVecGet v 1) c_g1
  decide (sI > 0) &&
  (q.den > 0) && QRat.blt q QRat.one && (alpha0.den > 0) && (c1.den > 0) && (cf.den > 0) &&
  (c_g0.den > 0) && (c_g1.den > 0) && (c0_no.den > 0) && (c0_lb.den > 0) &&
  (v.length ≥ 2) && v.all (fun x => x.den > 0) &&
  (P_up.length == 6) && P_up.all (fun p => p.den > 0) &&
  QRat.ble z w0 && QRat.ble z w1 &&
  QRat.beq c0_no (qRawSub (QRat.neg c1) (qRawMul (QRat.ofInt 2) (qRawAdd c_g0 c_g1))) &&
  QRat.beq c0_lb (qRawAdd c0_no one) &&
  (List.range 2).all (fun a =>
    (List.range 2).all (fun b =>
      let diag := if a == 0 && b == 0 then c_g0 else if a == 1 && b == 1 then c_g1 else z
      let tA := qRawMul (qRawSub one cf) (qInterpEntry q x0 x1 g0 g1 a b)
      let tP := qPullback3Entry U1 P_up a b
      let sFinal := qRawSub (qRawSub diag tA) tP
      QRat.beq sFinal (QRat.mk (intMatGet MI a b) sI.natAbs)))

/-! ## Section 4: Pure-Kernel End-to-End Trajectory Soundness (Periodic GD & Periodic HB) -/

section TrajectorySoundness

private theorem zero_div' {K : Type u} [OrderedField K] {a : K} (ha : a ≠ 0) : (0 : K) / a = 0 := by
  apply mul_right_cancel ha
  rw [div_mul_cancel _ ha, zero_mul]

private theorem div_add_div_same' {K : Type u} [OrderedField K] {a b c : K} (hc : c ≠ 0) :
    (a + b) / c = a / c + b / c := by
  apply mul_right_cancel hc
  rw [div_mul_cancel _ hc, right_distrib, div_mul_cancel _ hc, div_mul_cancel _ hc]

private theorem neg_div' {K : Type u} [OrderedField K] {a b : K} (hb : b ≠ 0) :
    (-a) / b = -(a / b) := by
  apply mul_right_cancel hb
  rw [div_mul_cancel _ hb, neg_mul, div_mul_cancel _ hb]

private theorem twoK_mul' {K : Type u} [OrderedField K] (a : K) :
    twoK K * a = a + a := by
  unfold twoK; rw [right_distrib, OrderedField.one_mul]

private theorem left_distrib_sub' {K : Type u} [OrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, OrderedField.sub_eq_add_neg]

private theorem qrat_zero_toField {K : Type u} [OrderedField K] : QRat.zero.toField K = 0 := by
  unfold QRat.zero QRat.toField
  rw [ofInt_zero, zero_div' (ofNat_ne_zero (by decide : 0 < 1))]

private theorem kSum_eq_of_eq {K : Type u} [OrderedField K] {n m : Nat} (h : n = m) (f : Nat → K) :
    kSum n (fun i => f i.val) = kSum m (fun i => f i.val) := by
  subst h; rfl

private theorem list_getD_lt {α : Type _} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem list_getD_ge {α : Type _} (xs : List α) (d : α) {i : Nat} (hi : xs.length ≤ i) :
    xs.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

private theorem qRawAdd_den_pos {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (qRawAdd a b).den := by
  unfold qRawAdd
  split
  · exact hb
  · split
    · exact ha
    · split
      · exact ha
      · exact Nat.mul_pos ha hb

private theorem qRawAdd_toField {K : Type u} [OrderedField K] {a b : QRat}
    (ha : 0 < a.den) (hb : 0 < b.den) :
    (qRawAdd a b).toField K = a.toField K + b.toField K := by
  unfold qRawAdd
  split
  · next h =>
    have ha0 : a.num = 0 := beq_iff_eq.mp h
    have haz : a.toField K = 0 := by unfold QRat.toField; rw [ha0, ofInt_zero, zero_div' (ofNat_ne_zero ha)]
    rw [haz, OrderedField.zero_add]
  · split
    · next h =>
      have hb0 : b.num = 0 := beq_iff_eq.mp h
      have hbz : b.toField K = 0 := by unfold QRat.toField; rw [hb0, ofInt_zero, zero_div' (ofNat_ne_zero hb)]
      rw [hbz, add_zero]
    · split
      · next h =>
        have hden : a.den = b.den := beq_iff_eq.mp h
        unfold QRat.toField
        rw [← hden, ofInt_add, div_add_div_same' (ofNat_ne_zero ha)]
      · unfold QRat.toField
        have haK : ofNat K a.den ≠ 0 := ofNat_ne_zero ha
        have hbK : ofNat K b.den ≠ 0 := ofNat_ne_zero hb
        apply mul_right_cancel (mul_ne_zero haK hbK)
        rw [ofNat_mul, div_mul_cancel _ (mul_ne_zero haK hbK), right_distrib, ofInt_add, ofInt_mul, ofInt_mul]
        have t1 : ofInt K a.num / ofNat K a.den * (ofNat K a.den * ofNat K b.den) =
            ofInt K a.num * ofNat K b.den := by
          rw [← OrderedField.mul_assoc, div_mul_cancel _ haK]
        have t2 : ofInt K b.num / ofNat K b.den * (ofNat K a.den * ofNat K b.den) =
            ofInt K b.num * ofNat K a.den := by
          rw [OrderedField.mul_comm (ofNat K a.den) (ofNat K b.den),
              ← OrderedField.mul_assoc, div_mul_cancel _ hbK]
        rw [t1, t2]; rfl

private theorem qRawSub_den_pos {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (qRawSub a b).den := by
  unfold qRawSub
  split
  · exact ha
  · split
    · exact hb
    · split
      · exact ha
      · exact Nat.mul_pos ha hb

private theorem qRawSub_toField {K : Type u} [OrderedField K] {a b : QRat}
    (ha : 0 < a.den) (hb : 0 < b.den) :
    (qRawSub a b).toField K = a.toField K - b.toField K := by
  unfold qRawSub
  split
  · next h =>
    have hb0 : b.num = 0 := beq_iff_eq.mp h
    have hbz : b.toField K = 0 := by unfold QRat.toField; rw [hb0, ofInt_zero, zero_div' (ofNat_ne_zero hb)]
    rw [hbz, OrderedField.sub_eq_add_neg, neg_zero, add_zero]
  · split
    · next h =>
      have ha0 : a.num = 0 := beq_iff_eq.mp h
      have haz : a.toField K = 0 := by unfold QRat.toField; rw [ha0, ofInt_zero, zero_div' (ofNat_ne_zero ha)]
      rw [haz, zero_sub]
      unfold QRat.toField
      rw [ofInt_neg, neg_div' (ofNat_ne_zero hb)]
    · split
      · next h =>
        have hden : a.den = b.den := beq_iff_eq.mp h
        unfold QRat.toField
        show ofInt K (a.num - b.num) / ofNat K a.den = ofInt K a.num / ofNat K a.den - ofInt K b.num / ofNat K b.den
        rw [← hden, ofInt_sub, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            div_add_div_same' (ofNat_ne_zero ha), neg_div' (ofNat_ne_zero ha)]
      · unfold QRat.toField
        have haK : ofNat K a.den ≠ 0 := ofNat_ne_zero ha
        have hbK : ofNat K b.den ≠ 0 := ofNat_ne_zero hb
        apply mul_right_cancel (mul_ne_zero haK hbK)
        rw [ofNat_mul, div_mul_cancel _ (mul_ne_zero haK hbK), right_distrib_sub, ofInt_sub, ofInt_mul, ofInt_mul]
        have t1 : ofInt K a.num / ofNat K a.den * (ofNat K a.den * ofNat K b.den) =
            ofInt K a.num * ofNat K b.den := by
          rw [← OrderedField.mul_assoc, div_mul_cancel _ haK]
        have t2 : ofInt K b.num / ofNat K b.den * (ofNat K a.den * ofNat K b.den) =
            ofInt K b.num * ofNat K a.den := by
          rw [OrderedField.mul_comm (ofNat K a.den) (ofNat K b.den),
              ← OrderedField.mul_assoc, div_mul_cancel _ hbK]
        rw [t1, t2]; rfl

private theorem qRawMul_den_pos {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (qRawMul a b).den := by
  unfold qRawMul
  split
  · decide
  · exact Nat.mul_pos ha hb

private theorem qRawMul_toField {K : Type u} [OrderedField K] {a b : QRat}
    (ha : 0 < a.den) (hb : 0 < b.den) :
    (qRawMul a b).toField K = a.toField K * b.toField K := by
  unfold qRawMul
  split
  · next h =>
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rw [qrat_zero_toField]
    rcases h with ha0 | hb0
    · have : a.toField K = 0 := by unfold QRat.toField; rw [ha0, ofInt_zero, zero_div' (ofNat_ne_zero ha)]
      rw [this, zero_mul]
    · have : b.toField K = 0 := by unfold QRat.toField; rw [hb0, ofInt_zero, zero_div' (ofNat_ne_zero hb)]
      rw [this, mul_zero]
  · unfold QRat.toField
    rw [div_mul_div (ofNat_ne_zero ha) (ofNat_ne_zero hb), ofInt_mul, ofNat_mul]

private theorem qRawDivPos_den_pos {a b : QRat} (ha : 0 < a.den) (hbn : 0 < b.num) :
    0 < (qRawDivPos a b).den := by
  unfold qRawDivPos
  split
  · decide
  · exact Nat.mul_pos ha (by omega)

private theorem qRawDivPos_toField {K : Type u} [OrderedField K] {a b : QRat}
    (ha : 0 < a.den) (hb : 0 < b.den) (hbn : 0 < b.num) :
    (qRawDivPos a b).toField K = a.toField K / b.toField K := by
  unfold qRawDivPos
  split
  · next h =>
    have ha0 : a.num = 0 := beq_iff_eq.mp h
    have haz : a.toField K = 0 := by unfold QRat.toField; rw [ha0, ofInt_zero, zero_div' (ofNat_ne_zero ha)]
    have hbK : b.toField K ≠ 0 := ne_of_gt (div_pos (ofInt_pos hbn) (ofNat_pos hb))
    rw [qrat_zero_toField, haz, zero_div' hbK]
  · have hbn_abs : 0 < b.num.natAbs := by omega
    have hbn_eq : Int.ofNat b.num.natAbs = b.num := by
      cases heq : b.num with
      | ofNat k => rfl
      | negSucc _ => rw [heq] at hbn; exact absurd hbn (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _)))
    unfold QRat.toField
    have hbK : (0 : K) < ofInt K b.num / ofNat K b.den := div_pos (ofInt_pos hbn) (ofNat_pos hb)
    apply mul_right_cancel (ne_of_gt hbK)
    rw [div_mul_cancel _ (ne_of_gt hbK),
        div_mul_div (ofNat_ne_zero (Nat.mul_pos ha hbn_abs)) (ofNat_ne_zero hb),
        div_eq_div_iff (mul_ne_zero (ofNat_ne_zero (Nat.mul_pos ha hbn_abs)) (ofNat_ne_zero hb)) (ofNat_ne_zero ha),
        ofInt_mul, ofNat_mul]
    have hbnK : ofNat K b.num.natAbs = ofInt K b.num := congrArg (ofInt K) hbn_eq
    have hbdK : ofInt K (Int.ofNat b.den) = ofNat K b.den := rfl
    rw [hbnK, hbdK]; ac_rfl

private theorem qVecGet_den_pos {v : List QRat} (hv : v.all (fun x => x.den > 0) = true) (i : Nat) :
    0 < (qVecGet v i).den := by
  unfold qVecGet
  rw [List.all_eq_true] at hv
  by_cases hi : i < v.length
  · rw [list_getD_lt _ _ hi]
    exact decide_eq_true_eq.mp (hv _ (List.getElem_mem hi))
  · rw [list_getD_ge _ _ (Nat.le_of_not_lt hi)]; decide

private theorem qVecGet_nonneg {K : Type u} [OrderedField K] {v : List QRat}
    (hv : v.all (QRat.ble QRat.zero) = true) (i : Nat) :
    (0 : K) ≤ (qVecGet v i).toField K := by
  unfold qVecGet
  rw [List.all_eq_true] at hv
  by_cases hi : i < v.length
  · rw [list_getD_lt _ _ hi]
    have h := QRat.toField_le_of_ble (K := K) (hv _ (List.getElem_mem hi))
    rw [qrat_zero_toField] at h; exact h
  · rw [list_getD_ge _ _ (Nat.le_of_not_lt hi)]
    rw [qrat_zero_toField]; exact OrderedField.le_refl 0

private theorem qSumList_den_pos : ∀ {v : List QRat}, v.all (fun x => x.den > 0) = true → 0 < (qSumList v).den
  | [], _ => by unfold qSumList; decide
  | x :: xs, hv => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact qRawAdd_den_pos hv.1 (qSumList_den_pos hv.2)

private theorem qSumList_toField {K : Type u} [OrderedField K] :
    ∀ {v : List QRat}, v.all (fun x => x.den > 0) = true →
      (qSumList v).toField K = kSum v.length (fun i => (qVecGet v i.val).toField K)
  | [], _ => by
    unfold qSumList kSum kSum.go
    exact qrat_zero_toField
  | x :: xs, hv => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    unfold qSumList
    rw [qRawAdd_toField hv.1 (qSumList_den_pos hv.2), qSumList_toField hv.2]
    have hshift : ∀ (m : Nat) (hm : m ≤ xs.length),
        x.toField K + kSum.go xs.length (fun i => (qVecGet xs i.val).toField K) m hm =
          kSum.go (xs.length + 1) (fun i => (qVecGet (x :: xs) i.val).toField K) (m + 1) (Nat.succ_le_succ hm) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [kSum.go, qVecGet, List.getD_cons_zero, add_zero, OrderedField.zero_add]
      | succ k ih =>
        intro hk
        simp only [kSum.go]
        rw [← OrderedField.add_assoc, ih (Nat.le_of_succ_le hk)]
        rfl
    exact hshift xs.length (Nat.le_refl xs.length)

private theorem qSumList_nonneg {K : Type u} [OrderedField K] {v : List QRat}
    (hd : v.all (fun x => x.den > 0) = true) (hnn : v.all (QRat.ble QRat.zero) = true) :
    (0 : K) ≤ (qSumList v).toField K := by
  rw [qSumList_toField hd]
  exact kSum_nonneg (fun i => qVecGet_nonneg hnn i.val)

/-- Inner-product linear combination predicate: `v = ∑ c_i z_i` tested against every `w ∈ E`. -/
def IsLinComb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (d : Nat) (z : Fin d → E) (c : List QRat) (v : E) : Prop :=
  ∀ w : E, InnerSpace.ip v w = kSum d (fun i => (qVecGet c i.val).toField K * InnerSpace.ip (z i) w)

private theorem isLinComb_zero {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (d : Nat) (z : Fin d → E) :
    IsLinComb d z (List.replicate d QRat.zero) (0 : E) := by
  intro w
  rw [InnerSpace.ip_zero_left]
  have h0 : ∀ i : Fin d, (qVecGet (List.replicate d QRat.zero) i.val).toField K * InnerSpace.ip (z i) w = 0 := by
    intro i
    unfold qVecGet
    rw [list_getD_lt _ _ (by simp [i.isLt]), List.getElem_replicate, qrat_zero_toField, zero_mul]
  rw [kSum_congr h0, kSum_zero]

private theorem isLinComb_basis {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (d : Nat) (z : Fin d → E) (k : Fin d) :
    IsLinComb d z (qBasis d k.val) (z k) := by
  intro w
  have h1 : ∀ i : Fin d, (qVecGet (qBasis d k.val) i.val).toField K * InnerSpace.ip (z i) w =
      if i.val == k.val then InnerSpace.ip (z k) w else 0 := by
    intro i
    unfold qVecGet qBasis
    rw [list_getD_lt _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    by_cases hik : i.val == k.val
    · have hik' : i = k := Fin.ext (beq_iff_eq.mp hik)
      subst hik'
      simp only [hik, ↓reduceIte]
      have h1K : QRat.one.toField K = 1 := by
        rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
      rw [h1K, OrderedField.one_mul]
    · simp only [hik, Bool.false_eq_true, ↓reduceIte, qrat_zero_toField, zero_mul]
  rw [kSum_congr h1, kSum_single k]

private theorem qBasis_len (d k : Nat) : (qBasis d k).length = d := by
  unfold qBasis; simp

private theorem qBasis_den_pos (d k : Nat) : (qBasis d k).all (fun x => x.den > 0) = true := by
  unfold qBasis
  rw [List.all_eq_true]
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  split <;> decide

private theorem qVecScale_len (c : QRat) (u : List QRat) : (qVecScale c u).length = u.length := by
  unfold qVecScale; simp

private theorem qVecScale_den_pos {c : QRat} {u : List QRat} (hc : 0 < c.den)
    (hu : u.all (fun x => x.den > 0) = true) : (qVecScale c u).all (fun x => x.den > 0) = true := by
  unfold qVecScale
  rw [List.all_eq_true] at hu ⊢
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact decide_eq_true_eq.mpr (qRawMul_den_pos hc (decide_eq_true_eq.mp (hu y hy)))

private theorem qVecAdd_len (u v : List QRat) : (qVecAdd u v).length = Nat.min u.length v.length := by
  unfold qVecAdd; simp

private theorem qVecSub_len (u v : List QRat) : (qVecSub u v).length = Nat.min u.length v.length := by
  unfold qVecSub; simp

private theorem qVecAdd_den_pos {u v : List QRat}
    (hu : u.all (fun x => x.den > 0) = true) (hv : v.all (fun x => x.den > 0) = true) :
    (qVecAdd u v).all (fun x => x.den > 0) = true := by
  unfold qVecAdd
  rw [List.all_eq_true]
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.getElem_zipWith]
  have hi_u : i < u.length := by simp at hi; omega
  have hi_v : i < v.length := by simp at hi; omega
  rw [List.all_eq_true] at hu hv
  exact decide_eq_true_eq.mpr (qRawAdd_den_pos
    (decide_eq_true_eq.mp (hu _ (List.getElem_mem hi_u)))
    (decide_eq_true_eq.mp (hv _ (List.getElem_mem hi_v))))

private theorem qVecSub_den_pos {u v : List QRat}
    (hu : u.all (fun x => x.den > 0) = true) (hv : v.all (fun x => x.den > 0) = true) :
    (qVecSub u v).all (fun x => x.den > 0) = true := by
  unfold qVecSub
  rw [List.all_eq_true]
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.getElem_zipWith]
  have hi_u : i < u.length := by simp at hi; omega
  have hi_v : i < v.length := by simp at hi; omega
  rw [List.all_eq_true] at hu hv
  exact decide_eq_true_eq.mpr (qRawSub_den_pos
    (decide_eq_true_eq.mp (hu _ (List.getElem_mem hi_u)))
    (decide_eq_true_eq.mp (hv _ (List.getElem_mem hi_v))))

private theorem isLinComb_scale {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d : Nat} {z : Fin d → E} {c : QRat} {cu : List QRat} {u : E}
    (hc : 0 < c.den) (hcu_len : cu.length = d) (hcu_den : cu.all (fun x => x.den > 0) = true)
    (hu : IsLinComb d z cu u) :
    IsLinComb d z (qVecScale c cu) (InnerSpace.smul (c.toField K) u) := by
  intro w
  rw [InnerSpace.ip_smul_left, hu w, kSum_mul_left]
  apply kSum_congr; intro i
  unfold qVecGet qVecScale
  have hi : i.val < cu.length := by omega
  rw [list_getD_lt cu _ hi, list_getD_lt (List.map (qRawMul c) cu) _ (by simp [hi]), List.getElem_map,
      qRawMul_toField hc (by rw [List.all_eq_true] at hcu_den; exact decide_eq_true_eq.mp (hcu_den _ (List.getElem_mem hi))),
      OrderedField.mul_assoc]

private theorem isLinComb_add {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d : Nat} {z : Fin d → E} {cu cv : List QRat} {u v : E}
    (hcu_len : cu.length = d) (hcv_len : cv.length = d)
    (hcu_den : cu.all (fun x => x.den > 0) = true) (hcv_den : cv.all (fun x => x.den > 0) = true)
    (hu : IsLinComb d z cu u) (hv : IsLinComb d z cv v) :
    IsLinComb d z (qVecAdd cu cv) (u + v) := by
  intro w
  rw [InnerSpace.ip_add_left, hu w, hv w, ← kSum_add]
  apply kSum_congr; intro i
  unfold qVecGet qVecAdd
  have hi_u : i.val < cu.length := by omega
  have hi_v : i.val < cv.length := by omega
  rw [list_getD_lt cu _ hi_u, list_getD_lt cv _ hi_v,
      list_getD_lt (List.zipWith qRawAdd cu cv) _ (by simp; omega), List.getElem_zipWith,
      qRawAdd_toField
        (by rw [List.all_eq_true] at hcu_den; exact decide_eq_true_eq.mp (hcu_den _ (List.getElem_mem hi_u)))
        (by rw [List.all_eq_true] at hcv_den; exact decide_eq_true_eq.mp (hcv_den _ (List.getElem_mem hi_v))),
      right_distrib]

private theorem isLinComb_sub {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d : Nat} {z : Fin d → E} {cu cv : List QRat} {u v : E}
    (hcu_len : cu.length = d) (hcv_len : cv.length = d)
    (hcu_den : cu.all (fun x => x.den > 0) = true) (hcv_den : cv.all (fun x => x.den > 0) = true)
    (hu : IsLinComb d z cu u) (hv : IsLinComb d z cv v) :
    IsLinComb d z (qVecSub cu cv) (u - v) := by
  intro w
  rw [ip_sub_left, hu w, hv w, ← kSum_sub]
  apply kSum_congr; intro i
  unfold qVecGet qVecSub
  have hi_u : i.val < cu.length := by omega
  have hi_v : i.val < cv.length := by omega
  rw [list_getD_lt cu _ hi_u, list_getD_lt cv _ hi_v,
      list_getD_lt (List.zipWith qRawSub cu cv) _ (by simp; omega), List.getElem_zipWith,
      qRawSub_toField
        (by rw [List.all_eq_true] at hcu_den; exact decide_eq_true_eq.mp (hcu_den _ (List.getElem_mem hi_u)))
        (by rw [List.all_eq_true] at hcv_den; exact decide_eq_true_eq.mp (hcv_den _ (List.getElem_mem hi_v))),
      right_distrib_sub]

private theorem isLinComb_ip {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d : Nat} {z : Fin d → E} {cu cv : List QRat} {u v : E}
    (hu : IsLinComb d z cu u) (hv : IsLinComb d z cv v) :
    InnerSpace.ip u v = quadMat d (fun a b => (qVecGet cu a.val).toField K * (qVecGet cv b.val).toField K) z := by
  unfold quadMat
  rw [hu v]
  apply kSum_congr; intro a
  rw [InnerSpace.ip_comm (z a) v, hv (z a), kSum_mul_left]
  apply kSum_congr; intro b
  rw [InnerSpace.ip_comm (z b) (z a), OrderedField.mul_assoc]

private theorem qInterpEntry_den_pos {q : QRat} {xi xj gi gj : List QRat}
    (hqd : 0 < q.den) (hq1 : QRat.blt q QRat.one = true)
    (hxi : xi.all (fun x => x.den > 0) = true) (hxj : xj.all (fun x => x.den > 0) = true)
    (hgi : gi.all (fun x => x.den > 0) = true) (hgj : gj.all (fun x => x.den > 0) = true)
    (a b : Nat) :
    0 < (qInterpEntry q xi xj gi gj a b).den := by
  unfold qInterpEntry
  have h1d : 0 < QRat.one.den := by decide
  have hhd : 0 < (QRat.mk 1 2).den := by decide
  have h1mq_num : 0 < (qRawSub QRat.one q).num := by
    unfold QRat.blt at hq1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq1
    unfold qRawSub
    split
    · decide
    · split
      · exfalso; simp [QRat.one] at *
      · split
        · next h =>
          have hd : (1 : Nat) = q.den := beq_iff_eq.mp h
          have hlt := hq1.2
          simp only [QRat.one] at hlt ⊢
          rw [← hd] at hlt
          change q.num * 1 < 1 * 1 at hlt
          change 0 < 1 - q.num; omega
        · have hlt := hq1.2; simp only [QRat.one] at hlt ⊢
          change q.num * 1 < 1 * Int.ofNat q.den at hlt
          change 0 < 1 * Int.ofNat q.den - q.num * 1; omega
  have hc : 0 < (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q)).den := qRawDivPos_den_pos hhd h1mq_num
  have hdxa := qRawSub_den_pos (qVecGet_den_pos hxi a) (qVecGet_den_pos hxj a)
  have hdxb := qRawSub_den_pos (qVecGet_den_pos hxi b) (qVecGet_den_pos hxj b)
  have hdga := qRawSub_den_pos (qVecGet_den_pos hgi a) (qVecGet_den_pos hgj a)
  have hdgb := qRawSub_den_pos (qVecGet_den_pos hgi b) (qVecGet_den_pos hgj b)
  have hgja := qVecGet_den_pos hgj a
  have hgjb := qVecGet_den_pos hgj b
  have ht1 := qRawMul_den_pos (a := QRat.neg (QRat.mk 1 2)) hhd
    (qRawAdd_den_pos (qRawMul_den_pos hgja hdxb) (qRawMul_den_pos hdxa hgjb))
  have ht2 := qRawMul_den_pos (a := QRat.neg (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q))) hc
    (qRawMul_den_pos hdga hdgb)
  have hcq := qRawMul_den_pos hc hqd
  have ht3 := qRawMul_den_pos (a := QRat.neg (qRawMul (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q)) q)) hcq
    (qRawMul_den_pos hdxa hdxb)
  have ht4 := qRawMul_den_pos hcq
    (qRawAdd_den_pos (qRawMul_den_pos hdga hdxb) (qRawMul_den_pos hdxa hdgb))
  exact qRawAdd_den_pos (qRawAdd_den_pos (qRawAdd_den_pos ht1 ht2) ht3) ht4

/-- Exact bridge from `qInterpEntry` to `interpQuad` for ANY linear-combination iterates `xi, xj, gi, gj`!
    Notice `x_i - x_j` is shift-invariant, so passing shifted `x_i - x_ref` works identically! -/
private theorem interpQuad_isLinComb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d : Nat} {z : Fin d → E} {q : QRat} {cxi cxj cgi cgj : List QRat} {xi xj gi gj : E}
    (hqd : 0 < q.den) (hq1 : QRat.blt q QRat.one = true)
    (hxi_d : cxi.all (fun x => x.den > 0) = true) (hxj_d : cxj.all (fun x => x.den > 0) = true)
    (hgi_d : cgi.all (fun x => x.den > 0) = true) (hgj_d : cgj.all (fun x => x.den > 0) = true)
    (hxi : IsLinComb d z cxi xi) (hxj : IsLinComb d z cxj xj)
    (hgi : IsLinComb d z cgi gi) (hgj : IsLinComb d z cgj gj) :
    interpQuad (q.toField K) xi xj gi gj =
      quadMat d (fun a b => (qInterpEntry q cxi cxj cgi cgj a.val b.val).toField K) z := by
  have h1d : 0 < QRat.one.den := by decide
  have hhd : 0 < (QRat.mk 1 2).den := by decide
  have h1K : QRat.one.toField K = 1 := by
    rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
  have hhalfK : (QRat.mk 1 2).toField K = 1 / twoK K := by
    unfold QRat.toField; rw [ofInt_one, ofNat_two_eq_twoK]
  have h1mq_num : 0 < (qRawSub QRat.one q).num := by
    unfold QRat.blt at hq1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq1
    unfold qRawSub
    split
    · decide
    · split
      · exfalso; simp [QRat.one] at *
      · split
        · next h =>
          have hd : (1 : Nat) = q.den := beq_iff_eq.mp h
          have hlt := hq1.2; simp only [QRat.one] at hlt ⊢; rw [← hd] at hlt
          change q.num * 1 < 1 * 1 at hlt; change 0 < 1 - q.num; omega
        · have hlt := hq1.2; simp only [QRat.one] at hlt ⊢
          change q.num * 1 < 1 * Int.ofNat q.den at hlt
          change 0 < 1 * Int.ofNat q.den - q.num * 1; omega
  have h1mq_d : 0 < (qRawSub QRat.one q).den := qRawSub_den_pos h1d hqd
  have hc_d : 0 < (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q)).den := qRawDivPos_den_pos hhd h1mq_num
  have h1mq_pos : (0 : K) < 1 - q.toField K := by
    have hlt := QRat.toField_lt_of_blt (K := K) hq1
    rw [h1K] at hlt; exact sub_pos.mpr hlt
  have hc_val : (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q)).toField K =
      1 / (twoK K * (1 - q.toField K)) := by
    rw [qRawDivPos_toField hhd h1mq_d h1mq_num, qRawSub_toField h1d hqd, hhalfK, h1K]
    apply mul_right_cancel (ne_of_gt (OrderedField.mul_pos twoK_pos h1mq_pos))
    rw [div_mul_cancel _ (ne_of_gt (OrderedField.mul_pos twoK_pos h1mq_pos)),
        OrderedField.mul_comm (twoK K) (1 - q.toField K),
        ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt h1mq_pos),
        div_mul_cancel _ (ne_of_gt twoK_pos)]
  -- Express dx = xi - xj and dg = gi - gj as linear combinations via helper coeff maps:
  let dx_c : Fin d → K := fun a => (qVecGet cxi a.val).toField K - (qVecGet cxj a.val).toField K
  let dg_c : Fin d → K := fun a => (qVecGet cgi a.val).toField K - (qVecGet cgj a.val).toField K
  let gj_c : Fin d → K := fun a => (qVecGet cgj a.val).toField K
  have hip_sym : ∀ (u v : E) (cu cv : Fin d → K),
      (∀ w, InnerSpace.ip u w = kSum d (fun a => cu a * InnerSpace.ip (z a) w)) →
      (∀ w, InnerSpace.ip v w = kSum d (fun b => cv b * InnerSpace.ip (z b) w)) →
      InnerSpace.ip u v = quadMat d (fun a b => cu a * cv b) z := by
    intro u v cu cv hu hv
    unfold quadMat
    rw [hu v]
    apply kSum_congr; intro a
    rw [InnerSpace.ip_comm (z a) v, hv (z a), kSum_mul_left]
    apply kSum_congr; intro b
    rw [InnerSpace.ip_comm (z b) (z a), OrderedField.mul_assoc]
  have hdx_lc : ∀ w, InnerSpace.ip (xi - xj) w = kSum d (fun a => dx_c a * InnerSpace.ip (z a) w) := by
    intro w; rw [ip_sub_left, hxi w, hxj w, ← kSum_sub]
    apply kSum_congr; intro a; dsimp only [dx_c]; rw [right_distrib_sub]
  have hdg_lc : ∀ w, InnerSpace.ip (gi - gj) w = kSum d (fun a => dg_c a * InnerSpace.ip (z a) w) := by
    intro w; rw [ip_sub_left, hgi w, hgj w, ← kSum_sub]
    apply kSum_congr; intro a; dsimp only [dg_c]; rw [right_distrib_sub]
  have hgj_lc : ∀ w, InnerSpace.ip gj w = kSum d (fun a => gj_c a * InnerSpace.ip (z a) w) := hgj
  have hq_gj_dx : InnerSpace.ip gj (xi - xj) =
      quadMat d (fun a b => (1 / twoK K) * (gj_c a * dx_c b + dx_c a * gj_c b)) z := by
    have h1 := hip_sym gj (xi - xj) gj_c dx_c hgj_lc hdx_lc
    have h2 := hip_sym (xi - xj) gj dx_c gj_c hdx_lc hgj_lc
    rw [InnerSpace.ip_comm (xi - xj) gj] at h2
    have hsum : twoK K * InnerSpace.ip gj (xi - xj) =
        quadMat d (fun a b => gj_c a * dx_c b + dx_c a * gj_c b) z := by
      rw [quadMat_add, ← h1, ← h2, twoK_mul']
    rw [quadMat_scale, ← hsum, ← OrderedField.mul_assoc,
        div_mul_cancel 1 (ne_of_gt twoK_pos), OrderedField.one_mul]
  have hq_dg_dx : InnerSpace.ip (gi - gj) (xi - xj) =
      quadMat d (fun a b => (1 / twoK K) * (dg_c a * dx_c b + dx_c a * dg_c b)) z := by
    have h1 := hip_sym (gi - gj) (xi - xj) dg_c dx_c hdg_lc hdx_lc
    have h2 := hip_sym (xi - xj) (gi - gj) dx_c dg_c hdx_lc hdg_lc
    rw [InnerSpace.ip_comm (xi - xj) (gi - gj)] at h2
    have hsum : twoK K * InnerSpace.ip (gi - gj) (xi - xj) =
        quadMat d (fun a b => dg_c a * dx_c b + dx_c a * dg_c b) z := by
      rw [quadMat_add, ← h1, ← h2, twoK_mul']
    rw [quadMat_scale, ← hsum, ← OrderedField.mul_assoc,
        div_mul_cancel 1 (ne_of_gt twoK_pos), OrderedField.one_mul]
  have hq_dg2 : nsq (gi - gj) = quadMat d (fun a b => dg_c a * dg_c b) z :=
    hip_sym (gi - gj) (gi - gj) dg_c dg_c hdg_lc hdg_lc
  have hq_dx2 : nsq (xi - xj) = quadMat d (fun a b => dx_c a * dx_c b) z :=
    hip_sym (xi - xj) (xi - xj) dx_c dx_c hdx_lc hdx_lc
  -- Now expand interpQuad and match entrywise with qInterpEntry!
  unfold interpQuad
  rw [hq_gj_dx, hq_dg2, hq_dx2, hq_dg_dx]
  have hsc : ∀ (c : K) (M : Fin d → Fin d → K), -(quadMat d M z) = quadMat d (fun a b => -(M a b)) z := by
    intro _ M
    have h1 := quadMat_scale (-1 : K) M z
    have h2 : (-1 : K) * quadMat d M z = -(quadMat d M z) := by rw [neg_mul, OrderedField.one_mul]
    rw [h2] at h1
    rw [← h1]
    apply quadMat_congr; intro a b; rw [neg_mul, OrderedField.one_mul]
  have hden2q : twoK K * (1 - q.toField K) ≠ 0 := ne_of_gt (OrderedField.mul_pos twoK_pos h1mq_pos)
  rw [← quadMat_scale (1 / (twoK K * (1 - q.toField K))),
      ← quadMat_scale (q.toField K / (twoK K * (1 - q.toField K))),
      ← quadMat_scale (q.toField K / (1 - q.toField K))]
  have hsub_outer : ∀ x y z w : K, -x - y - z + w = -x + -y + -z + w := by
    intro x y z w; simp only [OrderedField.sub_eq_add_neg]
  rw [hsub_outer, hsc (1 : K), hsc (1 : K), hsc (1 : K),
      ← quadMat_add, ← quadMat_add, ← quadMat_add]
  apply quadMat_congr; intro a b
  unfold qInterpEntry
  have hdxa := qRawSub_den_pos (qVecGet_den_pos hxi_d a.val) (qVecGet_den_pos hxj_d a.val)
  have hdxb := qRawSub_den_pos (qVecGet_den_pos hxi_d b.val) (qVecGet_den_pos hxj_d b.val)
  have hdga := qRawSub_den_pos (qVecGet_den_pos hgi_d a.val) (qVecGet_den_pos hgj_d a.val)
  have hdgb := qRawSub_den_pos (qVecGet_den_pos hgi_d b.val) (qVecGet_den_pos hgj_d b.val)
  have hgja := qVecGet_den_pos hgj_d a.val
  have hgjb := qVecGet_den_pos hgj_d b.val
  have ht1d := qRawMul_den_pos (a := QRat.neg (QRat.mk 1 2)) hhd
    (qRawAdd_den_pos (qRawMul_den_pos hgja hdxb) (qRawMul_den_pos hdxa hgjb))
  have ht2d := qRawMul_den_pos (a := QRat.neg (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q))) hc_d
    (qRawMul_den_pos hdga hdgb)
  have hcq_d := qRawMul_den_pos hc_d hqd
  have ht3d := qRawMul_den_pos (a := QRat.neg (qRawMul (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q)) q)) hcq_d
    (qRawMul_den_pos hdxa hdxb)
  have ht4d := qRawMul_den_pos hcq_d
    (qRawAdd_den_pos (qRawMul_den_pos hdga hdxb) (qRawMul_den_pos hdxa hdgb))
  rw [qRawAdd_toField (qRawAdd_den_pos (qRawAdd_den_pos ht1d ht2d) ht3d) ht4d,
      qRawAdd_toField (qRawAdd_den_pos ht1d ht2d) ht3d,
      qRawAdd_toField ht1d ht2d,
      qRawMul_toField (a := QRat.neg (QRat.mk 1 2)) hhd (qRawAdd_den_pos (qRawMul_den_pos hgja hdxb) (qRawMul_den_pos hdxa hgjb)),
      qRawAdd_toField (qRawMul_den_pos hgja hdxb) (qRawMul_den_pos hdxa hgjb),
      qRawMul_toField hgja hdxb, qRawMul_toField hdxa hgjb,
      qRawMul_toField (a := QRat.neg (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q))) hc_d (qRawMul_den_pos hdga hdgb),
      qRawMul_toField hdga hdgb,
      qRawMul_toField (a := QRat.neg (qRawMul (qRawDivPos (QRat.mk 1 2) (qRawSub QRat.one q)) q)) hcq_d (qRawMul_den_pos hdxa hdxb),
      qRawMul_toField hdxa hdxb,
      qRawMul_toField hcq_d (qRawAdd_den_pos (qRawMul_den_pos hdga hdxb) (qRawMul_den_pos hdxa hdgb)),
      qRawAdd_toField (qRawMul_den_pos hdga hdxb) (qRawMul_den_pos hdxa hdgb),
      qRawMul_toField hdga hdxb, qRawMul_toField hdxa hdgb,
      QRat.toField_neg hhd, QRat.toField_neg hc_d, QRat.toField_neg hcq_d,
      qRawMul_toField hc_d hqd,
      qRawSub_toField (qVecGet_den_pos hxi_d a.val) (qVecGet_den_pos hxj_d a.val),
      qRawSub_toField (qVecGet_den_pos hxi_d b.val) (qVecGet_den_pos hxj_d b.val),
      qRawSub_toField (qVecGet_den_pos hgi_d a.val) (qVecGet_den_pos hgj_d a.val),
      qRawSub_toField (qVecGet_den_pos hgi_d b.val) (qVecGet_den_pos hgj_d b.val),
      hhalfK, hc_val]
  dsimp only [dx_c, dg_c, gj_c]
  have hc_q : q.toField K / (twoK K * (1 - q.toField K)) =
      1 / (twoK K * (1 - q.toField K)) * q.toField K := by
    apply mul_right_cancel hden2q
    rw [div_mul_cancel _ hden2q, OrderedField.mul_comm _ (q.toField K), OrderedField.mul_assoc,
        div_mul_cancel _ hden2q, mul_one]
  have hc_2q : q.toField K / (1 - q.toField K) * (1 / twoK K) =
      1 / (twoK K * (1 - q.toField K)) * q.toField K := by
    apply mul_right_cancel hden2q
    have hL : q.toField K / (1 - q.toField K) * (1 / twoK K) * (twoK K * (1 - q.toField K)) =
        (q.toField K / (1 - q.toField K) * (1 - q.toField K)) * (1 / twoK K * twoK K) := by ac_rfl
    have hR : 1 / (twoK K * (1 - q.toField K)) * q.toField K * (twoK K * (1 - q.toField K)) =
        (1 / (twoK K * (1 - q.toField K)) * (twoK K * (1 - q.toField K))) * q.toField K := by ac_rfl
    rw [hL, hR, div_mul_cancel _ (ne_of_gt h1mq_pos), div_mul_cancel _ (ne_of_gt twoK_pos),
        div_mul_cancel _ hden2q, mul_one, OrderedField.one_mul]
  rw [hc_q, ← OrderedField.mul_assoc (q.toField K / (1 - q.toField K)), hc_2q]
  simp only [neg_mul]

/-- Exact bridge from `qPullback3Entry` to `quadMat 3 P u`! -/
private theorem qPullback3Entry_den_pos {U : List (List QRat)} {P_up : List QRat}
    (hU : U.all (fun row => row.all (fun x => x.den > 0)) = true)
    (hP : P_up.all (fun x => x.den > 0) = true) (a b : Nat) :
    0 < (qPullback3Entry U P_up a b).den := by
  have hP_ent : ∀ i j, 0 < (qMat3Entry P_up i j).den := by
    intro i j; unfold qMat3Entry; dsimp only
    split <;> first | exact qVecGet_den_pos hP _ | decide
  have hU_ent : ∀ i c, 0 < (qVecGet (U.getD i []) c).den := by
    intro i c
    rw [List.all_eq_true] at hU
    by_cases hi : i < U.length
    · rw [list_getD_lt _ _ hi]
      exact qVecGet_den_pos (hU _ (List.getElem_mem hi)) c
    · rw [list_getD_ge _ _ (Nat.le_of_not_lt hi)]
      unfold qVecGet; simp; decide
  have hstep : ∀ (acc : QRat) (i j : Nat), 0 < acc.den →
      0 < (let uia := qVecGet (U.getD i []) a
           let ujb := qVecGet (U.getD j []) b
           if uia.num == 0 || ujb.num == 0 then acc
           else qRawAdd acc (qRawMul uia (qRawMul (qMat3Entry P_up i j) ujb))).den := by
    intro acc i j hacc
    dsimp only
    split
    · exact hacc
    · exact qRawAdd_den_pos hacc (qRawMul_den_pos (hU_ent i a) (qRawMul_den_pos (hP_ent i j) (hU_ent j b)))
  unfold qPullback3Entry
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
  apply hstep; apply hstep; apply hstep
  apply hstep; apply hstep; apply hstep
  apply hstep; apply hstep; apply hstep
  decide

private theorem quadMat3_pullback_isLinComb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d : Nat} {z : Fin d → E} {U : List (List QRat)} {P_up : List QRat} {u : Fin 3 → E}
    (hU_den : U.all (fun row => row.all (fun x => x.den > 0)) = true)
    (hP_den : P_up.all (fun x => x.den > 0) = true)
    (hu : ∀ i : Fin 3, IsLinComb d z (U.getD i.val []) (u i)) :
    quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u =
      quadMat d (fun a b => (qPullback3Entry U P_up a.val b.val).toField K) z := by
  have hP_ent : ∀ i j, 0 < (qMat3Entry P_up i j).den := by
    intro i j; unfold qMat3Entry; dsimp only
    split <;> first | exact qVecGet_den_pos hP_den _ | decide
  have hU_ent : ∀ i c, 0 < (qVecGet (U.getD i []) c).den := by
    intro i c
    rw [List.all_eq_true] at hU_den
    by_cases hi : i < U.length
    · rw [list_getD_lt _ _ hi]
      exact qVecGet_den_pos (hU_den _ (List.getElem_mem hi)) c
    · rw [list_getD_ge _ _ (Nat.le_of_not_lt hi)]
      unfold qVecGet; simp; decide
  have hstep_toField : ∀ (acc : QRat) (i j a b : Nat), 0 < acc.den →
      (let uia := qVecGet (U.getD i []) a
       let ujb := qVecGet (U.getD j []) b
       if uia.num == 0 || ujb.num == 0 then acc
       else qRawAdd acc (qRawMul uia (qRawMul (qMat3Entry P_up i j) ujb))).toField K =
      acc.toField K + (qVecGet (U.getD i []) a).toField K *
        ((qMat3Entry P_up i j).toField K * (qVecGet (U.getD j []) b).toField K) := by
    intro acc i j a b hacc
    dsimp only
    split
    · next h =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h1 | h2
      · have : (qVecGet (U.getD i []) a).toField K = 0 := by
          unfold QRat.toField; rw [h1, ofInt_zero, zero_div' (ofNat_ne_zero (hU_ent i a))]
        rw [this, zero_mul, add_zero]
      · have : (qVecGet (U.getD j []) b).toField K = 0 := by
          unfold QRat.toField; rw [h2, ofInt_zero, zero_div' (ofNat_ne_zero (hU_ent j b))]
        rw [this, mul_zero, mul_zero, add_zero]
    · rw [qRawAdd_toField hacc (qRawMul_den_pos (hU_ent i a) (qRawMul_den_pos (hP_ent i j) (hU_ent j b))),
          qRawMul_toField (hU_ent i a) (qRawMul_den_pos (hP_ent i j) (hU_ent j b)),
          qRawMul_toField (hP_ent i j) (hU_ent j b)]
  have hstep_den : ∀ (acc : QRat) (i j a b : Nat), 0 < acc.den →
      0 < (let uia := qVecGet (U.getD i []) a
           let ujb := qVecGet (U.getD j []) b
           if uia.num == 0 || ujb.num == 0 then acc
           else qRawAdd acc (qRawMul uia (qRawMul (qMat3Entry P_up i j) ujb))).den := by
    intro acc i j a b hacc
    dsimp only; split
    · exact hacc
    · exact qRawAdd_den_pos hacc (qRawMul_den_pos (hU_ent i a) (qRawMul_den_pos (hP_ent i j) (hU_ent j b)))
  -- Rewrite LHS using isLinComb_ip and swap sums:
  have hL : quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u =
      kSum 3 (fun i => kSum 3 (fun j =>
        quadMat d (fun a b => (qVecGet (U.getD i.val []) a.val).toField K *
          ((qMat3Entry P_up i.val j.val).toField K * (qVecGet (U.getD j.val []) b.val).toField K)) z)) := by
    unfold quadMat
    apply kSum_congr; intro i
    apply kSum_congr; intro j
    rw [isLinComb_ip (hu i) (hu j), ← quadMat_scale]
    apply quadMat_congr; intro a b; ac_rfl
  rw [hL]
  -- Expand kSum 3 to 9 terms and combine into one quadMat d:
  have hexp3 : ∀ (f : Fin 3 → K), kSum 3 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
    intro f; unfold kSum; simp only [kSum.go, OrderedField.zero_add]
  simp only [hexp3, ← quadMat_add]
  apply quadMat_congr; intro a b
  unfold qPullback3Entry
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h0d : 0 < QRat.zero.den := by decide
  have d1 := hstep_den _ 0 0 a.val b.val h0d
  have d2 := hstep_den _ 0 1 a.val b.val d1
  have d3 := hstep_den _ 0 2 a.val b.val d2
  have d4 := hstep_den _ 1 0 a.val b.val d3
  have d5 := hstep_den _ 1 1 a.val b.val d4
  have d6 := hstep_den _ 1 2 a.val b.val d5
  have d7 := hstep_den _ 2 0 a.val b.val d6
  have d8 := hstep_den _ 2 1 a.val b.val d7
  rw [hstep_toField _ 2 2 a.val b.val d8,
      hstep_toField _ 2 1 a.val b.val d7,
      hstep_toField _ 2 0 a.val b.val d6,
      hstep_toField _ 1 2 a.val b.val d5,
      hstep_toField _ 1 1 a.val b.val d4,
      hstep_toField _ 1 0 a.val b.val d3,
      hstep_toField _ 0 2 a.val b.val d2,
      hstep_toField _ 0 1 a.val b.val d1,
      hstep_toField _ 0 0 a.val b.val h0d]
  rw [qrat_zero_toField, OrderedField.zero_add]; ac_rfl

/-- Exact foldl-to-sum bridge for interpolation weighted `f`-balance! -/
private theorem flowBalance_sum_eq {K : Type u} [OrderedField K]
    (nNodes : Nat) (pairs : List (Nat × Nat)) (lam : List QRat) (rhs : List QRat)
    (hpl : pairs.length = lam.length)
    (hp_bnd : pairs.all (fun (i, j) => i < nNodes && j < nNodes) = true)
    (hl_den : lam.all (fun l => l.den > 0) = true)
    (_hr_den : rhs.all (fun r => r.den > 0) = true)
    (hfb : qFlowBalanceOk nNodes pairs lam rhs = true)
    (f : Nat → K) :
    (List.zip pairs lam).foldl (fun acc ((i, j), l) => acc + l.toField K * (f i - f j)) (0 : K) =
      kSum nNodes (fun k => (qVecGet rhs k.val).toField K * f k.val) := by
  have hcoeff_fold : ∀ (k : Nat) (pl : List ((Nat × Nat) × QRat)) (init : QRat),
      0 < init.den → pl.all (fun p => p.2.den > 0) = true →
      0 < (pl.foldl (fun acc ((i, j), l) =>
        let a1 := if i == k then qRawAdd acc l else acc
        if j == k then qRawSub a1 l else a1) init).den ∧
      (pl.foldl (fun acc ((i, j), l) =>
        let a1 := if i == k then qRawAdd acc l else acc
        if j == k then qRawSub a1 l else a1) init).toField K =
      init.toField K + pl.foldl (fun acc ((i, j), l) =>
        acc + ((if i == k then l.toField K else 0) - (if j == k then l.toField K else 0))) (0 : K) := by
    intro k pl
    induction pl with
    | nil => intro init hi _; simp only [List.foldl_nil]; exact ⟨hi, (add_zero _).symm⟩
    | cons hd tl ih =>
      intro init hi hpl_d
      obtain ⟨⟨i, j⟩, l⟩ := hd
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpl_d
      obtain ⟨hld, htld⟩ := hpl_d
      simp only [List.foldl_cons]
      have ha1_d : 0 < (if i == k then qRawAdd init l else init).den := by
        split; exact qRawAdd_den_pos hi hld; exact hi
      have ha2_d : 0 < (if j == k then qRawSub (if i == k then qRawAdd init l else init) l
                        else (if i == k then qRawAdd init l else init)).den := by
        split; exact qRawSub_den_pos ha1_d hld; exact ha1_d
      have hih := ih _ ha2_d htld
      refine ⟨hih.1, ?_⟩
      rw [hih.2]
      have hstep_val :
          (if j == k then qRawSub (if i == k then qRawAdd init l else init) l
           else (if i == k then qRawAdd init l else init)).toField K =
          init.toField K + ((if i == k then l.toField K else 0) - (if j == k then l.toField K else 0)) := by
        by_cases hik : i == k <;> by_cases hjk : j == k
        · simp only [hik, hjk, ↓reduceIte]
          rw [qRawSub_toField (qRawAdd_den_pos hi hld) hld, qRawAdd_toField hi hld]
          simp only [OrderedField.sub_eq_add_neg]; ac_rfl
        · simp only [hik, hjk, Bool.false_eq_true, ↓reduceIte]
          rw [qRawAdd_toField hi hld, OrderedField.sub_eq_add_neg, neg_zero, add_zero]
        · simp only [hik, hjk, Bool.false_eq_true, ↓reduceIte]
          rw [qRawSub_toField hi hld, zero_sub, OrderedField.sub_eq_add_neg]
        · simp only [hik, hjk, Bool.false_eq_true, ↓reduceIte]
          rw [sub_self, add_zero]
      rw [hstep_val]
      -- Shift the foldl accumulator by a constant:
      have hfold_shift : ∀ (xs : List ((Nat × Nat) × QRat)) (c : K),
          xs.foldl (fun acc ((i, j), l) =>
            acc + ((if i == k then l.toField K else 0) - (if j == k then l.toField K else 0))) c =
          c + xs.foldl (fun acc ((i, j), l) =>
            acc + ((if i == k then l.toField K else 0) - (if j == k then l.toField K else 0))) 0 := by
        intro xs
        induction xs with
        | nil => intro c; simp only [List.foldl_nil, add_zero]
        | cons y ys ihy =>
          intro c; simp only [List.foldl_cons, OrderedField.zero_add]
          rw [ihy, ihy ((if y.1.1 == k then y.2.toField K else 0) - (if y.1.2 == k then y.2.toField K else 0)),
              OrderedField.add_assoc]
      rw [OrderedField.zero_add,
          hfold_shift tl ((if i == k then l.toField K else 0) - (if j == k then l.toField K else 0)),
          OrderedField.add_assoc]
  -- Now prove foldl of l*(f i - f j) equals kSum over k of (bal_k * f k):
  have hzip_all : (List.zip pairs lam).all (fun p => (p.1.1 < nNodes && p.1.2 < nNodes) && p.2.den > 0) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨idx, hidx, rfl⟩ := hp
    rw [List.getElem_zip]
    have hi1 : idx < pairs.length := by simp at hidx; omega
    have hi2 : idx < lam.length := by simp at hidx; omega
    rw [List.all_eq_true] at hp_bnd hl_den
    exact (Bool.and_eq_true _ _).mpr ⟨hp_bnd _ (List.getElem_mem hi1), hl_den _ (List.getElem_mem hi2)⟩
  have hdecomp : ∀ (pl : List ((Nat × Nat) × QRat)),
      pl.all (fun p => (p.1.1 < nNodes && p.1.2 < nNodes) && p.2.den > 0) = true →
      pl.foldl (fun acc ((i, j), l) => acc + l.toField K * (f i - f j)) (0 : K) =
      kSum nNodes (fun k =>
        pl.foldl (fun acc ((i, j), l) =>
          acc + ((if i == k.val then l.toField K else 0) - (if j == k.val then l.toField K else 0))) (0 : K) * f k.val) := by
    intro pl hpl_ok
    have hshift1 : ∀ (xs : List ((Nat × Nat) × QRat)) (c : K),
        xs.foldl (fun acc ((i, j), l) => acc + l.toField K * (f i - f j)) c =
        c + xs.foldl (fun acc ((i, j), l) => acc + l.toField K * (f i - f j)) 0 := by
      intro xs; induction xs with
      | nil => intro c; simp only [List.foldl_nil, add_zero]
      | cons y ys ihy =>
        intro c; simp only [List.foldl_cons, OrderedField.zero_add]
        rw [ihy, ihy (y.2.toField K * (f y.1.1 - f y.1.2)), OrderedField.add_assoc]
    have hshift2 : ∀ (k : Nat) (xs : List ((Nat × Nat) × QRat)) (c : K),
        xs.foldl (fun acc ((i, j), l) =>
          acc + ((if i == k then l.toField K else 0) - (if j == k then l.toField K else 0))) c =
        c + xs.foldl (fun acc ((i, j), l) =>
          acc + ((if i == k then l.toField K else 0) - (if j == k then l.toField K else 0))) 0 := by
      intro k xs; induction xs with
      | nil => intro c; simp only [List.foldl_nil, add_zero]
      | cons y ys ihy =>
        intro c; simp only [List.foldl_cons, OrderedField.zero_add]
        rw [ihy, ihy ((if y.1.1 == k then y.2.toField K else 0) - (if y.1.2 == k then y.2.toField K else 0)),
            OrderedField.add_assoc]
    induction pl with
    | nil =>
      simp only [List.foldl_nil]
      rw [kSum_congr (fun _ => zero_mul _), kSum_zero]
    | cons hd tl ih =>
      obtain ⟨⟨i, j⟩, l⟩ := hd
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpl_ok
      obtain ⟨⟨⟨hi_lt, hj_lt⟩, _⟩, htl_ok⟩ := hpl_ok
      simp only [List.foldl_cons, OrderedField.zero_add]
      rw [hshift1 tl, ih htl_ok]
      have hterm : l.toField K * (f i - f j) =
          kSum nNodes (fun k => ((if i == k.val then l.toField K else 0) -
            (if j == k.val then l.toField K else 0)) * f k.val) := by
        have hs1 : kSum nNodes (fun k => (if i == k.val then l.toField K else 0) * f k.val) = l.toField K * f i := by
          have hc : ∀ k : Fin nNodes, (if i == k.val then l.toField K else 0) * f k.val =
              if k.val == i then l.toField K * f i else 0 := by
            intro k
            by_cases heq : k.val = i
            · simp [heq]
            · have b1 : (i == k.val) = false := by cases h : (i == k.val); rfl; exfalso; exact heq (beq_iff_eq.mp h).symm
              have b2 : (k.val == i) = false := by cases h : (k.val == i); rfl; exfalso; exact heq (beq_iff_eq.mp h)
              simp [b1, b2, zero_mul]
          rw [kSum_congr hc]
          exact kSum_single ⟨i, hi_lt⟩ (l.toField K * f i)
        have hs2 : kSum nNodes (fun k => (if j == k.val then l.toField K else 0) * f k.val) = l.toField K * f j := by
          have hc : ∀ k : Fin nNodes, (if j == k.val then l.toField K else 0) * f k.val =
              if k.val == j then l.toField K * f j else 0 := by
            intro k
            by_cases heq : k.val = j
            · simp [heq]
            · have b1 : (j == k.val) = false := by cases h : (j == k.val); rfl; exfalso; exact heq (beq_iff_eq.mp h).symm
              have b2 : (k.val == j) = false := by cases h : (k.val == j); rfl; exfalso; exact heq (beq_iff_eq.mp h)
              simp [b1, b2, zero_mul]
          rw [kSum_congr hc]
          exact kSum_single ⟨j, hj_lt⟩ (l.toField K * f j)
        rw [left_distrib_sub', ← hs1, ← hs2, ← kSum_sub]
        apply kSum_congr; intro k; rw [right_distrib_sub]
      rw [hterm, ← kSum_add]
      apply kSum_congr; intro k
      rw [hshift2 k.val tl ((if i == k.val then l.toField K else 0) - (if j == k.val then l.toField K else 0)),
          right_distrib]
  rw [hdecomp (List.zip pairs lam) hzip_all]
  apply kSum_congr; intro k
  have hfb_k := list_range_all_iff.mp hfb k
  have hfeq := QRat.toField_eq_of_beq (K := K) hfb_k
  have hpl_d : (List.zip pairs lam).all (fun p => p.2.den > 0) = true := by
    rw [List.all_eq_true] at hzip_all ⊢
    intro p hp; exact (Bool.and_eq_true _ _).mp (hzip_all p hp) |>.2
  have hc := (hcoeff_fold k.val (List.zip pairs lam) QRat.zero (by decide) hpl_d).2
  rw [hc, qrat_zero_toField, OrderedField.zero_add] at hfeq
  rw [hfeq]

/-- Helper: foldl subtracting `l * qInterpEntry` matches `quadMat` subtraction! -/
private theorem interpFold_toField {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {d nNodes : Nat} {z : Fin d → E} {q : QRat}
    {X G : List (List QRat)} {x_pts g_pts : Nat → E}
    (hqd : 0 < q.den) (hq1 : QRat.blt q QRat.one = true)
    (hX_den : ∀ i < nNodes, (X.getD i []).all (fun c => c.den > 0) = true)
    (hG_den : ∀ i < nNodes, (G.getD i []).all (fun c => c.den > 0) = true)
    (hX_lc : ∀ i < nNodes, IsLinComb d z (X.getD i []) (x_pts i))
    (hG_lc : ∀ i < nNodes, IsLinComb d z (G.getD i []) (g_pts i))
    (M0 : Fin d → Fin d → QRat) (hM0_d : ∀ a b, 0 < (M0 a b).den)
    (pl : List ((Nat × Nat) × QRat))
    (hpl_ok : pl.all (fun p => (p.1.1 < nNodes && p.1.2 < nNodes) && p.2.den > 0) = true) :
    quadMat d (fun a b =>
      (pl.foldl (fun acc ((i, j), l) =>
        if l.num == 0 then acc
        else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val)))
        (M0 a b)).toField K) z =
    quadMat d (fun a b => (M0 a b).toField K) z -
      pl.foldl (fun acc ((i, j), l) =>
        acc + l.toField K * interpQuad (q.toField K) (x_pts i) (x_pts j) (g_pts i) (g_pts j)) (0 : K) := by
  have hfold_entry : ∀ (a b : Fin d) (init : QRat), 0 < init.den →
      ∀ (xs : List ((Nat × Nat) × QRat)),
      xs.all (fun p => (p.1.1 < nNodes && p.1.2 < nNodes) && p.2.den > 0) = true →
      0 < (xs.foldl (fun acc ((i, j), l) =>
        if l.num == 0 then acc
        else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val))) init).den ∧
      (xs.foldl (fun acc ((i, j), l) =>
        if l.num == 0 then acc
        else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val))) init).toField K =
      init.toField K - xs.foldl (fun acc ((i, j), l) =>
        acc + l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K) (0 : K) := by
    intro a b init hinit xs
    induction xs generalizing init with
    | nil =>
      intro _; refine ⟨hinit, ?_⟩; simp only [List.foldl_nil, OrderedField.sub_eq_add_neg, neg_zero, add_zero]
    | cons hd tl ih =>
      intro hxs
      obtain ⟨⟨i, j⟩, l⟩ := hd
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
      obtain ⟨⟨⟨hi, hj⟩, hld⟩, htl⟩ := hxs
      simp only [List.foldl_cons]
      have hent_d := qInterpEntry_den_pos hqd hq1 (hX_den i hi) (hX_den j hj) (hG_den i hi) (hG_den j hj) a.val b.val
      have hnxt_d : 0 < (if l.num == 0 then init else qRawSub init (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val))).den := by
        split; exact hinit; exact qRawSub_den_pos hinit (qRawMul_den_pos hld hent_d)
      have hih := ih _ hnxt_d htl
      refine ⟨hih.1, ?_⟩
      rw [hih.2]
      have hstep_val :
          (if l.num == 0 then init else qRawSub init (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val))).toField K =
          init.toField K - l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K := by
        split
        · next h0 =>
          have hl0 : l.toField K = 0 := by unfold QRat.toField; rw [beq_iff_eq.mp h0, ofInt_zero, zero_div' (ofNat_ne_zero hld)]
          rw [hl0, zero_mul, OrderedField.sub_eq_add_neg, neg_zero, add_zero]
        · rw [qRawSub_toField hinit (qRawMul_den_pos hld hent_d), qRawMul_toField hld hent_d]
      rw [hstep_val]
      have hsh : ∀ (ys : List ((Nat × Nat) × QRat)) (c : K),
          ys.foldl (fun acc ((i, j), l) =>
            acc + l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K) c =
          c + ys.foldl (fun acc ((i, j), l) =>
            acc + l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K) 0 := by
        intro ys; induction ys with
        | nil => intro c; simp only [List.foldl_nil, add_zero]
        | cons y ys' ihy =>
          intro c; simp only [List.foldl_cons, OrderedField.zero_add]
          rw [ihy, ihy (y.2.toField K * (qInterpEntry q (X.getD y.1.1 []) (X.getD y.1.2 []) (G.getD y.1.1 []) (G.getD y.1.2 []) a.val b.val).toField K),
              OrderedField.add_assoc]
      rw [OrderedField.zero_add,
          hsh tl (l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K)]
      simp only [OrderedField.sub_eq_add_neg, neg_add, OrderedField.add_assoc]
  rw [quadMat_congr (fun a b => (hfold_entry a b (M0 a b) (hM0_d a b) pl hpl_ok).2), quadMat_sub]
  apply congrArg (fun t => quadMat d (fun a b => (M0 a b).toField K) z - t)
  -- Show quadMat of foldl sum == foldl of l * interpQuad:
  have hsh_q : ∀ (ys : List ((Nat × Nat) × QRat)) (c : K),
      ys.foldl (fun acc ((i, j), l) =>
        acc + l.toField K * interpQuad (q.toField K) (x_pts i) (x_pts j) (g_pts i) (g_pts j)) c =
      c + ys.foldl (fun acc ((i, j), l) =>
        acc + l.toField K * interpQuad (q.toField K) (x_pts i) (x_pts j) (g_pts i) (g_pts j)) 0 := by
    intro ys; induction ys with
    | nil => intro c; simp [add_zero]
    | cons y ys' ihy =>
      intro c; simp only [List.foldl_cons, OrderedField.zero_add]
      rw [ihy, ihy (y.2.toField K * interpQuad (q.toField K) (x_pts y.1.1) (x_pts y.1.2) (g_pts y.1.1) (g_pts y.1.2)),
          OrderedField.add_assoc]
  have hsh_e : ∀ (a b : Fin d) (ys : List ((Nat × Nat) × QRat)) (c : K),
      ys.foldl (fun acc ((i, j), l) =>
        acc + l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K) c =
      c + ys.foldl (fun acc ((i, j), l) =>
        acc + l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K) 0 := by
    intro a b ys; induction ys with
    | nil => intro c; simp [add_zero]
    | cons y ys' ihy =>
      intro c; simp only [List.foldl_cons, OrderedField.zero_add]
      rw [ihy, ihy (y.2.toField K * (qInterpEntry q (X.getD y.1.1 []) (X.getD y.1.2 []) (G.getD y.1.1 []) (G.getD y.1.2 []) a.val b.val).toField K),
          OrderedField.add_assoc]
  induction pl with
  | nil => simp only [List.foldl_nil]; exact quadMat_zero z
  | cons hd tl ih =>
    obtain ⟨⟨i, j⟩, l⟩ := hd
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpl_ok
    obtain ⟨⟨⟨hi, hj⟩, _⟩, htl⟩ := hpl_ok
    simp only [List.foldl_cons, OrderedField.zero_add]
    rw [hsh_q tl, ← ih htl]
    have hcongr : quadMat d (fun a b =>
        tl.foldl (fun acc ((i', j'), l') =>
          acc + l'.toField K * (qInterpEntry q (X.getD i' []) (X.getD j' []) (G.getD i' []) (G.getD j' []) a.val b.val).toField K)
          (l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K)) z =
        quadMat d (fun a b =>
          l.toField K * (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val).toField K +
          tl.foldl (fun acc ((i', j'), l') =>
            acc + l'.toField K * (qInterpEntry q (X.getD i' []) (X.getD j' []) (G.getD i' []) (G.getD j' []) a.val b.val).toField K) 0) z :=
      quadMat_congr (fun a b => hsh_e a b tl _) z
    rw [hcongr, quadMat_add, quadMat_scale,
        ← interpQuad_isLinComb hqd hq1 (hX_den i hi) (hX_den j hj) (hG_den i hi) (hG_den j hj)
            (hX_lc i hi) (hX_lc j hj) (hG_lc i hi) (hG_lc j hj)]

/-- Helper: `interpQuad q (x - ref) (y - ref) gx gy = interpQuad q x y gx gy` (translation invariance!). -/
private theorem interpQuad_shift {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (q : K) (x y ref gx gy : E) :
    interpQuad q (x - ref) (y - ref) gx gy = interpQuad q x y gx gy := by
  have hip_l : ∀ w : E, InnerSpace.ip ((x - ref) - (y - ref)) w = InnerSpace.ip (x - y) w := by
    intro w
    simp only [ip_sub_left, OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    have hc : -(InnerSpace.ip ref w) + InnerSpace.ip ref w = 0 := neg_add_cancel _
    have hre : InnerSpace.ip x w + -(InnerSpace.ip ref w) + (-(InnerSpace.ip y w) + InnerSpace.ip ref w) =
        (InnerSpace.ip x w + -(InnerSpace.ip y w)) + (-(InnerSpace.ip ref w) + InnerSpace.ip ref w) := by ac_rfl
    rw [hre, hc, add_zero]
  have hip_r : ∀ w : E, InnerSpace.ip w ((x - ref) - (y - ref)) = InnerSpace.ip w (x - y) := by
    intro w; rw [InnerSpace.ip_comm, hip_l, InnerSpace.ip_comm]
  have hnsq : nsq ((x - ref) - (y - ref)) = nsq (x - y) := by
    unfold nsq; rw [hip_l, hip_r]
  unfold interpQuad
  rw [hip_r gy, hip_r (gx - gy), hnsq]

/-- Helper: `qBuildGDX` rows satisfy length `T + 1`, positive denominators, and `IsLinComb` for `x (k) - x 0`! -/
private theorem qBuildGDX_props {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (steps : List QRat) (hs_den : steps.all (fun s => s.den > 0) = true)
    (x : Nat → E) (g : E → E)
    (hgd : ∀ k : Fin steps.length, x (k.val + 1) = x k.val - InnerSpace.smul (QRat.toField K (qVecGet steps k.val)) (g (x k.val))) :
    let d := steps.length + 1
    let X := qBuildGDX steps
    let z : Fin d → E := fun i => g (x i.val)
    X.length = d ∧
    (∀ i < d, (X.getD i []).length = d ∧ (X.getD i []).all (fun c => c.den > 0) = true ∧
      IsLinComb d z (X.getD i []) (x i - x 0)) := by
  intro d X z
  suffices hgo : ∀ (rem : List QRat) (k : Nat) (cur : List QRat),
      k + rem.length = steps.length →
      (∀ r (hr : r < rem.length), rem[r] = qVecGet steps (k + r)) →
      rem.all (fun s => s.den > 0) = true →
      cur.length = d → cur.all (fun c => c.den > 0) = true →
      IsLinComb d z cur (x k - x 0) →
      let res := qBuildGDX.go d rem k cur
      res.length = rem.length + 1 ∧
      (∀ j < rem.length + 1, (res.getD j []).length = d ∧
        (res.getD j []).all (fun c => c.den > 0) = true ∧
        IsLinComb d z (res.getD j []) (x (k + j) - x 0)) by
    have h0_len : (List.replicate d QRat.zero).length = d := List.length_replicate
    have h0_den : (List.replicate d QRat.zero).all (fun c => c.den > 0) = true := by
      rw [List.all_eq_true]; intro c hc; rw [List.mem_replicate] at hc; rw [hc.2]; decide
    have h0_lc : IsLinComb d z (List.replicate d QRat.zero) (x 0 - x 0) := by
      intro w
      rw [ip_sub_left, sub_self, ← InnerSpace.ip_zero_left (K := K) w]
      exact isLinComb_zero d z w
    have hget : ∀ r (hr : r < steps.length), steps[r] = qVecGet steps (0 + r) := by
      intro r hr; simp only [Nat.zero_add, qVecGet]; rw [list_getD_lt _ _ hr]
    have hres := hgo steps 0 (List.replicate d QRat.zero) (Nat.zero_add _) hget hs_den h0_len h0_den h0_lc
    refine ⟨hres.1, fun i hi => ?_⟩
    have hi' := hres.2 i hi
    simp only [Nat.zero_add] at hi'
    exact hi'
  intro rem
  induction rem with
  | nil =>
    intro k cur _ _ _ hcl hcd hclc
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [qBuildGDX.go, List.getD_cons_zero, Nat.add_zero]
    exact ⟨hcl, hcd, hclc⟩
  | cons h hs ih =>
    intro k cur hklen hmatch hden hcl hcd hclc
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hden
    obtain ⟨hh_den, hhs_den⟩ := hden
    have hk_lt : k < steps.length := by simp at hklen; omega
    have hh_eq : h = qVecGet steps k := by
      have := hmatch 0 (by simp); simp at this; exact this
    let nxt := qVecSub cur (qVecScale h (qBasis d k))
    have hnxt_len : nxt.length = d := by
      simp only [nxt, qVecSub_len, qVecScale_len, qBasis_len, hcl, Nat.min_self]
    have hnxt_den : nxt.all (fun c => c.den > 0) = true :=
      qVecSub_den_pos hcd (qVecScale_den_pos hh_den (qBasis_den_pos d k))
    have hnxt_lc : IsLinComb d z nxt (x (k + 1) - x 0) := by
      have hsub := isLinComb_sub hcl (by rw [qVecScale_len, qBasis_len]) hcd
        (qVecScale_den_pos hh_den (qBasis_den_pos d k))
        hclc (isLinComb_scale hh_den (qBasis_len d k) (qBasis_den_pos d k) (isLinComb_basis d z ⟨k, by omega⟩))
      intro w
      rw [← hsub w, hgd ⟨k, hk_lt⟩, ← hh_eq]
      simp only [z, ip_sub_left, OrderedField.sub_eq_add_neg]; ac_rfl
    have hmatch' : ∀ r (hr : r < hs.length), hs[r] = qVecGet steps (k + 1 + r) := by
      intro r hr
      have := hmatch (r + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      have hidx : k + (r + 1) = k + 1 + r := by omega
      rw [hidx] at this; exact this
    have hih := ih (k + 1) nxt (by simp at hklen; omega) hmatch' hhs_den hnxt_len hnxt_den hnxt_lc
    refine ⟨by simp only [qBuildGDX.go, List.length_cons]; rw [show (qBuildGDX.go d hs (k + 1) nxt).length = hs.length + 1 from hih.1], fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [qBuildGDX.go, List.getD_cons_zero, Nat.add_zero]
      exact ⟨hcl, hcd, hclc⟩
    | succ j' =>
      simp only [qBuildGDX.go, List.getD_cons_succ]
      have hj' : j' < hs.length + 1 := by simp at hj; omega
      have hres := hih.2 j' hj'
      have hidx : k + 1 + j' = k + (j' + 1) := by omega
      rw [hidx] at hres; exact hres

/-- **End-to-End Pure-Kernel Periodic GD Trajectory Theorem!**
    Directly lifts `periodicGDAssemblyOk` + `matFactorOk` (`decide`) to ANY `[OrderedField K]`,
    ANY `[InnerSpace K E]`, and ANY `T`-periodic GD trajectory `(x_k, g_k, f_k)` satisfying
    `SmoothHypoconvexInterp` and `DescentLB`, proving for EVERY `M_blk : Nat`:
      `(1 + 2*p + c1 * (M_blk * T)) * gmin ≤ 2 * ((f(x_0) - f_star) + p * ‖g(x_0)‖²)`. -/
theorem periodicGD_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q c1 pVal : QRat} {steps v lam : List QRat} {pairs : List (Nat × Nat)}
    {r : Nat} {sM sD sW : Int} {M W : List (List Int)} {D : List Int}
    (hasm : periodicGDAssemblyOk q steps c1 pVal v pairs lam sM M = true)
    (hpsd : matFactorOk (steps.length + 1) r sM M sD D sW W = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M_blk : Nat)
    (hlb : DescentLBUpTo f g x f_star (M_blk * steps.length))
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M_blk * steps.length))
    (hgd : ∀ (m : Nat), m < M_blk → ∀ (k : Fin steps.length),
      x (m * steps.length + k.val + 1) =
        x (m * steps.length + k.val) -
          InnerSpace.smul (QRat.toField K (qVecGet steps k.val)) (g (x (m * steps.length + k.val))))
    (hgmin : ∀ k : Nat, k ≤ M_blk * steps.length → gmin ≤ nsq (g (x k))) :
    (1 + twoK K * pVal.toField K + c1.toField K * ofNat K (M_blk * steps.length)) * gmin ≤
      twoK K * ((f (x 0) - f_star) + pVal.toField K * nsq (g (x 0))) := by
  -- Unpack periodicGDAssemblyOk:
  unfold periodicGDAssemblyOk at hasm
  simp only [Bool.and_eq_true] at hasm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hT, hsM⟩, hqd⟩, hq1⟩, hpd⟩, hc1d⟩, hsteps_d⟩, hv_len⟩, hv_d⟩,
    hpl_len⟩, hp_bnd⟩, hlam_d⟩, hp_nn⟩, hlam_nn⟩, hv_nn⟩, hfb⟩, hc1_eq⟩, hS_eq⟩ := hasm
  replace hT : steps.length > 0 := decide_eq_true_eq.mp hT
  replace hsM : sM > 0 := decide_eq_true_eq.mp hsM
  replace hqd : q.den > 0 := decide_eq_true_eq.mp hqd
  replace hpd : pVal.den > 0 := decide_eq_true_eq.mp hpd
  replace hc1d : c1.den > 0 := decide_eq_true_eq.mp hc1d
  replace hv_len : v.length = steps.length + 1 := beq_iff_eq.mp hv_len
  replace hpl_len : pairs.length = lam.length := beq_iff_eq.mp hpl_len
  let T := steps.length
  let d := T + 1
  have hp_K : (0 : K) ≤ pVal.toField K := by
    have h := QRat.toField_le_of_ble (K := K) hp_nn
    rw [qrat_zero_toField] at h; exact h
  have hv_sum_eq : c1.toField K * ofNat K T = twoK K * (qSumList v).toField K := by
    have hce := QRat.toField_eq_of_beq (K := K) hc1_eq
    have h2d : 0 < (QRat.ofInt 2).den := by decide
    have hTd : 0 < (QRat.ofInt (Int.ofNat T)).den := by show 0 < 1; omega
    have hTn : (0 : Int) < Int.ofNat T := Int.ofNat_lt.mpr hT
    rw [qRawDivPos_toField (qRawMul_den_pos h2d (qSumList_den_pos hv_d)) hTd hTn,
        qRawMul_toField h2d (qSumList_den_pos hv_d), QRat.toField_ofInt, QRat.toField_ofInt,
        show ofInt K (2 : Int) = twoK K from ofNat_two_eq_twoK] at hce
    rw [hce]
    exact div_mul_cancel _ (ofNat_ne_zero hT)
  -- Prove per-block descent for every block index m < M_blk:
  have hblock : ∀ m : Nat, m < M_blk → (qSumList v).toField K * gmin ≤
      (f (x (m * T)) - f (x ((m + 1) * T))) +
        pVal.toField K * (nsq (g (x (m * T))) - nsq (g (x ((m + 1) * T)))) := by
    intro m hmM
    let xm : Nat → E := fun k => x (m * T + k)
    let z : Fin d → E := fun i => g (xm i.val)
    have hgd_m : ∀ k : Fin steps.length, xm (k.val + 1) =
        xm k.val - InnerSpace.smul (QRat.toField K (qVecGet steps k.val)) (g (xm k.val)) := by
      intro k; exact hgd m hmM k
    have hX := qBuildGDX_props steps hsteps_d xm g hgd_m
    let X := qBuildGDX steps
    let G := (List.range d).map (fun r => qBasis d r)
    have hG_den : ∀ i < d, (G.getD i []).all (fun c => c.den > 0) = true := by
      intro i hi
      simp only [G]; rw [list_getD_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      exact qBasis_den_pos d i
    have hG_lc : ∀ i < d, IsLinComb d z (G.getD i []) (g (xm i)) := by
      intro i hi
      simp only [G]; rw [list_getD_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      exact isLinComb_basis d z ⟨i, hi⟩
    have hX_den : ∀ i < d, (X.getD i []).all (fun c => c.den > 0) = true := fun i hi => (hX.2 i hi).2.1
    have hX_lc : ∀ i < d, IsLinComb d z (X.getD i []) (xm i - xm 0) := fun i hi => (hX.2 i hi).2.2
    -- 1. Nonnegative weighted sum of interpolations:
    have hzip_ok : (List.zip pairs lam).all (fun p => (p.1.1 < d && p.1.2 < d) && p.2.den > 0) = true := by
      rw [List.all_eq_true]; intro p hp
      rw [List.mem_iff_getElem] at hp; obtain ⟨idx, hidx, rfl⟩ := hp; rw [List.getElem_zip]
      have hi1 : idx < pairs.length := by simp at hidx; omega
      have hi2 : idx < lam.length := by simp at hidx; omega
      rw [List.all_eq_true] at hp_bnd hlam_d
      exact (Bool.and_eq_true _ _).mpr ⟨hp_bnd _ (List.getElem_mem hi1), hlam_d _ (List.getElem_mem hi2)⟩
    have hzip_nn : (List.zip pairs lam).all (fun p => QRat.ble QRat.zero p.2) = true := by
      rw [List.all_eq_true]; intro p hp
      rw [List.mem_iff_getElem] at hp; obtain ⟨idx, hidx, rfl⟩ := hp; rw [List.getElem_zip]
      have hi2 : idx < lam.length := by simp at hidx; omega
      rw [List.all_eq_true] at hlam_nn; exact hlam_nn _ (List.getElem_mem hi2)
    have hsum_interp_nn :
        0 ≤ (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
          acc + l.toField K * (f (xm i) - f (xm j))) 0 +
          (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
            acc + l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) 0 := by
      have hmT_le : (m + 1) * T ≤ M_blk * T := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hmM)
      rw [Nat.add_mul, Nat.one_mul] at hmT_le
      suffices ∀ (pl : List ((Nat × Nat) × QRat)),
          pl.all (fun p => (p.1.1 < d && p.1.2 < d) && p.2.den > 0) = true →
          pl.all (fun p => QRat.ble QRat.zero p.2) = true →
          ∀ (a1 a2 : K), 0 ≤ a1 + a2 →
          0 ≤ pl.foldl (fun acc ((i, j), l) => acc + l.toField K * (f (xm i) - f (xm j))) a1 +
              pl.foldl (fun acc ((i, j), l) =>
                acc + l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) a2 from
        this (List.zip pairs lam) hzip_ok hzip_nn 0 0 (by rw [add_zero]; exact OrderedField.le_refl 0)
      intro pl; induction pl with
      | nil => intro _ _ a1 a2 h; exact h
      | cons hd tl ih =>
        intro hok hnn a1 a2 ha
        obtain ⟨⟨i, j⟩, l⟩ := hd
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok hnn
        simp only [List.foldl_cons]
        apply ih hok.2 hnn.2
        have hl_nn : (0 : K) ≤ l.toField K := by
          have h := QRat.toField_le_of_ble (K := K) hnn.1
          rw [qrat_zero_toField] at h; exact h
        have hi_le : m * T + i ≤ M_blk * T := by omega
        have hj_le : m * T + j ≤ M_blk * T := by omega
        have hqi : 0 ≤ f (xm i) - f (xm j) + interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j)) := by
          rw [interpQuad_shift]; exact hinterp (m * T + i) (m * T + j) hi_le hj_le
        have hterm := OrderedField.mul_nonneg hl_nn hqi
        rw [OrderedField.left_distrib] at hterm
        have hcomb := add_nonneg ha hterm
        have hre : a1 + a2 + (l.toField K * (f (xm i) - f (xm j)) +
            l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) =
          (a1 + l.toField K * (f (xm i) - f (xm j))) +
          (a2 + l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) := by ac_rfl
        rw [hre] at hcomb; exact hcomb
    -- 2. Apply flowBalance_sum_eq:
    let rhs := (List.range d).map (fun k =>
      if k == 0 then QRat.one else if k == T then QRat.neg QRat.one else QRat.zero)
    have hrhs_d : rhs.all (fun r => r.den > 0) = true := by
      rw [List.all_eq_true]; intro r hr
      simp only [rhs, List.mem_map] at hr; obtain ⟨k, _, rfl⟩ := hr
      split; decide; split; decide; decide
    have hf_eq := flowBalance_sum_eq d pairs lam rhs hpl_len hp_bnd hlam_d hrhs_d hfb (fun i => f (xm i))
    have hrhs_eval : kSum d (fun k => (qVecGet rhs k.val).toField K * f (xm k.val)) = f (xm 0) - f (xm T) := by
      have hsplit : ∀ k : Fin d, (qVecGet rhs k.val).toField K * f (xm k.val) =
          (if k.val == 0 then f (xm 0) else 0) - (if k.val == T then f (xm T) else 0) := by
        intro k
        simp only [rhs, qVecGet]; rw [list_getD_lt _ _ (by simp [k.isLt]), List.getElem_map, List.getElem_range]
        by_cases hk0 : k.val == 0
        · have hk0' : k.val = 0 := beq_iff_eq.mp hk0
          have hkT : (0 == T) = false := by cases h : (0 == T); rfl; exfalso; have := beq_iff_eq.mp h; omega
          simp only [hk0', beq_self_eq_true, hkT, Bool.false_eq_true, ↓reduceIte]
          have h1K : QRat.one.toField K = 1 := by
            rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
          rw [h1K, OrderedField.one_mul, OrderedField.sub_eq_add_neg, neg_zero, add_zero]
        · by_cases hkT : k.val == T
          · have hkT' : k.val = T := beq_iff_eq.mp hkT
            have hk0f : (T == 0) = false := by cases h : (T == 0); rfl; exfalso; have := beq_iff_eq.mp h; omega
            simp only [hkT', hk0f, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            have hm1K : (QRat.neg QRat.one).toField K = -1 := by
              rw [QRat.toField_neg (by decide), show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
            rw [hm1K, neg_mul, OrderedField.one_mul, zero_sub]
          · simp only [hk0, hkT, Bool.false_eq_true, ↓reduceIte, qrat_zero_toField, zero_mul, sub_self]
      rw [kSum_congr hsplit, kSum_sub,
          kSum_single ⟨0, by omega⟩ (f (xm 0)),
          kSum_single ⟨T, by omega⟩ (f (xm T))]
    rw [hrhs_eval] at hf_eq
    -- 3. Quadratic form from matFactor_sound + hS_eq + interpFold_toField:
    have hS_nn := matFactor_sound (K := K) hpsd z
    have hS_match : quadMat d (fun i j => ofInt K (intMatGet M i.val j.val) / ofInt K sM) z =
        pVal.toField K * (nsq (z ⟨0, by omega⟩) - nsq (z ⟨T, by omega⟩)) -
        kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a)) -
        (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
          acc + l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) 0 := by
      have hent_eq : ∀ a b : Fin d,
          ofInt K (intMatGet M a.val b.val) / ofInt K sM =
          ((List.zip pairs lam).foldl (fun acc ((i, j), l) =>
            if l.num == 0 then acc
            else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val)))
            QRat.zero).toField K +
          (if a.val == 0 && b.val == 0 then pVal.toField K else 0) -
          (if a.val == T && b.val == T then pVal.toField K else 0) -
          (if a.val == b.val then (qVecGet v a.val).toField K else 0) := by
        intro a b
        have hab := list_range_all_iff.mp (list_range_all_iff.mp hS_eq a) b
        have heq := (QRat.toField_eq_of_beq (K := K) hab).symm
        have hsM_eq : (QRat.mk (intMatGet M a.val b.val) sM.natAbs).toField K =
            ofInt K (intMatGet M a.val b.val) / ofInt K sM := by
          unfold QRat.toField
          have hcast : ofNat K sM.natAbs = ofInt K sM := by
            cases hs : sM with
            | ofNat k => rfl
            | negSucc _ => rw [hs] at hsM; exact absurd hsM (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _)))
          rw [hcast]
        rw [hsM_eq] at heq
        simp only [← Bool.and_eq_true] at heq
        rw [heq]
        -- Helper: foldl preserves den > 0:
        have hfold_d : ∀ (init : QRat) (xs : List ((Nat × Nat) × QRat)), 0 < init.den →
            xs.all (fun p => (p.1.1 < d && p.1.2 < d) && p.2.den > 0) = true →
            0 < (xs.foldl (fun acc ((i, j), l) =>
              if l.num == 0 then acc
              else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val))) init).den := by
          intro init xs; induction xs generalizing init with
          | nil => intro hi _; exact hi
          | cons hd tl ihl =>
            intro hi hxs
            obtain ⟨⟨i, j⟩, l⟩ := hd
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
            simp only [List.foldl_cons]
            apply ihl _ _ hxs.2
            split; exact hi
            exact qRawSub_den_pos hi (qRawMul_den_pos hxs.1.2
              (qInterpEntry_den_pos hqd hq1 (hX_den i hxs.1.1.1) (hX_den j hxs.1.1.2)
                (hG_den i hxs.1.1.1) (hG_den j hxs.1.1.2) a.val b.val))
        have hsi_d := hfold_d QRat.zero (List.zip pairs lam) (by decide) hzip_ok
        let sI := (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
            if l.num == 0 then acc
            else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val)))
            QRat.zero
        have hsP_d : 0 < (if a.val == 0 && b.val == 0 then qRawAdd sI pVal
                          else if a.val == T && b.val == T then qRawSub sI pVal else sI).den := by
          split; exact qRawAdd_den_pos hsi_d hpd
          split; exact qRawSub_den_pos hsi_d hpd
          exact hsi_d
        have hsP_val : (if a.val == 0 && b.val == 0 then qRawAdd sI pVal
                        else if a.val == T && b.val == T then qRawSub sI pVal else sI).toField K =
            sI.toField K + (if a.val == 0 && b.val == 0 then pVal.toField K else 0) -
              (if a.val == T && b.val == T then pVal.toField K else 0) := by
          by_cases h00 : a.val == 0 && b.val == 0
          · have ha0 : a.val = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h00).1
            have hTT : (a.val == T && b.val == T) = false := by
              cases h : (a.val == T); simp; exfalso; have := beq_iff_eq.mp h; omega
            simp only [h00, hTT, Bool.false_eq_true, ↓reduceIte]
            rw [qRawAdd_toField hsi_d hpd, OrderedField.sub_eq_add_neg, neg_zero, add_zero]
          · by_cases hTT : a.val == T && b.val == T
            · simp only [h00, hTT, Bool.false_eq_true, ↓reduceIte]
              rw [qRawSub_toField hsi_d hpd, add_zero]
            · simp only [h00, hTT, Bool.false_eq_true, ↓reduceIte, add_zero]
              rw [OrderedField.sub_eq_add_neg, neg_zero, add_zero]
        by_cases hab_eq : a.val == b.val
        · simp only [hab_eq, ↓reduceIte]
          rw [qRawSub_toField hsP_d (qVecGet_den_pos hv_d a.val), hsP_val]
        · simp only [hab_eq, Bool.false_eq_true, ↓reduceIte]
          rw [hsP_val, OrderedField.sub_eq_add_neg _ 0, neg_zero, add_zero]
      rw [quadMat_congr hent_eq, quadMat_sub, quadMat_sub, quadMat_add,
          interpFold_toField hqd hq1 hX_den hG_den hX_lc hG_lc (fun _ _ => QRat.zero) (fun _ _ => by decide) (List.zip pairs lam) hzip_ok]
      have h0q : quadMat d (fun _ _ => QRat.zero.toField K) z = 0 := by
        rw [quadMat_congr (fun _ _ => qrat_zero_toField), quadMat_zero]
      rw [h0q, zero_sub, quadMat_single ⟨0, by omega⟩ (pVal.toField K) z,
          quadMat_single ⟨T, by omega⟩ (pVal.toField K) z]
      have hv_diag : quadMat d (fun a b => if a.val == b.val then (qVecGet v a.val).toField K else 0) z =
          kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a)) := by
        unfold quadMat nsq
        apply kSum_congr; intro a
        have h1 : ∀ b : Fin d, (if a.val == b.val then (qVecGet v a.val).toField K else 0) * InnerSpace.ip (z a) (z b) =
            if b.val == a.val then (qVecGet v a.val).toField K * InnerSpace.ip (z a) (z a) else 0 := by
          intro b
          by_cases hba : b.val = a.val
          · have hb : b = a := Fin.ext hba
            subst hb; simp
          · have b1 : (a.val == b.val) = false := by cases h : (a.val == b.val); rfl; exfalso; exact hba (beq_iff_eq.mp h).symm
            have b2 : (b.val == a.val) = false := by cases h : (b.val == a.val); rfl; exfalso; exact hba (beq_iff_eq.mp h)
            simp [b1, b2, zero_mul]
        rw [kSum_congr h1, kSum_single a]
      rw [hv_diag]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]; ac_rfl
    -- 4. Combine hS_nn + hsum_interp_nn and lower-bound ∑ v_a ‖g_a‖² ≥ (∑ v) * gmin:
    rw [hS_match] at hS_nn
    rw [hf_eq] at hsum_interp_nn
    have hcomb := add_nonneg hsum_interp_nn hS_nn
    have hsimp : (f (xm 0) - f (xm T)) +
        (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
          acc + l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) 0 +
        (pVal.toField K * (nsq (z ⟨0, by omega⟩) - nsq (z ⟨T, by omega⟩)) -
          kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a)) -
          (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
            acc + l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) 0) =
        ((f (xm 0) - f (xm T)) + pVal.toField K * (nsq (z ⟨0, by omega⟩) - nsq (z ⟨T, by omega⟩))) -
          kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a)) := by
      simp only [OrderedField.sub_eq_add_neg]
      let Q := (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
        acc + l.toField K * interpQuad (q.toField K) (xm i - xm 0) (xm j - xm 0) (g (xm i)) (g (xm j))) 0
      change f (xm 0) + -(f (xm T)) + Q +
          (pVal.toField K * (nsq (z ⟨0, by omega⟩) + -nsq (z ⟨T, by omega⟩)) +
            -(kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a))) + -Q) =
          f (xm 0) + -(f (xm T)) + pVal.toField K * (nsq (z ⟨0, by omega⟩) + -nsq (z ⟨T, by omega⟩)) +
            -(kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a)))
      have hc : Q + -Q = 0 := OrderedField.add_neg_cancel Q
      have hre : f (xm 0) + -(f (xm T)) + Q +
          (pVal.toField K * (nsq (z ⟨0, by omega⟩) + -nsq (z ⟨T, by omega⟩)) +
            -(kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a))) + -Q) =
          (f (xm 0) + -(f (xm T)) + pVal.toField K * (nsq (z ⟨0, by omega⟩) + -nsq (z ⟨T, by omega⟩)) +
            -(kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a)))) + (Q + -Q) := by ac_rfl
      rw [hre, hc, add_zero]
    rw [hsimp] at hcomb
    have hdrop := sub_nonneg.mp hcomb
    have hv_lb : (qSumList v).toField K * gmin ≤ kSum d (fun a => (qVecGet v a.val).toField K * nsq (z a)) := by
      rw [qSumList_toField hv_d]
      have hlen_eq : v.length = d := hv_len
      rw [OrderedField.mul_comm, kSum_mul_left]
      have hle_sum : ∀ (k : Nat) (hk : k ≤ d),
          kSum.go d (fun a => gmin * (qVecGet v a.val).toField K) k hk ≤
          kSum.go d (fun a => (qVecGet v a.val).toField K * nsq (z a)) k hk := by
        intro k; induction k with
        | zero => intro _; exact OrderedField.le_refl 0
        | succ j ihj =>
          intro hj
          simp only [kSum.go]
          apply add_le_add (ihj (Nat.le_of_succ_le hj))
          rw [OrderedField.mul_comm gmin]
          have hidx_le : m * T + j ≤ M_blk * T := by
            have h1 : (m + 1) * T ≤ M_blk * T := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hmM)
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          exact mul_le_mul_of_nonneg_left (hgmin (m * T + j) hidx_le) (qVecGet_nonneg hv_nn j)
      have hcast : kSum v.length (fun i => gmin * (qVecGet v i.val).toField K) =
          kSum d (fun a => gmin * (qVecGet v a.val).toField K) :=
        kSum_eq_of_eq hlen_eq (fun i => gmin * (qVecGet v i).toField K)
      rw [hcast]
      exact hle_sum d (Nat.le_refl d)
    have hres := OrderedField.le_trans hv_lb hdrop
    have hidx0 : xm 0 = x (m * T) := by simp [xm]
    have hidxT : xm T = x ((m + 1) * T) := by simp [xm, Nat.add_mul]
    simpa only [z, hidx0, hidxT] using hres
  -- Telescope across M_blk periods using SmoothClass.periodic_gd_telescope_with_lb!
  have htele := periodic_gd_telescope_with_lb M_blk hlb hp_K (hgmin (M_blk * T) (Nat.le_refl _)) hblock
  have hscaled := mul_le_mul_of_nonneg_left htele (le_of_lt twoK_pos)
  have hlhs : twoK K * ((1 / twoK K + pVal.toField K + ofNat K M_blk * (qSumList v).toField K) * gmin) =
      (1 + twoK K * pVal.toField K + c1.toField K * ofNat K (M_blk * T)) * gmin := by
    rw [← OrderedField.mul_assoc, OrderedField.left_distrib, OrderedField.left_distrib,
        mul_div_cancel 1 (ne_of_gt twoK_pos),
        OrderedField.mul_comm (ofNat K M_blk) ((qSumList v).toField K),
        ← OrderedField.mul_assoc (twoK K), ← hv_sum_eq, ofNat_mul]
    have hre : c1.toField K * ofNat K T * ofNat K M_blk = c1.toField K * (ofNat K M_blk * ofNat K T) := by ac_rfl
    rw [hre]
  rw [hlhs] at hscaled
  exact hscaled

/-- Explicit `finMin` corollary for discrete Periodic GD directly bounding `min_{0 ≤ k ≤ M_blk*T} ‖g(x_k)‖²`
    with strictly finite-horizon hypotheses on `0..M_blk*T`. -/
theorem periodicGD_trajectory_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q c1 pVal : QRat} {steps v lam : List QRat} {pairs : List (Nat × Nat)}
    {r : Nat} {sM sD sW : Int} {M W : List (List Int)} {D : List Int}
    (hasm : periodicGDAssemblyOk q steps c1 pVal v pairs lam sM M = true)
    (hpsd : matFactorOk (steps.length + 1) r sM M sD D sW W = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    (M_blk : Nat)
    (hlb : DescentLBUpTo f g x f_star (M_blk * steps.length))
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M_blk * steps.length))
    (hgd : ∀ (m : Nat), m < M_blk → ∀ (k : Fin steps.length),
      x (m * steps.length + k.val + 1) =
        x (m * steps.length + k.val) -
          InnerSpace.smul (QRat.toField K (qVecGet steps k.val)) (g (x (m * steps.length + k.val)))) :
    (1 + twoK K * pVal.toField K + c1.toField K * ofNat K (M_blk * steps.length)) *
        finMin (fun k => nsq (g (x k))) (M_blk * steps.length) ≤
      twoK K * ((f (x 0) - f_star) + pVal.toField K * nsq (g (x 0))) :=
  periodicGD_trajectory_with_lb hasm hpsd M_blk hlb hinterp hgd
    (finMin_le (fun k => nsq (g (x k))) (M_blk * steps.length))

/-- Helper: `qBuildHBX` rows satisfy length `T + 3`, positive denominators, and `IsLinComb` for `x k - x 1` and `x(T+1) - x T`! -/
private theorem qBuildHBX_props {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (alphas betas : List QRat) (hlen : alphas.length = betas.length)
    (ha_den : alphas.all (fun a => a.den > 0) = true)
    (hb_den : betas.all (fun b => b.den > 0) = true)
    (x : Nat → E) (g : E → E)
    (hhb : ∀ k : Fin alphas.length,
      x (k.val + 2) - x (k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val)) (x (k.val + 1) - x k.val)) :
    let T := alphas.length
    let d := T + 3
    let (X, dT) := qBuildHBX alphas betas
    let z : Fin d → E := fun i =>
      if i.val = 0 then x 1 - x 0 else g (x (i.val - 1))
    X.length = T + 2 ∧
    (∀ i < T + 2, (X.getD i []).length = d ∧ (X.getD i []).all (fun c => c.den > 0) = true ∧
      IsLinComb d z (X.getD i []) (x i - x 1)) ∧
    dT.length = d ∧ dT.all (fun c => c.den > 0) = true ∧
    IsLinComb d z dT (x (T + 1) - x T) := by
  intro T d
  let z : Fin d → E := fun i => if i.val = 0 then x 1 - x 0 else g (x (i.val - 1))
  suffices hgo : ∀ (as bs : List QRat) (k : Nat) (xcur dprev : List QRat),
      as.length = bs.length → k + as.length = T →
      (∀ r (hr : r < as.length), as[r] = qVecGet alphas (k + r)) →
      (∀ r (hr : r < bs.length), bs[r] = qVecGet betas (k + r)) →
      as.all (fun a => a.den > 0) = true → bs.all (fun b => b.den > 0) = true →
      xcur.length = d → xcur.all (fun c => c.den > 0) = true → IsLinComb d z xcur (x (k + 1) - x 1) →
      dprev.length = d → dprev.all (fun c => c.den > 0) = true → IsLinComb d z dprev (x (k + 1) - x k) →
      let (tailX, dT) := qBuildHBX.go d as bs k xcur dprev
      tailX.length = as.length + 1 ∧
      (∀ j < as.length + 1, (tailX.getD j []).length = d ∧
        (tailX.getD j []).all (fun c => c.den > 0) = true ∧
        IsLinComb d z (tailX.getD j []) (x (k + 1 + j) - x 1)) ∧
      dT.length = d ∧ dT.all (fun c => c.den > 0) = true ∧
      IsLinComb d z dT (x (T + 1) - x T) by
    unfold qBuildHBX
    have hx1_len : (List.replicate d QRat.zero).length = d := List.length_replicate
    have hx1_den : (List.replicate d QRat.zero).all (fun c => c.den > 0) = true := by
      rw [List.all_eq_true]; intro c hc; rw [List.mem_replicate] at hc; rw [hc.2]; decide
    have hx1_lc : IsLinComb d z (List.replicate d QRat.zero) (x 1 - x 1) := by
      intro w
      rw [ip_sub_left, sub_self, ← InnerSpace.ip_zero_left (K := K) w]
      exact isLinComb_zero d z w
    have he0_lc : IsLinComb d z (qBasis d 0) (x 1 - x 0) := by
      have hz0 : z ⟨0, by omega⟩ = x 1 - x 0 := by simp [z]
      rw [← hz0]; exact isLinComb_basis d z ⟨0, by omega⟩
    have hma : ∀ r (hr : r < alphas.length), alphas[r] = qVecGet alphas (0 + r) := by
      intro r hr; simp only [Nat.zero_add, qVecGet]; rw [list_getD_lt _ _ hr]
    have hmb : ∀ r (hr : r < betas.length), betas[r] = qVecGet betas (0 + r) := by
      intro r hr; simp only [Nat.zero_add, qVecGet]; rw [list_getD_lt _ _ hr]
    have hres := hgo alphas betas 0 (List.replicate d QRat.zero) (qBasis d 0) hlen (Nat.zero_add T)
      hma hmb ha_den hb_den hx1_len hx1_den hx1_lc (qBasis_len d 0) (qBasis_den_pos d 0) he0_lc
    dsimp only at hres ⊢
    rcases hpair : qBuildHBX.go d alphas betas 0 (List.replicate d QRat.zero) (qBasis d 0) with ⟨tailX, dT⟩
    rw [hpair] at hres
    refine ⟨by simp [hres.1]; omega, fun i hi => ?_, hres.2.2⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      have hx0_len : (qVecScale (QRat.neg QRat.one) (qBasis d 0)).length = d := by
        rw [qVecScale_len, qBasis_len]
      have hx0_den : (qVecScale (QRat.neg QRat.one) (qBasis d 0)).all (fun c => c.den > 0) = true :=
        qVecScale_den_pos (by decide) (qBasis_den_pos d 0)
      have hx0_lc : IsLinComb d z (qVecScale (QRat.neg QRat.one) (qBasis d 0)) (x 0 - x 1) := by
        have hsc := isLinComb_scale (K := K) (E := E) (by decide : 0 < (QRat.neg QRat.one).den)
          (qBasis_len d 0) (qBasis_den_pos d 0) he0_lc
        intro w
        rw [← hsc w, InnerSpace.ip_smul_left]
        have hm1 : (QRat.neg QRat.one).toField K = -1 := by
          rw [QRat.toField_neg (by decide), show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
        rw [hm1, neg_mul, OrderedField.one_mul, ip_sub_left, ip_sub_left]
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
      exact ⟨hx0_len, hx0_den, hx0_lc⟩
    | succ j =>
      simp only [List.getD_cons_succ]
      have hresj := hres.2.1 j (by omega)
      have hidx : 0 + 1 + j = j + 1 := by omega
      rw [hidx] at hresj; exact hresj
  -- Induction on as, bs:
  intro as
  induction as with
  | nil =>
    intro bs k xcur dprev hlen_ab hkT _ _ _ _ hxl hxd hxlc hdl hdd hdlc
    cases bs with
    | nil =>
      have hk_eq : k = T := by simp at hkT; omega
      subst hk_eq
      refine ⟨rfl, fun j hj => ?_, hdl, hdd, hdlc⟩
      simp only [List.length_nil] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [List.getD_cons_zero, Nat.add_zero]
      exact ⟨hxl, hxd, hxlc⟩
    | cons _ _ => simp at hlen_ab
  | cons a as' ih =>
    intro bs k xcur dprev hlen_ab hkT hma hmb had hbd hxl hxd hxlc hdl hdd hdlc
    cases bs with
    | nil => simp at hlen_ab
    | cons b bs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_ab
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at had hbd
      obtain ⟨ha_d, has_d⟩ := had
      obtain ⟨hb_d, hbs_d⟩ := hbd
      have hk_lt : k < T := by simp at hkT; omega
      have ha_eq : a = qVecGet alphas k := by have := hma 0 (by simp); simp at this; exact this
      have hb_eq : b = qVecGet betas k := by have := hmb 0 (by simp); simp at this; exact this
      let gk1 := qBasis d (k + 2)
      let dnext := qVecAdd (qVecScale (QRat.neg a) gk1) (qVecScale b dprev)
      let xnext := qVecAdd xcur dnext
      have hgk1_lc : IsLinComb d z gk1 (g (x (k + 1))) := by
        have hzk : z ⟨k + 2, by omega⟩ = g (x (k + 1)) := by simp [z]
        rw [← hzk]; exact isLinComb_basis d z ⟨k + 2, by omega⟩
      have hdnext_len : dnext.length = d := by
        simp only [dnext, qVecAdd_len, qVecScale_len, gk1, qBasis_len, hdl, Nat.min_self]
      have hdnext_den : dnext.all (fun c => c.den > 0) = true :=
        qVecAdd_den_pos (qVecScale_den_pos ha_d (qBasis_den_pos d (k + 2))) (qVecScale_den_pos hb_d hdd)
      have hdnext_lc : IsLinComb d z dnext (x (k + 2) - x (k + 1)) := by
        have hstep := hhb ⟨k, hk_lt⟩
        rw [← ha_eq, ← hb_eq, ← QRat.toField_neg (K := K) ha_d] at hstep
        rw [hstep]
        exact isLinComb_add (by rw [qVecScale_len, qBasis_len]) (by rw [qVecScale_len, hdl])
          (qVecScale_den_pos ha_d (qBasis_den_pos d (k + 2))) (qVecScale_den_pos hb_d hdd)
          (isLinComb_scale ha_d (qBasis_len d (k + 2)) (qBasis_den_pos d (k + 2)) hgk1_lc)
          (isLinComb_scale hb_d hdl hdd hdlc)
      have hxnext_len : xnext.length = d := by
        simp only [xnext, qVecAdd_len, hxl, hdnext_len, Nat.min_self]
      have hxnext_den : xnext.all (fun c => c.den > 0) = true := qVecAdd_den_pos hxd hdnext_den
      have hxnext_lc : IsLinComb d z xnext (x (k + 2) - x 1) := by
        have hadd := isLinComb_add hxl hdnext_len hxd hdnext_den hxlc hdnext_lc
        intro w
        rw [← hadd w, InnerSpace.ip_add_left, ip_sub_left, ip_sub_left, ip_sub_left]
        simp only [OrderedField.sub_eq_add_neg]
        have hc : InnerSpace.ip (x (k + 1)) w + -(InnerSpace.ip (x (k + 1)) w) = 0 := OrderedField.add_neg_cancel _
        have hre : InnerSpace.ip (x (k + 1)) w + -(InnerSpace.ip (x 1) w) +
            (InnerSpace.ip (x (k + 2)) w + -(InnerSpace.ip (x (k + 1)) w)) =
            (InnerSpace.ip (x (k + 2)) w + -(InnerSpace.ip (x 1) w)) +
            (InnerSpace.ip (x (k + 1)) w + -(InnerSpace.ip (x (k + 1)) w)) := by ac_rfl
        rw [hre, hc, add_zero]
      have hma' : ∀ r (hr : r < as'.length), as'[r] = qVecGet alphas (k + 1 + r) := by
        intro r hr
        have h1 : (a :: as')[r + 1]'(by simp; omega) = qVecGet alphas (k + (r + 1)) := hma (r + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h1
        have hi : k + (r + 1) = k + 1 + r := by omega
        rw [hi] at h1; exact h1
      have hmb' : ∀ r (hr : r < bs'.length), bs'[r] = qVecGet betas (k + 1 + r) := by
        intro r hr
        have h1 : (b :: bs')[r + 1]'(by simp; omega) = qVecGet betas (k + (r + 1)) := hmb (r + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h1
        have hi : k + (r + 1) = k + 1 + r := by omega
        rw [hi] at h1; exact h1
      have hih := ih bs' (k + 1) xnext dnext hlen_ab (by simp at hkT; omega) hma' hmb' has_d hbs_d
        hxnext_len hxnext_den hxnext_lc hdnext_len hdnext_den hdnext_lc
      unfold qBuildHBX.go
      dsimp only at hih ⊢
      rcases hp : qBuildHBX.go d as' bs' (k + 1) xnext dnext with ⟨rest, dT⟩
      rw [hp] at hih
      refine ⟨by simp [hih.1], fun j hj => ?_, hih.2.2⟩
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        exact ⟨hxl, hxd, hxlc⟩
      | succ j' =>
        simp only [List.getD_cons_succ]
        have hres := hih.2.1 j' (by simp at hj; omega)
        have hidx : k + 1 + 1 + j' = k + 1 + (j' + 1) := by omega
        rw [hidx] at hres; exact hres

/-- Periodic Heavy-Ball Lyapunov state potential `Φ(m)` at block boundary `m`. -/
def hbBlockPot {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    (T : Nat) (cf : QRat) (P_up : List QRat) (f : E → K) (g : E → E) (x : Nat → E) (f_star : K) (m : Nat) : K :=
  cf.toField K * (f (x (m * T)) - f_star) +
  (1 - cf.toField K) * (f (x (m * T + 1)) - f_star) +
  quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K)
    (fun i => match i.val with
      | 0 => x (m * T + 1) - x (m * T)
      | 1 => g (x (m * T))
      | _ => g (x (m * T + 1)))

/-- Helper: per-block Heavy-Ball Lyapunov drop lifted from `periodicHBStepAssemblyOk` + `P_psd` + `S_step_psd`! -/
private theorem periodicHB_block_core {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q c1 cf : QRat} {alphas betas v P_up lam : List QRat} {pairs : List (Nat × Nat)}
    {rP rS : Nat} {sP sDP sWP sS sDS sWS : Int}
    {MP WP MS WS : List (List Int)} {DP DS : List Int}
    (hasm : periodicHBStepAssemblyOk q alphas betas c1 cf v P_up pairs lam sP MP sS MS = true)
    (hP : matFactorOk 3 rP sP MP sDP DP sWP WP = true)
    (hS : matFactorOk (alphas.length + 3) rS sS MS sDS DS sWS WS = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M_blk : Nat)
    (hlb : DescentLBUpTo f g x f_star (M_blk * alphas.length + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M_blk * alphas.length + 1))
    (hhb : ∀ (m : Nat), m < M_blk → ∀ (k : Fin alphas.length),
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val)))
    (hgmin : ∀ k : Nat, k ≤ M_blk * alphas.length + 1 → gmin ≤ nsq (g (x k))) :
    let T := alphas.length
    let V := hbBlockPot T cf P_up f g x f_star
    let v0 := (qVecGet v 0).toField K
    let v1 := (qVecGet v 1).toField K
    let v_sum := (qSumList v).toField K
    let v_rest := v_sum - v0 - v1
    (0 < T) ∧
    (0 ≤ v_sum) ∧
    (c1.toField K = twoK K * v_sum / ofNat K T) ∧
    ((1 / twoK K) * gmin ≤ V M_blk) ∧
    (1 ≤ M_blk → v0 * nsq (g (x 0)) + v1 * nsq (g (x 1)) + v_rest * gmin ≤ V 0 - V 1) ∧
    (∀ m : Nat, m < M_blk → v_sum * gmin ≤ V m - V (m + 1)) := by
  unfold periodicHBStepAssemblyOk at hasm
  simp only [Bool.and_eq_true] at hasm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hT, hsP⟩, hsS⟩, hqd⟩, hq1⟩, hc1d⟩, hcfd⟩, hab_len⟩, ha_d⟩, hb_d⟩,
    hv_len⟩, hv_d⟩, hP_len⟩, hP_d⟩, hpl_len⟩, hp_bnd⟩, hlam_d⟩, hcf0⟩, hcf1⟩, hlam_nn⟩, hv_nn⟩,
    hfb⟩, hc1_eq⟩, hP_eq⟩, hS_eq⟩ := hasm
  replace hT : alphas.length > 0 := decide_eq_true_eq.mp hT
  replace hsP : sP > 0 := decide_eq_true_eq.mp hsP
  replace hsS : sS > 0 := decide_eq_true_eq.mp hsS
  replace hqd : q.den > 0 := decide_eq_true_eq.mp hqd
  replace hc1d : c1.den > 0 := decide_eq_true_eq.mp hc1d
  replace hcfd : cf.den > 0 := decide_eq_true_eq.mp hcfd
  replace hab_len : alphas.length = betas.length := beq_iff_eq.mp hab_len
  replace hv_len : v.length = alphas.length + 2 := beq_iff_eq.mp hv_len
  replace hP_len : P_up.length = 6 := beq_iff_eq.mp hP_len
  replace hpl_len : pairs.length = lam.length := beq_iff_eq.mp hpl_len
  let T := alphas.length
  let d := T + 3
  let V := hbBlockPot T cf P_up f g x f_star
  have h1K : QRat.one.toField K = 1 := by
    rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
  have hcf_nn : (0 : K) ≤ cf.toField K := by
    have h := QRat.toField_le_of_ble (K := K) hcf0; rw [qrat_zero_toField] at h; exact h
  have h1mcf_nn : (0 : K) ≤ 1 - cf.toField K := by
    have h := QRat.toField_le_of_ble (K := K) hcf1; rw [h1K] at h; exact sub_nonneg.mpr h
  have hv_sum_nn : (0 : K) ≤ (qSumList v).toField K := qSumList_nonneg hv_d hv_nn
  have hc1_val : c1.toField K = twoK K * (qSumList v).toField K / ofNat K T := by
    have hce := QRat.toField_eq_of_beq (K := K) hc1_eq
    have h2d : 0 < (QRat.ofInt 2).den := by decide
    have hTd : 0 < (QRat.ofInt (Int.ofNat T)).den := by show 0 < 1; omega
    have hTn : (0 : Int) < Int.ofNat T := Int.ofNat_lt.mpr hT
    rw [qRawDivPos_toField (qRawMul_den_pos h2d (qSumList_den_pos hv_d)) hTd hTn,
        qRawMul_toField h2d (qSumList_den_pos hv_d), QRat.toField_ofInt, QRat.toField_ofInt,
        show ofInt K (2 : Int) = twoK K from ofNat_two_eq_twoK] at hce
    exact hce
  -- 1. P_up PSD => V m ≥ (1/2) * gmin for all m!
  have hP_nonneg : ∀ u : Fin 3 → E,
      0 ≤ quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u := by
    intro u
    have hpsd := matFactor_sound (K := K) hP u
    have heq : ∀ i j : Fin 3,
        ofInt K (intMatGet MP i.val j.val) / ofInt K sP = (qMat3Entry P_up i.val j.val).toField K := by
      intro i j
      have hij := list_range_all_iff.mp (list_range_all_iff.mp hP_eq i) j
      have h := (QRat.toField_eq_of_beq (K := K) hij).symm
      have hsP_cast : ofNat K sP.natAbs = ofInt K sP := by
        cases hs : sP with
        | ofNat k => rfl
        | negSucc _ => rw [hs] at hsP; exact absurd hsP (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _)))
      unfold QRat.toField at h; rw [hsP_cast] at h; exact h
    rw [quadMat_congr heq] at hpsd; exact hpsd
  have hV_M : (1 / twoK K) * gmin ≤ V M_blk := by
    unfold V hbBlockPot
    have h1 : cf.toField K * ((1 / twoK K) * gmin) ≤ cf.toField K * (f (x (M_blk * T)) - f_star) :=
      mul_le_mul_of_nonneg_left
        (OrderedField.le_trans
          (mul_le_mul_of_nonneg_left (hgmin (M_blk * T) (Nat.le_succ (M_blk * T))) (div_nonneg (le_of_lt OrderedField.zero_lt_one) twoK_pos))
          (hlb (M_blk * T) (Nat.le_succ (M_blk * T))))
        hcf_nn
    have h2 : (1 - cf.toField K) * ((1 / twoK K) * gmin) ≤ (1 - cf.toField K) * (f (x (M_blk * T + 1)) - f_star) :=
      mul_le_mul_of_nonneg_left
        (OrderedField.le_trans
          (mul_le_mul_of_nonneg_left (hgmin (M_blk * T + 1) (Nat.le_refl _)) (div_nonneg (le_of_lt OrderedField.zero_lt_one) twoK_pos))
          (hlb (M_blk * T + 1) (Nat.le_refl _)))
        h1mcf_nn
    have h12 := add_le_add h1 h2
    have hlhs : cf.toField K * ((1 / twoK K) * gmin) + (1 - cf.toField K) * ((1 / twoK K) * gmin) =
        (1 / twoK K) * gmin := by
      rw [← right_distrib, OrderedField.sub_eq_add_neg]
      have hc : cf.toField K + (1 + -(cf.toField K)) = 1 := by
        have hre : cf.toField K + (1 + -(cf.toField K)) = 1 + (cf.toField K + -(cf.toField K)) := by ac_rfl
        rw [hre, OrderedField.add_neg_cancel, add_zero]
      rw [hc, OrderedField.one_mul]
    rw [hlhs] at h12
    have h3 := add_le_add h12 (hP_nonneg (fun i => match i.val with
      | 0 => x (M_blk * T + 1) - x (M_blk * T)
      | 1 => g (x (M_blk * T))
      | _ => g (x (M_blk * T + 1))))
    rw [add_zero] at h3; exact h3
  -- 2. Exact per-block inequality: ∑_{r=0}^{T+1} v_r * ‖g(x(m*T+r))‖² ≤ V m - V (m+1) for m < M_blk!
  have hblock_exact : ∀ m : Nat, m < M_blk →
      kSum (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (x (m * T + r.val)))) ≤ V m - V (m + 1) := by
    intro m hmM
    let xm : Nat → E := fun k => x (m * T + k)
    let z : Fin d → E := fun i => if i.val = 0 then xm 1 - xm 0 else g (xm (i.val - 1))
    have hhb_m : ∀ k : Fin alphas.length,
        xm (k.val + 2) - xm (k.val + 1) =
          InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (xm (k.val + 1))) +
          InnerSpace.smul (QRat.toField K (qVecGet betas k.val)) (xm (k.val + 1) - xm k.val) := by
      intro k; exact hhb m hmM k
    have hX := qBuildHBX_props alphas betas hab_len ha_d hb_d xm g hhb_m
    rcases hpair : qBuildHBX alphas betas with ⟨X, dT⟩
    rw [hpair] at hX
    let G := (List.range (T + 2)).map (fun r => qBasis d (r + 1))
    have hG_den : ∀ i < T + 2, (G.getD i []).all (fun c => c.den > 0) = true := by
      intro i hi
      simp only [G]; rw [list_getD_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      exact qBasis_den_pos d (i + 1)
    have hG_lc : ∀ i < T + 2, IsLinComb d z (G.getD i []) (g (xm i)) := by
      intro i hi
      simp only [G]; rw [list_getD_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      have hzi : z ⟨i + 1, by omega⟩ = g (xm i) := by simp [z]
      rw [← hzi]; exact isLinComb_basis d z ⟨i + 1, by omega⟩
    have hX_den : ∀ i < T + 2, (X.getD i []).all (fun c => c.den > 0) = true := fun i hi => (hX.2.1 i hi).2.1
    have hX_lc : ∀ i < T + 2, IsLinComb d z (X.getD i []) (xm i - xm 1) := fun i hi => (hX.2.1 i hi).2.2
    let U0 := [qBasis d 0, G.getD 0 [], G.getD 1 []]
    let UT := [dT, G.getD T [], G.getD (T + 1) []]
    have hU0_den : U0.all (fun row => row.all (fun c => c.den > 0)) = true := by
      simp only [U0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨qBasis_den_pos d 0, hG_den 0 (by omega), hG_den 1 (by omega)⟩
    have hUT_den : UT.all (fun row => row.all (fun c => c.den > 0)) = true := by
      simp only [UT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨hX.2.2.2.1, hG_den T (by omega), hG_den (T + 1) (by omega)⟩
    let u0 : Fin 3 → E := fun i => match i.val with
      | 0 => xm 1 - xm 0
      | 1 => g (xm 0)
      | _ => g (xm 1)
    let uT : Fin 3 → E := fun i => match i.val with
      | 0 => xm (T + 1) - xm T
      | 1 => g (xm T)
      | _ => g (xm (T + 1))
    have hu0_lc : ∀ i : Fin 3, IsLinComb d z (U0.getD i.val []) (u0 i) := by
      intro i
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        simp only [U0, u0, List.getD_cons_zero]
        have hz0 : z ⟨0, by omega⟩ = xm 1 - xm 0 := by simp [z]
        rw [← hz0]; exact isLinComb_basis d z ⟨0, by omega⟩
      | 1 => simp only [U0, u0, List.getD_cons_succ, List.getD_cons_zero]; exact hG_lc 0 (by omega)
      | 2 => simp only [U0, u0, List.getD_cons_succ, List.getD_cons_zero]; exact hG_lc 1 (by omega)
      | n + 3 => omega
    have huT_lc : ∀ i : Fin 3, IsLinComb d z (UT.getD i.val []) (uT i) := by
      intro i
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => simp only [UT, uT, List.getD_cons_zero]; exact hX.2.2.2.2
      | 1 => simp only [UT, uT, List.getD_cons_succ, List.getD_cons_zero]; exact hG_lc T (by omega)
      | 2 => simp only [UT, uT, List.getD_cons_succ, List.getD_cons_zero]; exact hG_lc (T + 1) (by omega)
      | n + 3 => omega
    have hzip_ok : (List.zip pairs lam).all (fun p => (p.1.1 < T + 2 && p.1.2 < T + 2) && p.2.den > 0) = true := by
      rw [List.all_eq_true]; intro p hp
      rw [List.mem_iff_getElem] at hp; obtain ⟨idx, hidx, rfl⟩ := hp; rw [List.getElem_zip]
      have hi1 : idx < pairs.length := by simp at hidx; omega
      have hi2 : idx < lam.length := by simp at hidx; omega
      rw [List.all_eq_true] at hp_bnd hlam_d
      exact (Bool.and_eq_true _ _).mpr ⟨hp_bnd _ (List.getElem_mem hi1), hlam_d _ (List.getElem_mem hi2)⟩
    have hzip_nn : (List.zip pairs lam).all (fun p => QRat.ble QRat.zero p.2) = true := by
      rw [List.all_eq_true]; intro p hp
      rw [List.mem_iff_getElem] at hp; obtain ⟨idx, hidx, rfl⟩ := hp; rw [List.getElem_zip]
      have hi2 : idx < lam.length := by simp at hidx; omega
      rw [List.all_eq_true] at hlam_nn; exact hlam_nn _ (List.getElem_mem hi2)
    -- Nonnegative weighted sum of interpolations:
    have hsum_interp_nn :
        0 ≤ (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
          acc + l.toField K * (f (xm i) - f (xm j))) 0 +
          (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
            acc + l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) 0 := by
      have hmT_le : (m + 1) * T ≤ M_blk * T := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hmM)
      rw [Nat.add_mul, Nat.one_mul] at hmT_le
      suffices ∀ (pl : List ((Nat × Nat) × QRat)),
          pl.all (fun p => (p.1.1 < T + 2 && p.1.2 < T + 2) && p.2.den > 0) = true →
          pl.all (fun p => QRat.ble QRat.zero p.2) = true →
          ∀ (a1 a2 : K), 0 ≤ a1 + a2 →
          0 ≤ pl.foldl (fun acc ((i, j), l) => acc + l.toField K * (f (xm i) - f (xm j))) a1 +
              pl.foldl (fun acc ((i, j), l) =>
                acc + l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) a2 from
        this (List.zip pairs lam) hzip_ok hzip_nn 0 0 (by rw [add_zero]; exact OrderedField.le_refl 0)
      intro pl; induction pl with
      | nil => intro _ _ a1 a2 h; exact h
      | cons hd tl ih =>
        intro hok hnn a1 a2 ha
        obtain ⟨⟨i, j⟩, l⟩ := hd
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok hnn
        simp only [List.foldl_cons]
        apply ih hok.2 hnn.2
        have hl_nn : (0 : K) ≤ l.toField K := by
          have h := QRat.toField_le_of_ble (K := K) hnn.1; rw [qrat_zero_toField] at h; exact h
        have hi_le : m * T + i ≤ M_blk * T + 1 := by omega
        have hj_le : m * T + j ≤ M_blk * T + 1 := by omega
        have hqi : 0 ≤ f (xm i) - f (xm j) + interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j)) := by
          rw [interpQuad_shift]; exact hinterp (m * T + i) (m * T + j) hi_le hj_le
        have hterm := OrderedField.mul_nonneg hl_nn hqi
        rw [OrderedField.left_distrib] at hterm
        have hcomb := add_nonneg ha hterm
        have hre : a1 + a2 + (l.toField K * (f (xm i) - f (xm j)) +
            l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) =
          (a1 + l.toField K * (f (xm i) - f (xm j))) +
          (a2 + l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) := by ac_rfl
        rw [hre] at hcomb; exact hcomb
    -- Flow balance:
    let rhs := (List.range (T + 2)).map (fun k =>
      let r0 := if k == 0 then cf else QRat.zero
      let r1 := if k == 1 then qRawAdd r0 (qRawSub QRat.one cf) else r0
      let r2 := if k == T then qRawSub r1 cf else r1
      if k == T + 1 then qRawSub r2 (qRawSub QRat.one cf) else r2)
    have hrhs_d : rhs.all (fun r => r.den > 0) = true := by
      rw [List.all_eq_true]; intro r hr
      simp only [rhs, List.mem_map] at hr; obtain ⟨k, _, rfl⟩ := hr
      let r0 := if k == 0 then cf else QRat.zero
      let r1 := if k == 1 then qRawAdd r0 (qRawSub QRat.one cf) else r0
      let r2 := if k == T then qRawSub r1 cf else r1
      have d0 : 0 < r0.den := by dsimp only [r0]; split; exact hcfd; decide
      have d1 : 0 < r1.den := by dsimp only [r1]; split; exact qRawAdd_den_pos d0 (qRawSub_den_pos (by decide) hcfd); exact d0
      have d2 : 0 < r2.den := by dsimp only [r2]; split; exact qRawSub_den_pos d1 hcfd; exact d1
      apply decide_eq_true_eq.mpr
      change 0 < (if k == T + 1 then qRawSub r2 (qRawSub QRat.one cf) else r2).den
      split; exact qRawSub_den_pos d2 (qRawSub_den_pos (by decide) hcfd); exact d2
    have hf_eq := flowBalance_sum_eq (T + 2) pairs lam rhs hpl_len hp_bnd hlam_d hrhs_d hfb (fun i => f (xm i))
    have hrhs_eval : kSum (T + 2) (fun k => (qVecGet rhs k.val).toField K * f (xm k.val)) =
        (cf.toField K * (f (xm 0) - f_star) + (1 - cf.toField K) * (f (xm 1) - f_star)) -
        (cf.toField K * (f (xm T) - f_star) + (1 - cf.toField K) * (f (xm (T + 1)) - f_star)) := by
      have hsplit : ∀ k : Fin (T + 2), (qVecGet rhs k.val).toField K * f (xm k.val) =
          (if k.val == 0 then cf.toField K * f (xm 0) else 0) +
          (if k.val == 1 then (1 - cf.toField K) * f (xm 1) else 0) -
          (if k.val == T then cf.toField K * f (xm T) else 0) -
          (if k.val == T + 1 then (1 - cf.toField K) * f (xm (T + 1)) else 0) := by
        intro k
        simp only [rhs, qVecGet]; rw [list_getD_lt _ _ (by simp [k.isLt]), List.getElem_map, List.getElem_range]
        let r0 := if k.val == 0 then cf else QRat.zero
        let r1 := if k.val == 1 then qRawAdd r0 (qRawSub QRat.one cf) else r0
        let r2 := if k.val == T then qRawSub r1 cf else r1
        have d0 : 0 < r0.den := by dsimp only [r0]; split; exact hcfd; decide
        have d1 : 0 < r1.den := by dsimp only [r1]; split; exact qRawAdd_den_pos d0 (qRawSub_den_pos (by decide) hcfd); exact d0
        have d2 : 0 < r2.den := by dsimp only [r2]; split; exact qRawSub_den_pos d1 hcfd; exact d1
        have hv0 : r0.toField K = if k.val == 0 then cf.toField K else 0 := by
          dsimp only [r0]; split <;> simp [qrat_zero_toField]
        have hv1 : r1.toField K =
            (if k.val == 0 then cf.toField K else 0) + (if k.val == 1 then 1 - cf.toField K else 0) := by
          dsimp only [r1]
          by_cases h1 : k.val == 1
          · simp only [h1, ↓reduceIte]
            rw [qRawAdd_toField d0 (qRawSub_den_pos (by decide) hcfd),
                qRawSub_toField (by decide) hcfd, h1K, hv0]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, hv0, add_zero]
        have hv2 : r2.toField K =
            (if k.val == 0 then cf.toField K else 0) + (if k.val == 1 then 1 - cf.toField K else 0) -
              (if k.val == T then cf.toField K else 0) := by
          dsimp only [r2]
          by_cases hTk : k.val == T
          · simp only [hTk, ↓reduceIte]; rw [qRawSub_toField d1 hcfd, hv1]
          · simp only [hTk, Bool.false_eq_true, ↓reduceIte, hv1]
            rw [OrderedField.sub_eq_add_neg _ 0, neg_zero, add_zero]
        have hv3 : (if k.val == T + 1 then qRawSub r2 (qRawSub QRat.one cf) else r2).toField K =
            (if k.val == 0 then cf.toField K else 0) + (if k.val == 1 then 1 - cf.toField K else 0) -
              (if k.val == T then cf.toField K else 0) - (if k.val == T + 1 then 1 - cf.toField K else 0) := by
          by_cases hT1 : k.val == T + 1
          · simp only [hT1, ↓reduceIte]
            rw [qRawSub_toField d2 (qRawSub_den_pos (by decide) hcfd), qRawSub_toField (by decide) hcfd, h1K, hv2]
          · simp only [hT1, Bool.false_eq_true, ↓reduceIte, hv2]
            rw [OrderedField.sub_eq_add_neg _ 0, neg_zero, add_zero]
        rw [hv3, right_distrib_sub, right_distrib_sub, right_distrib]
        have hm : ∀ (n : Nat) (c : K), (if k.val == n then c else 0) * f (xm k.val) =
            if k.val == n then c * f (xm n) else 0 := by
          intro n c; by_cases h : k.val == n
          · have hn : k.val = n := beq_iff_eq.mp h; simp [hn]
          · simp [h, zero_mul]
        rw [hm 0, hm 1, hm T, hm (T + 1)]
      rw [kSum_congr hsplit, kSum_sub, kSum_sub, kSum_add,
          kSum_single ⟨0, by omega⟩, kSum_single ⟨1, by omega⟩,
          kSum_single ⟨T, by omega⟩, kSum_single ⟨T + 1, by omega⟩]
      let omcf : K := 1 - cf.toField K
      change cf.toField K * f (xm 0) + omcf * f (xm 1) - cf.toField K * f (xm T) - omcf * f (xm (T + 1)) =
          (cf.toField K * (f (xm 0) - f_star) + omcf * (f (xm 1) - f_star)) -
          (cf.toField K * (f (xm T) - f_star) + omcf * (f (xm (T + 1)) - f_star))
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
      have c1 : -(cf.toField K * f_star) + cf.toField K * f_star = 0 := neg_add_cancel _
      have c2 : -(omcf * f_star) + omcf * f_star = 0 := neg_add_cancel _
      have hre :
          cf.toField K * f (xm 0) + -(cf.toField K * f_star) +
            (omcf * f (xm 1) + -(omcf * f_star)) +
          (-(cf.toField K * f (xm T)) + cf.toField K * f_star +
            (-(omcf * f (xm (T + 1))) + omcf * f_star)) =
          (cf.toField K * f (xm 0) + omcf * f (xm 1) +
            -(cf.toField K * f (xm T)) + -(omcf * f (xm (T + 1)))) +
          ((-(cf.toField K * f_star) + cf.toField K * f_star) +
            (-(omcf * f_star) + omcf * f_star)) := by ac_rfl
      rw [hre, c1, c2, add_zero, add_zero]
    rw [hrhs_eval] at hf_eq
    -- Match S_step quadratic form:
    have hS_nn := matFactor_sound (K := K) hS z
    have hS_match : quadMat d (fun i j => ofInt K (intMatGet MS i.val j.val) / ofInt K sS) z =
        quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u0 -
        quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) uT -
        kSum (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (xm r.val))) -
        (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
          acc + l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) 0 := by
      let M0 : Fin d → Fin d → QRat := fun a b => qRawSub (qPullback3Entry U0 P_up a.val b.val) (qPullback3Entry UT P_up a.val b.val)
      have hM0_d : ∀ a b : Fin d, 0 < (M0 a b).den := fun a b =>
        qRawSub_den_pos (qPullback3Entry_den_pos hU0_den hP_d a.val b.val)
                        (qPullback3Entry_den_pos hUT_den hP_d a.val b.val)
      have hent_eq : ∀ a b : Fin d,
          ofInt K (intMatGet MS a.val b.val) / ofInt K sS =
          ((List.zip pairs lam).foldl (fun acc ((i, j), l) =>
            if l.num == 0 then acc
            else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val)))
            (M0 a b)).toField K -
          (if a.val == b.val && a.val > 0 then (qVecGet v (a.val - 1)).toField K else 0) := by
        intro a b
        have hab := list_range_all_iff.mp (list_range_all_iff.mp hS_eq a) b
        have heq := (QRat.toField_eq_of_beq (K := K) hab).symm
        have hsS_cast : ofNat K sS.natAbs = ofInt K sS := by
          cases hs : sS with
          | ofNat k => rfl
          | negSucc _ => rw [hs] at hsS; exact absurd hsS (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _)))
        have hsS_eq : (QRat.mk (intMatGet MS a.val b.val) sS.natAbs).toField K =
            ofInt K (intMatGet MS a.val b.val) / ofInt K sS := by unfold QRat.toField; rw [hsS_cast]
        rw [hsS_eq] at heq
        simp only [hpair, ← Bool.and_eq_true] at heq
        rw [heq]
        have hfold_d : ∀ (init : QRat) (xs : List ((Nat × Nat) × QRat)), 0 < init.den →
            xs.all (fun p => (p.1.1 < T + 2 && p.1.2 < T + 2) && p.2.den > 0) = true →
            0 < (xs.foldl (fun acc ((i, j), l) =>
              if l.num == 0 then acc
              else qRawSub acc (qRawMul l (qInterpEntry q (X.getD i []) (X.getD j []) (G.getD i []) (G.getD j []) a.val b.val))) init).den := by
          intro init xs; induction xs generalizing init with
          | nil => intro hi _; exact hi
          | cons hd tl ihl =>
            intro hi hxs; obtain ⟨⟨i, j⟩, l⟩ := hd
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
            simp only [List.foldl_cons]
            apply ihl _ _ hxs.2
            split; exact hi
            exact qRawSub_den_pos hi (qRawMul_den_pos hxs.1.2
              (qInterpEntry_den_pos hqd hq1 (hX_den i hxs.1.1.1) (hX_den j hxs.1.1.2)
                (hG_den i hxs.1.1.1) (hG_den j hxs.1.1.2) a.val b.val))
        have hsi_d := hfold_d (M0 a b) (List.zip pairs lam) (hM0_d a b) hzip_ok
        by_cases hcond : a.val == b.val && a.val > 0
        · simp only [hcond, ↓reduceIte]
          exact qRawSub_toField hsi_d (qVecGet_den_pos hv_d (a.val - 1))
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          rw [OrderedField.sub_eq_add_neg _ 0, neg_zero, add_zero]
      rw [quadMat_congr hent_eq, quadMat_sub,
          interpFold_toField hqd hq1 hX_den hG_den hX_lc hG_lc M0 hM0_d (List.zip pairs lam) hzip_ok]
      have hM0_q : quadMat d (fun a b => (M0 a b).toField K) z =
          quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u0 -
          quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) uT := by
        rw [quadMat_congr (fun a b => qRawSub_toField
              (qPullback3Entry_den_pos hU0_den hP_d a.val b.val)
              (qPullback3Entry_den_pos hUT_den hP_d a.val b.val)),
            quadMat_sub,
            ← quadMat3_pullback_isLinComb hU0_den hP_d hu0_lc,
            ← quadMat3_pullback_isLinComb hUT_den hP_d huT_lc]
      have hv_diag : quadMat d (fun a b => if a.val == b.val && a.val > 0 then (qVecGet v (a.val - 1)).toField K else 0) z =
          kSum (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (xm r.val))) := by
        have h1 : quadMat d (fun a b => if a.val == b.val && a.val > 0 then (qVecGet v (a.val - 1)).toField K else 0) z =
            kSum d (fun a => if a.val > 0 then (qVecGet v (a.val - 1)).toField K * nsq (z a) else 0) := by
          unfold quadMat nsq
          apply kSum_congr; intro a
          by_cases ha0 : a.val > 0
          · have h2 : ∀ b : Fin d,
                (if a.val == b.val && a.val > 0 then (qVecGet v (a.val - 1)).toField K else 0) * InnerSpace.ip (z a) (z b) =
                if b.val == a.val then (qVecGet v (a.val - 1)).toField K * InnerSpace.ip (z a) (z a) else 0 := by
              intro b
              by_cases hba : b.val = a.val
              · have hb : b = a := Fin.ext hba; subst hb; simp [ha0]
              · have b1 : (a.val == b.val) = false := by cases h : (a.val == b.val); rfl; exfalso; exact hba (beq_iff_eq.mp h).symm
                have b2 : (b.val == a.val) = false := by cases h : (b.val == a.val); rfl; exfalso; exact hba (beq_iff_eq.mp h)
                simp [b1, b2, zero_mul]
            rw [kSum_congr h2, kSum_single a]; simp [ha0]
          · simp only [ha0, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [kSum_congr (fun _ => zero_mul _), kSum_zero]
        rw [h1]
        -- Shift index a = r + 1 from d = (T + 2) + 1 down to T + 2:
        suffices ∀ (k : Nat) (hk : k ≤ T + 2),
            kSum.go d (fun a => if a.val > 0 then (qVecGet v (a.val - 1)).toField K * nsq (z a) else 0)
              (k + 1) (by omega) =
            kSum.go (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (xm r.val))) k hk from
          this (T + 2) (Nat.le_refl (T + 2))
        intro k; induction k with
        | zero => intro _; simp [kSum.go, add_zero]
        | succ j ihj =>
          intro hj
          simp only [kSum.go]
          have hih := ihj (Nat.le_of_succ_le hj)
          have hpos : j + 1 > 0 := by omega
          have hzj : z ⟨j + 1, by omega⟩ = g (xm j) := by simp [z]
          simp only [hpos, ↓reduceIte, Nat.add_sub_cancel, hzj]
          exact congrArg (fun t => t + (qVecGet v j).toField K * nsq (g (xm j))) hih
      rw [hM0_q, hv_diag]
      simp only [OrderedField.sub_eq_add_neg]; ac_rfl
    -- Combine hS_nn + hsum_interp_nn:
    rw [hS_match] at hS_nn
    rw [hf_eq] at hsum_interp_nn
    have hcomb := add_nonneg hsum_interp_nn hS_nn
    have hQ_cancel :
        ((cf.toField K * (f (xm 0) - f_star) + (1 - cf.toField K) * (f (xm 1) - f_star)) -
         (cf.toField K * (f (xm T) - f_star) + (1 - cf.toField K) * (f (xm (T + 1)) - f_star))) +
        (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
          acc + l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) 0 +
        (quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u0 -
         quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) uT -
         kSum (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (xm r.val))) -
         (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
           acc + l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) 0) =
        (V m - V (m + 1)) - kSum (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (xm r.val))) := by
      have hVm : V m = cf.toField K * (f (xm 0) - f_star) + (1 - cf.toField K) * (f (xm 1) - f_star) +
          quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u0 := by
        unfold V hbBlockPot; simp only [xm, u0, Nat.add_zero]
      have hVm1 : V (m + 1) = cf.toField K * (f (xm T) - f_star) + (1 - cf.toField K) * (f (xm (T + 1)) - f_star) +
          quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) uT := by
        unfold V hbBlockPot
        have h1 : (m + 1) * T = m * T + T := by rw [Nat.add_mul, Nat.one_mul]
        simp only [xm, uT, h1, Nat.add_assoc]
      rw [hVm, hVm1]
      simp only [OrderedField.sub_eq_add_neg, neg_add]
      let Q := (List.zip pairs lam).foldl (fun acc ((i, j), l) =>
        acc + l.toField K * interpQuad (q.toField K) (xm i - xm 1) (xm j - xm 1) (g (xm i)) (g (xm j))) 0
      have hc : Q + -Q = 0 := OrderedField.add_neg_cancel Q
      change _ + Q + (_ + -Q) = _
      have hre :
          (cf.toField K * (f (xm 0) + -f_star) + (1 + -cf.toField K) * (f (xm 1) + -f_star) +
            (-(cf.toField K * (f (xm T) + -f_star)) + -((1 + -cf.toField K) * (f (xm (T + 1)) + -f_star))) + Q) +
          (quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u0 +
            -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) uT) +
            -(kSum (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (xm r.val)))) + -Q) =
          (cf.toField K * (f (xm 0) + -f_star) + (1 + -cf.toField K) * (f (xm 1) + -f_star) +
            quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u0 +
            (-(cf.toField K * (f (xm T) + -f_star)) + -((1 + -cf.toField K) * (f (xm (T + 1)) + -f_star)) +
              -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) uT)) +
            -(kSum (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (xm r.val))))) + (Q + -Q) := by ac_rfl
      rw [hre, hc, add_zero]
    rw [hQ_cancel] at hcomb
    exact sub_nonneg.mp hcomb
  -- 3. Derive hblock_rest and hblock0 from hblock_exact (strictly within finite horizon M_blk * T + 1):
  have hblock_all : ∀ m : Nat, m < M_blk → (qSumList v).toField K * gmin ≤ V m - V (m + 1) := by
    intro m hmM
    apply OrderedField.le_trans _ (hblock_exact m hmM)
    rw [qSumList_toField hv_d, OrderedField.mul_comm, kSum_mul_left,
        kSum_eq_of_eq hv_len (fun r => gmin * (qVecGet v r).toField K)]
    suffices ∀ (k : Nat) (hk : k ≤ T + 2),
        kSum.go (T + 2) (fun r => gmin * (qVecGet v r.val).toField K) k hk ≤
        kSum.go (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (x (m * T + r.val)))) k hk from
      this (T + 2) (Nat.le_refl (T + 2))
    intro k; induction k with
    | zero => intro _; exact OrderedField.le_refl 0
    | succ j ihj =>
      intro hj; simp only [kSum.go]
      apply add_le_add (ihj (Nat.le_of_succ_le hj))
      rw [OrderedField.mul_comm gmin]
      have hidx_le : m * T + j ≤ M_blk * T + 1 := by
        have h1 : (m + 1) * T ≤ M_blk * T := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hmM)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      exact mul_le_mul_of_nonneg_left (hgmin (m * T + j) hidx_le) (qVecGet_nonneg hv_nn j)
  have hblock0 : 1 ≤ M_blk →
      (qVecGet v 0).toField K * nsq (g (x 0)) + (qVecGet v 1).toField K * nsq (g (x 1)) +
      ((qSumList v).toField K - (qVecGet v 0).toField K - (qVecGet v 1).toField K) * gmin ≤ V 0 - V 1 := by
    intro hM1
    apply OrderedField.le_trans _ (hblock_exact 0 (by omega))
    -- Split kSum (T+2) into r=0, r=1, and r≥2:
    have hsplit : ∀ (k : Nat) (hk : 2 ≤ k) (hkd : k ≤ T + 2),
        (qVecGet v 0).toField K * nsq (g (x 0)) + (qVecGet v 1).toField K * nsq (g (x 1)) +
        (kSum.go (T + 2) (fun r => (qVecGet v r.val).toField K) k hkd -
          (qVecGet v 0).toField K - (qVecGet v 1).toField K) * gmin ≤
        kSum.go (T + 2) (fun r => (qVecGet v r.val).toField K * nsq (g (x (0 * T + r.val)))) k hkd := by
      intro k; induction k with
      | zero => intro h; omega
      | succ j ihj =>
        intro hk hjd
        by_cases hj2 : j = 1
        · subst hj2
          simp only [kSum.go, OrderedField.zero_add, Nat.zero_mul, Nat.zero_add]
          have hc : (qVecGet v 0).toField K + (qVecGet v 1).toField K -
              (qVecGet v 0).toField K - (qVecGet v 1).toField K = 0 := by
            simp only [OrderedField.sub_eq_add_neg]
            have c0 : (qVecGet v 0).toField K + -((qVecGet v 0).toField K) = 0 := OrderedField.add_neg_cancel _
            have c1 : (qVecGet v 1).toField K + -((qVecGet v 1).toField K) = 0 := OrderedField.add_neg_cancel _
            have hre : (qVecGet v 0).toField K + (qVecGet v 1).toField K +
                -((qVecGet v 0).toField K) + -((qVecGet v 1).toField K) =
                ((qVecGet v 0).toField K + -((qVecGet v 0).toField K)) +
                ((qVecGet v 1).toField K + -((qVecGet v 1).toField K)) := by ac_rfl
            rw [hre, c0, c1, add_zero]
          rw [hc, zero_mul, add_zero]; exact OrderedField.le_refl _
        · have hge2 : 2 ≤ j := by omega
          have hih := ihj hge2 (Nat.le_of_succ_le hjd)
          simp only [kSum.go]
          have hidx_le : 0 * T + j ≤ M_blk * T + 1 := by
            have h1 : 1 * T ≤ M_blk * T := Nat.mul_le_mul_right T hM1
            rw [Nat.one_mul] at h1
            omega
          have hstep := mul_le_mul_of_nonneg_left (hgmin (0 * T + j) hidx_le) (qVecGet_nonneg hv_nn j)
          rw [OrderedField.mul_comm ((qVecGet v j).toField K) gmin] at hstep
          have hcomb := add_le_add hih hstep
          have hlhs :
              (qVecGet v 0).toField K * nsq (g (x 0)) + (qVecGet v 1).toField K * nsq (g (x 1)) +
              (kSum.go (T + 2) (fun r => (qVecGet v r.val).toField K) j (Nat.le_of_succ_le hjd) +
                (qVecGet v j).toField K - (qVecGet v 0).toField K - (qVecGet v 1).toField K) * gmin =
              ((qVecGet v 0).toField K * nsq (g (x 0)) + (qVecGet v 1).toField K * nsq (g (x 1)) +
              (kSum.go (T + 2) (fun r => (qVecGet v r.val).toField K) j (Nat.le_of_succ_le hjd) -
                (qVecGet v 0).toField K - (qVecGet v 1).toField K) * gmin) +
              gmin * (qVecGet v j).toField K := by
            simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_mul]
            have hm : (qVecGet v j).toField K * gmin = gmin * (qVecGet v j).toField K := OrderedField.mul_comm _ _
            rw [hm]; ac_rfl
          rw [hlhs]; exact hcomb
    have hsp := hsplit (T + 2) (by omega) (Nat.le_refl (T + 2))
    rw [qSumList_toField hv_d, kSum_eq_of_eq hv_len (fun r => (qVecGet v r).toField K)]
    exact hsp
  exact ⟨hT, hv_sum_nn, hc1_val, hV_M, hblock0, hblock_all⟩

/-- **End-to-End Pure-Kernel Periodic Heavy-Ball Steady-State Finite-Horizon Trajectory Theorem (ALL 16/16 Certs)!** -/
theorem periodicHB_steady_trajectory_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q c1 cf : QRat} {alphas betas v P_up lam : List QRat} {pairs : List (Nat × Nat)}
    {rP rS : Nat} {sP sDP sWP sS sDS sWS : Int}
    {MP WP MS WS : List (List Int)} {DP DS : List Int}
    (hasm : periodicHBStepAssemblyOk q alphas betas c1 cf v P_up pairs lam sP MP sS MS = true)
    (hP : matFactorOk 3 rP sP MP sDP DP sWP WP = true)
    (hS : matFactorOk (alphas.length + 3) rS sS MS sDS DS sWS WS = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    (M_blk : Nat)
    (hlb : DescentLBUpTo f g x f_star (M_blk * alphas.length + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M_blk * alphas.length + 1))
    (hhb : ∀ (m : Nat), m < M_blk → ∀ (k : Fin alphas.length),
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val)))
    (hgmin : ∀ k : Nat, k ≤ M_blk * alphas.length + 1 → gmin ≤ nsq (g (x k))) :
    (1 + c1.toField K * ofNat K (M_blk * alphas.length)) * gmin ≤
      twoK K * hbBlockPot alphas.length cf P_up f g x f_star 0 := by
  obtain ⟨hT, _, hc1_val, hV_M, _, hblock_all⟩ :=
    periodicHB_block_core hasm hP hS M_blk hlb hinterp hhb hgmin
  have htele := potential_telescope M_blk hblock_all
  have hcomb := add_le_add hV_M htele
  have hrhs : hbBlockPot alphas.length cf P_up f g x f_star M_blk +
      (hbBlockPot alphas.length cf P_up f g x f_star 0 - hbBlockPot alphas.length cf P_up f g x f_star M_blk) =
      hbBlockPot alphas.length cf P_up f g x f_star 0 := by
    rw [OrderedField.add_comm, sub_add_cancel]
  rw [hrhs] at hcomb
  have hscaled := mul_le_mul_of_nonneg_left hcomb (le_of_lt twoK_pos)
  have hlhs : twoK K * ((1 / twoK K) * gmin + ofNat K M_blk * ((qSumList v).toField K * gmin)) =
      (1 + c1.toField K * ofNat K (M_blk * alphas.length)) * gmin := by
    have hc1T : c1.toField K * ofNat K alphas.length = twoK K * (qSumList v).toField K := by
      rw [hc1_val, div_mul_cancel _ (ofNat_ne_zero hT)]
    rw [OrderedField.left_distrib, ← OrderedField.mul_assoc (twoK K) (1 / twoK K),
        mul_div_cancel 1 (ne_of_gt twoK_pos), OrderedField.one_mul, right_distrib, OrderedField.one_mul, ofNat_mul]
    have hterm : twoK K * (ofNat K M_blk * ((qSumList v).toField K * gmin)) =
        c1.toField K * (ofNat K M_blk * ofNat K alphas.length) * gmin := by
      have ha : twoK K * (ofNat K M_blk * ((qSumList v).toField K * gmin)) =
          (twoK K * (qSumList v).toField K) * ofNat K M_blk * gmin := by ac_rfl
      rw [ha, ← hc1T]; ac_rfl
    rw [hterm]
  rw [hlhs] at hscaled
  exact hscaled

/-- Explicit `finMin` corollary for discrete Periodic Heavy-Ball steady-state trajectories
    with strictly finite-horizon hypotheses on `0..M_blk*T+1`. -/
theorem periodicHB_steady_trajectory_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q c1 cf : QRat} {alphas betas v P_up lam : List QRat} {pairs : List (Nat × Nat)}
    {rP rS : Nat} {sP sDP sWP sS sDS sWS : Int}
    {MP WP MS WS : List (List Int)} {DP DS : List Int}
    (hasm : periodicHBStepAssemblyOk q alphas betas c1 cf v P_up pairs lam sP MP sS MS = true)
    (hP : matFactorOk 3 rP sP MP sDP DP sWP WP = true)
    (hS : matFactorOk (alphas.length + 3) rS sS MS sDS DS sWS WS = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    (M_blk : Nat)
    (hlb : DescentLBUpTo f g x f_star (M_blk * alphas.length + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M_blk * alphas.length + 1))
    (hhb : ∀ (m : Nat), m < M_blk → ∀ (k : Fin alphas.length),
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val))) :
    (1 + c1.toField K * ofNat K (M_blk * alphas.length)) *
        finMin (fun k => nsq (g (x k))) (M_blk * alphas.length + 1) ≤
      twoK K * hbBlockPot alphas.length cf P_up f g x f_star 0 :=
  periodicHB_steady_trajectory_with_lb hasm hP hS M_blk hlb hinterp hhb
    (finMin_le (fun k => nsq (g (x k))) (M_blk * alphas.length + 1))

/-- Helper: lifts `periodicHBInitAssemblyOk` + `S_init_psd` to the direct initialization inequality
    `Φ_0 ≤ (f(x_0) - f_star) + c_g0 * ‖g(x_0)‖² + c_g1 * ‖g(x_1)‖²` + zero-weight-slack + exact `c0_lb`! -/
private theorem periodicHB_init_core {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb : QRat} {v P_up : List QRat}
    {rI : Nat} {sI sDI sWI : Int} {MI WI : List (List Int)} {DI : List Int}
    (hinit : periodicHBInitAssemblyOk q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb v P_up sI MI = true)
    (hI : matFactorOk 2 rI sI MI sDI DI sWI WI = true)
    (hcf1 : QRat.ble cf QRat.one = true)
    {T : Nat} {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    (hx1 : x 1 = x 0 - InnerSpace.smul (alpha0.toField K) (g (x 0)))
    (hQ01 : SmoothHypoconvexInterp (q.toField K) f g (x 0) (x 1)) :
    (0 ≤ (qVecGet v 0).toField K - c_g0.toField K) ∧
    (0 ≤ (qVecGet v 1).toField K - c_g1.toField K) ∧
    (c0_lb.toField K = -c1.toField K - twoK K * (c_g0.toField K + c_g1.toField K) + 1) ∧
    hbBlockPot T cf P_up f g x f_star 0 ≤
      (f (x 0) - f_star) + c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1)) := by
  unfold periodicHBInitAssemblyOk at hinit
  simp only [Bool.and_eq_true] at hinit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsI, hqd⟩, hq1⟩, ha0d⟩, hc1d⟩, hcfd⟩, hcg0d⟩, hcg1d⟩, hc0nd⟩, hc0ld⟩,
    hv_len⟩, hv_d⟩, hP_len⟩, hP_d⟩, hw0⟩, hw1⟩, hc0n_eq⟩, hc0l_eq⟩, hI_eq⟩ := hinit
  replace hsI : sI > 0 := decide_eq_true_eq.mp hsI
  replace hqd : q.den > 0 := decide_eq_true_eq.mp hqd
  replace ha0d : alpha0.den > 0 := decide_eq_true_eq.mp ha0d
  replace hc1d : c1.den > 0 := decide_eq_true_eq.mp hc1d
  replace hcfd : cf.den > 0 := decide_eq_true_eq.mp hcfd
  replace hcg0d : c_g0.den > 0 := decide_eq_true_eq.mp hcg0d
  replace hcg1d : c_g1.den > 0 := decide_eq_true_eq.mp hcg1d
  have h1K : QRat.one.toField K = 1 := by
    rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
  have hw0K : 0 ≤ (qVecGet v 0).toField K - c_g0.toField K := by
    have h := QRat.toField_le_of_ble (K := K) hw0
    rw [qrat_zero_toField, qRawSub_toField (qVecGet_den_pos hv_d 0) hcg0d] at h; exact h
  have hw1K : 0 ≤ (qVecGet v 1).toField K - c_g1.toField K := by
    have h := QRat.toField_le_of_ble (K := K) hw1
    rw [qrat_zero_toField, qRawSub_toField (qVecGet_den_pos hv_d 1) hcg1d] at h; exact h
  have hc0lK : c0_lb.toField K = -c1.toField K - twoK K * (c_g0.toField K + c_g1.toField K) + 1 := by
    have h1 := QRat.toField_eq_of_beq (K := K) hc0l_eq
    have h2 := QRat.toField_eq_of_beq (K := K) hc0n_eq
    have h2d : 0 < (QRat.ofInt 2).den := by decide
    have h1d : 0 < QRat.one.den := by decide
    rw [qRawAdd_toField (decide_eq_true_eq.mp hc0nd) h1d, h1K, h2,
        qRawSub_toField (a := QRat.neg c1) hc1d (qRawMul_den_pos h2d (qRawAdd_den_pos hcg0d hcg1d)),
        QRat.toField_neg hc1d, qRawMul_toField h2d (qRawAdd_den_pos hcg0d hcg1d),
        qRawAdd_toField hcg0d hcg1d, QRat.toField_ofInt,
        show ofInt K (2 : Int) = twoK K from ofNat_two_eq_twoK] at h1
    exact h1
  -- Quadratic form from S_init PSD:
  let z : Fin 2 → E := fun i => if i.val = 0 then g (x 0) else g (x 1)
  have hS_nn := matFactor_sound (K := K) hI z
  let U1 := [[QRat.neg alpha0, QRat.zero], [QRat.one, QRat.zero], [QRat.zero, QRat.one]]
  let x0c := [QRat.zero, QRat.zero]
  let x1c := [QRat.neg alpha0, QRat.zero]
  let g0c := [QRat.one, QRat.zero]
  let g1c := [QRat.zero, QRat.one]
  have hU1_den : U1.all (fun row => row.all (fun c => c.den > 0)) = true := by
    simp only [U1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨ha0d, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hx0_d : x0c.all (fun c => c.den > 0) = true := by decide
  have hx1_d : x1c.all (fun c => c.den > 0) = true := by
    simp only [x1c, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha0d, by decide⟩
  have hg0_d : g0c.all (fun c => c.den > 0) = true := by decide
  have hg1_d : g1c.all (fun c => c.den > 0) = true := by decide
  have hx0_lc : IsLinComb 2 z x0c (x 0 - x 0) := by
    intro w; rw [ip_sub_left, sub_self, ← InnerSpace.ip_zero_left (K := K) w]
    exact isLinComb_zero 2 z w
  have hx1_lc : IsLinComb 2 z x1c (x 1 - x 0) := by
    intro w
    have hexp : kSum 2 (fun i => (qVecGet x1c i.val).toField K * InnerSpace.ip (z i) w) =
        -(alpha0.toField K) * InnerSpace.ip (g (x 0)) w := by
      unfold kSum; simp only [kSum.go, OrderedField.zero_add, x1c, qVecGet, List.getD_cons_zero, List.getD_cons_succ, z, ↓reduceIte]
      rw [QRat.toField_neg ha0d, qrat_zero_toField, zero_mul, add_zero]
    rw [hexp, hx1, ip_sub_left, ip_sub_left, InnerSpace.ip_smul_left]
    simp only [OrderedField.sub_eq_add_neg, neg_mul]
    have hc : InnerSpace.ip (x 0) w + -(InnerSpace.ip (x 0) w) = 0 := OrderedField.add_neg_cancel _
    have hre : InnerSpace.ip (x 0) w + -(alpha0.toField K * InnerSpace.ip (g (x 0)) w) + -(InnerSpace.ip (x 0) w) =
        -(alpha0.toField K * InnerSpace.ip (g (x 0)) w) + (InnerSpace.ip (x 0) w + -(InnerSpace.ip (x 0) w)) := by ac_rfl
    rw [hre, hc, add_zero]
  have hg0_lc : IsLinComb 2 z g0c (g (x 0)) := by
    have hz0 : z ⟨0, by omega⟩ = g (x 0) := by simp [z]
    rw [← hz0]; exact isLinComb_basis 2 z ⟨0, by omega⟩
  have hg1_lc : IsLinComb 2 z g1c (g (x 1)) := by
    have hz1 : z ⟨1, by omega⟩ = g (x 1) := by simp [z]
    rw [← hz1]; exact isLinComb_basis 2 z ⟨1, by omega⟩
  let u1 : Fin 3 → E := fun i => match i.val with
    | 0 => x 1 - x 0
    | 1 => g (x 0)
    | _ => g (x 1)
  have hu1_lc : ∀ i : Fin 3, IsLinComb 2 z (U1.getD i.val []) (u1 i) := by
    intro i; rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => exact hx1_lc
    | 1 => exact hg0_lc
    | 2 => exact hg1_lc
    | n + 3 => omega
  have hS_match : quadMat 2 (fun i j => ofInt K (intMatGet MI i.val j.val) / ofInt K sI) z =
      c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1)) -
      (1 - cf.toField K) * interpQuad (q.toField K) (x 0) (x 1) (g (x 0)) (g (x 1)) -
      quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1 := by
    have hent : ∀ a b : Fin 2,
        ofInt K (intMatGet MI a.val b.val) / ofInt K sI =
        (if a.val == 0 && b.val == 0 then c_g0.toField K else 0) +
        (if a.val == 1 && b.val == 1 then c_g1.toField K else 0) -
        (1 - cf.toField K) * (qInterpEntry q x0c x1c g0c g1c a.val b.val).toField K -
        (qPullback3Entry U1 P_up a.val b.val).toField K := by
      intro a b
      have hab := list_range_all_iff.mp (list_range_all_iff.mp hI_eq a) b
      have heq := (QRat.toField_eq_of_beq (K := K) hab).symm
      have hsI_cast : ofNat K sI.natAbs = ofInt K sI := by
        cases hs : sI with
        | ofNat k => rfl
        | negSucc _ => rw [hs] at hsI; exact absurd hsI (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero _)))
      have hsI_eq : (QRat.mk (intMatGet MI a.val b.val) sI.natAbs).toField K =
          ofInt K (intMatGet MI a.val b.val) / ofInt K sI := by unfold QRat.toField; rw [hsI_cast]
      rw [hsI_eq] at heq; simp only [← Bool.and_eq_true] at heq; rw [heq]
      have hd_diag : 0 < (if a.val == 0 && b.val == 0 then c_g0 else if a.val == 1 && b.val == 1 then c_g1 else QRat.zero).den := by
        split; exact hcg0d; split; exact hcg1d; decide
      have h1d : 0 < QRat.one.den := by decide
      have hd_tA := qRawMul_den_pos (qRawSub_den_pos h1d hcfd)
        (qInterpEntry_den_pos hqd hq1 hx0_d hx1_d hg0_d hg1_d a.val b.val)
      have hd_tP := qPullback3Entry_den_pos hU1_den hP_d a.val b.val
      rw [qRawSub_toField (qRawSub_den_pos hd_diag hd_tA) hd_tP,
          qRawSub_toField hd_diag hd_tA,
          qRawMul_toField (qRawSub_den_pos h1d hcfd)
            (qInterpEntry_den_pos hqd hq1 hx0_d hx1_d hg0_d hg1_d a.val b.val),
          qRawSub_toField h1d hcfd, h1K]
      have hdiag_val : (if a.val == 0 && b.val == 0 then c_g0 else if a.val == 1 && b.val == 1 then c_g1 else QRat.zero).toField K =
          (if a.val == 0 && b.val == 0 then c_g0.toField K else 0) +
          (if a.val == 1 && b.val == 1 then c_g1.toField K else 0) := by
        by_cases h00 : a.val == 0 && b.val == 0
        · have ha0 : a.val = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h00).1
          have h11 : (a.val == 1 && b.val == 1) = false := by simp [ha0]
          simp [h00, h11, add_zero]
        · by_cases h11 : a.val == 1 && b.val == 1
          · simp [h00, h11, OrderedField.zero_add]
          · simp [h00, h11, qrat_zero_toField, add_zero]
      rw [hdiag_val]
    rw [quadMat_congr hent, quadMat_sub, quadMat_sub, quadMat_add,
        quadMat_single ⟨0, by omega⟩ (c_g0.toField K) z,
        quadMat_single ⟨1, by omega⟩ (c_g1.toField K) z,
        quadMat_scale,
        ← interpQuad_isLinComb hqd hq1 hx0_d hx1_d hg0_d hg1_d hx0_lc hx1_lc hg0_lc hg1_lc,
        interpQuad_shift,
        ← quadMat3_pullback_isLinComb hU1_den hP_d hu1_lc]
    simp [z]
  rw [hS_match] at hS_nn
  have h1mcf_nn : (0 : K) ≤ 1 - cf.toField K := by
    have h := QRat.toField_le_of_ble (K := K) hcf1; rw [h1K] at h; exact sub_nonneg.mpr h
  have hq_nn := OrderedField.mul_nonneg h1mcf_nn hQ01
  rw [OrderedField.left_distrib] at hq_nn
  have hcomb := add_nonneg hq_nn hS_nn
  -- Rearrange to hbBlockPot 0 ≤ (f(x 0) - f_star) + c_g0 * ‖g 0‖² + c_g1 * ‖g 1‖²:
  have hpot_eq : hbBlockPot T cf P_up f g x f_star 0 =
      (f (x 0) - f_star) - (1 - cf.toField K) * (f (x 0) - f (x 1)) +
      quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1 := by
    unfold hbBlockPot; simp only [Nat.zero_mul, Nat.zero_add, u1]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]
    have c1 : f (x 0) + -(f (x 0)) = 0 := OrderedField.add_neg_cancel _
    have c2 : cf.toField K * f_star + -(cf.toField K * f_star) = 0 := OrderedField.add_neg_cancel _
    have hL :
        cf.toField K * f (x 0) + -(cf.toField K * f_star) +
          (f (x 1) + -(cf.toField K * f (x 1)) + (-f_star + cf.toField K * f_star)) =
        (cf.toField K * f (x 0) + f (x 1) + -f_star + -(cf.toField K * f (x 1))) +
          (cf.toField K * f_star + -(cf.toField K * f_star)) := by ac_rfl
    have hR :
        f (x 0) + -f_star + (-(f (x 0)) + cf.toField K * f (x 0) + (f (x 1) + -(cf.toField K * f (x 1)))) =
        (cf.toField K * f (x 0) + f (x 1) + -f_star + -(cf.toField K * f (x 1))) +
          (f (x 0) + -(f (x 0))) := by ac_rfl
    rw [hL, hR, c1, c2, add_zero]
  have hfin : 0 ≤ ((f (x 0) - f_star) + c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1))) -
      hbBlockPot T cf P_up f g x f_star 0 := by
    rw [hpot_eq]
    have heq :
        (1 - cf.toField K) * (f (x 0) - f (x 1)) +
          (1 - cf.toField K) * interpQuad (q.toField K) (x 0) (x 1) (g (x 0)) (g (x 1)) +
        (c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1)) -
          (1 - cf.toField K) * interpQuad (q.toField K) (x 0) (x 1) (g (x 0)) (g (x 1)) -
          quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1) =
        ((f (x 0) - f_star) + c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1))) -
        ((f (x 0) - f_star) - (1 - cf.toField K) * (f (x 0) - f (x 1)) +
          quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
      let A := (1 + -cf.toField K) * interpQuad (q.toField K) (x 0) (x 1) (g (x 0)) (g (x 1))
      let F := f (x 0) + -f_star
      have cA : A + -A = 0 := OrderedField.add_neg_cancel A
      have cF : F + -F = 0 := OrderedField.add_neg_cancel F
      have h1 :
          (1 + -cf.toField K) * (f (x 0) + -f (x 1)) + A +
            (c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1)) + -A +
              -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1)) =
          ((1 + -cf.toField K) * (f (x 0) + -f (x 1)) + c_g0.toField K * nsq (g (x 0)) +
            c_g1.toField K * nsq (g (x 1)) +
            -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1)) + (A + -A) := by ac_rfl
      have h2 :
          F + c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1)) +
            (-F + (1 + -cf.toField K) * (f (x 0) + -f (x 1)) +
              -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1)) =
          ((1 + -cf.toField K) * (f (x 0) + -f (x 1)) + c_g0.toField K * nsq (g (x 0)) +
            c_g1.toField K * nsq (g (x 1)) +
            -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1)) + (F + -F) := by ac_rfl
      change (1 + -cf.toField K) * (f (x 0) + -f (x 1)) + A +
            (c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1)) + -A +
              -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1)) =
          F + c_g0.toField K * nsq (g (x 0)) + c_g1.toField K * nsq (g (x 1)) +
            (-(f (x 0)) + f_star + (1 + -cf.toField K) * (f (x 0) + -f (x 1)) +
              -(quadMat 3 (fun i j => (qMat3Entry P_up i.val j.val).toField K) u1))
      have hnegF : -(f (x 0)) + f_star = -F := by simp only [F, neg_add, neg_neg]
      rw [hnegF, h1, h2, cA, cF, add_zero]
    rw [← heq]; exact hcomb
  exact ⟨hw0K, hw1K, hc0lK, sub_nonneg.mp hfin⟩

/-- **End-to-End Pure-Kernel Periodic Heavy-Ball Direct-Init Finite-Horizon Trajectory Theorem (`Aligned N = M*T + 1`)!** -/
theorem periodicHB_direct_aligned_trajectory {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb : QRat} {alphas betas v P_up lam : List QRat}
    {pairs : List (Nat × Nat)} {rP rS rI : Nat}
    {sP sDP sWP sS sDS sWS sI sDI sWI : Int}
    {MP WP MS WS MI WI : List (List Int)} {DP DS DI : List Int}
    (hasm : periodicHBStepAssemblyOk q alphas betas c1 cf v P_up pairs lam sP MP sS MS = true)
    (hP : matFactorOk 3 rP sP MP sDP DP sWP WP = true)
    (hS : matFactorOk (alphas.length + 3) rS sS MS sDS DS sWS WS = true)
    (hinit : periodicHBInitAssemblyOk q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb v P_up sI MI = true)
    (hI : matFactorOk 2 rI sI MI sDI DI sWI WI = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    {M : Nat} (hM : 1 ≤ M)
    (hlb : DescentLBUpTo f g x f_star (M * alphas.length + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M * alphas.length + 1))
    (hx1 : x 1 = x 0 - InnerSpace.smul (alpha0.toField K) (g (x 0)))
    (hhb : ∀ (m : Nat), m < M → ∀ (k : Fin alphas.length),
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val)))
    (hgmin : ∀ k : Nat, k ≤ M * alphas.length + 1 → gmin ≤ nsq (g (x k))) :
    (c0_lb.toField K + c1.toField K * ofNat K (M * alphas.length + 1)) * gmin ≤
      twoK K * (f (x 0) - f_star) := by
  have hcf1 : QRat.ble cf QRat.one = true := by
    unfold periodicHBStepAssemblyOk at hasm
    simp only [Bool.and_eq_true] at hasm
    exact hasm.1.1.1.1.1.1.2
  obtain ⟨hT, _, hc1_val, hV_M, hblock0, hblock_all⟩ :=
    periodicHB_block_core hasm hP hS M hlb hinterp hhb hgmin
  obtain ⟨hw0, hw1, hc0lK, hV0_ub⟩ :=
    periodicHB_init_core (T := alphas.length) hinit hI hcf1 hx1 (hinterp 0 1 (by omega) (by omega))
  have hsum_id : (qVecGet v 0).toField K + (qVecGet v 1).toField K +
      ((qSumList v).toField K - (qVecGet v 0).toField K - (qVecGet v 1).toField K) =
      (qSumList v).toField K := by
    simp only [OrderedField.sub_eq_add_neg]
    have c0 : (qVecGet v 0).toField K + -((qVecGet v 0).toField K) = 0 := OrderedField.add_neg_cancel _
    have c1' : (qVecGet v 1).toField K + -((qVecGet v 1).toField K) = 0 := OrderedField.add_neg_cancel _
    have hre : (qVecGet v 0).toField K + (qVecGet v 1).toField K +
        ((qSumList v).toField K + -((qVecGet v 0).toField K) + -((qVecGet v 1).toField K)) =
        (qSumList v).toField K + (((qVecGet v 0).toField K + -((qVecGet v 0).toField K)) +
          ((qVecGet v 1).toField K + -((qVecGet v 1).toField K))) := by ac_rfl
    rw [hre, c0, c1', add_zero, add_zero]
  have hres := periodic_hb_direct_with_lb hT hM hV_M hV0_ub (hblock0 hM)
    (fun m _ hmM => by rw [hsum_id]; exact hblock_all m hmM) hw0 hw1
    (hgmin 0 (by omega)) (hgmin 1 (by omega))
  dsimp only at hres
  rw [hsum_id, ← hc1_val, ← hc0lK] at hres
  exact hres

/-- Explicit `finMin` corollary for Direct-Init Periodic Heavy-Ball (`Aligned N = M*T + 1`)
    with strictly finite-horizon hypotheses on `0..M*T+1`. -/
theorem periodicHB_direct_aligned_trajectory_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb : QRat} {alphas betas v P_up lam : List QRat}
    {pairs : List (Nat × Nat)} {rP rS rI : Nat}
    {sP sDP sWP sS sDS sWS sI sDI sWI : Int}
    {MP WP MS WS MI WI : List (List Int)} {DP DS DI : List Int}
    (hasm : periodicHBStepAssemblyOk q alphas betas c1 cf v P_up pairs lam sP MP sS MS = true)
    (hP : matFactorOk 3 rP sP MP sDP DP sWP WP = true)
    (hS : matFactorOk (alphas.length + 3) rS sS MS sDS DS sWS WS = true)
    (hinit : periodicHBInitAssemblyOk q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb v P_up sI MI = true)
    (hI : matFactorOk 2 rI sI MI sDI DI sWI WI = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    {M : Nat} (hM : 1 ≤ M)
    (hlb : DescentLBUpTo f g x f_star (M * alphas.length + 1))
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M * alphas.length + 1))
    (hx1 : x 1 = x 0 - InnerSpace.smul (alpha0.toField K) (g (x 0)))
    (hhb : ∀ (m : Nat), m < M → ∀ (k : Fin alphas.length),
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val))) :
    (c0_lb.toField K + c1.toField K * ofNat K (M * alphas.length + 1)) *
        finMin (fun k => nsq (g (x k))) (M * alphas.length + 1) ≤
      twoK K * (f (x 0) - f_star) :=
  periodicHB_direct_aligned_trajectory hasm hP hS hinit hI hM hlb hinterp hx1 hhb
    (finMin_le (fun k => nsq (g (x k))) (M * alphas.length + 1))

/-- **End-to-End Pure-Kernel Periodic Heavy-Ball Direct-Init Finite-Horizon Trajectory Theorem (`ALL-INTEGER ∀ N ≥ T + 1`)!** -/
theorem periodicHB_direct_all_N_trajectory {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb : QRat} {alphas betas v P_up lam : List QRat}
    {pairs : List (Nat × Nat)} {rP rS rI : Nat}
    {sP sDP sWP sS sDS sWS sI sDI sWI : Int}
    {MP WP MS WS MI WI : List (List Int)} {DP DS DI : List Int}
    (hasm : periodicHBStepAssemblyOk q alphas betas c1 cf v P_up pairs lam sP MP sS MS = true)
    (hP : matFactorOk 3 rP sP MP sDP DP sWP WP = true)
    (hS : matFactorOk (alphas.length + 3) rS sS MS sDS DS sWS WS = true)
    (hinit : periodicHBInitAssemblyOk q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb v P_up sI MI = true)
    (hI : matFactorOk 2 rI sI MI sDI DI sWI WI = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star gmin : K}
    {N : Nat} (hN : alphas.length + 1 ≤ N)
    (hlb : DescentLBUpTo f g x f_star N)
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x N)
    (hx1 : x 1 = x 0 - InnerSpace.smul (alpha0.toField K) (g (x 0)))
    (hhb : ∀ (m : Nat) (k : Fin alphas.length), m * alphas.length + k.val + 2 ≤ N →
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val)))
    (hgmin : ∀ k : Nat, k ≤ N → gmin ≤ nsq (g (x k)))
    (hgmin_nn : 0 ≤ gmin) :
    ((c0_lb.toField K - ofNat K (alphas.length - 1) * c1.toField K) + c1.toField K * ofNat K N) * gmin ≤
      twoK K * (f (x 0) - f_star) := by
  have hcf1 : QRat.ble cf QRat.one = true := by
    unfold periodicHBStepAssemblyOk at hasm
    simp only [Bool.and_eq_true] at hasm
    exact hasm.1.1.1.1.1.1.2
  have hT_pos : 0 < alphas.length := by
    unfold periodicHBStepAssemblyOk at hasm
    simp only [Bool.and_eq_true] at hasm
    exact decide_eq_true_eq.mp hasm.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  let M_blk := (N - 1) / alphas.length
  have hM1 : 1 ≤ M_blk := Nat.div_pos (by omega : alphas.length ≤ N - 1) hT_pos
  have hMT_le : M_blk * alphas.length + 1 ≤ N := by
    have hdiv := Nat.div_add_mod (N - 1) alphas.length
    rw [Nat.mul_comm] at hdiv
    change (N - 1) / alphas.length * alphas.length + 1 ≤ N
    omega
  have hgmin_M : ∀ k : Nat, k ≤ M_blk * alphas.length + 1 → gmin ≤ nsq (g (x k)) :=
    fun k hk => hgmin k (Nat.le_trans hk hMT_le)
  have hlb_M : DescentLBUpTo f g x f_star (M_blk * alphas.length + 1) :=
    descentLBUpTo_mono hMT_le hlb
  have hinterp_M : SmoothHypoconvexInterpUpTo (q.toField K) f g x (M_blk * alphas.length + 1) :=
    smoothHypoconvexInterpUpTo_mono hMT_le hinterp
  have hhb_M : ∀ (m : Nat), m < M_blk → ∀ (k : Fin alphas.length),
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val)) := by
    intro m hm k
    have hm1 : (m + 1) * alphas.length ≤ M_blk * alphas.length :=
      Nat.mul_le_mul_right alphas.length (Nat.succ_le_of_lt hm)
    rw [Nat.add_mul, Nat.one_mul] at hm1
    have hlt := k.isLt
    exact hhb m k (by omega)
  obtain ⟨hT, hv_sum_nn, hc1_val, hV_M, hblock0, hblock_all⟩ :=
    periodicHB_block_core hasm hP hS M_blk hlb_M hinterp_M hhb_M hgmin_M
  obtain ⟨hw0, hw1, hc0lK, hV0_ub⟩ :=
    periodicHB_init_core (T := alphas.length) hinit hI hcf1 hx1 (hinterp 0 1 (by omega) (by omega))
  have hsum_id : (qVecGet v 0).toField K + (qVecGet v 1).toField K +
      ((qSumList v).toField K - (qVecGet v 0).toField K - (qVecGet v 1).toField K) =
      (qSumList v).toField K := by
    simp only [OrderedField.sub_eq_add_neg]
    have c0 : (qVecGet v 0).toField K + -((qVecGet v 0).toField K) = 0 := OrderedField.add_neg_cancel _
    have c1' : (qVecGet v 1).toField K + -((qVecGet v 1).toField K) = 0 := OrderedField.add_neg_cancel _
    have hre : (qVecGet v 0).toField K + (qVecGet v 1).toField K +
        ((qSumList v).toField K + -((qVecGet v 0).toField K) + -((qVecGet v 1).toField K)) =
        (qSumList v).toField K + (((qVecGet v 0).toField K + -((qVecGet v 0).toField K)) +
          ((qVecGet v 1).toField K + -((qVecGet v 1).toField K))) := by ac_rfl
    rw [hre, c0, c1', add_zero, add_zero]
  have hres := periodic_hb_direct_all_N_with_lb hT hN hV_M hV0_ub (hblock0 hM1)
    (fun m _ hmM => by rw [hsum_id]; exact hblock_all m hmM) hw0 hw1
    (hgmin 0 (by omega)) (hgmin 1 (by omega))
    (by rw [hsum_id]; exact hv_sum_nn) hgmin_nn
  dsimp only at hres
  rw [hsum_id, ← hc1_val, ← hc0lK] at hres
  exact hres

/-- Explicit `finMin` corollary for Direct-Init Periodic Heavy-Ball (`ALL-INTEGER ∀ N ≥ T + 1`,
    strictly finite-horizon hypotheses on `0..N`, automatically discharging `0 ≤ finMin` via `nsq_nonneg`). -/
theorem periodicHB_direct_all_N_trajectory_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb : QRat} {alphas betas v P_up lam : List QRat}
    {pairs : List (Nat × Nat)} {rP rS rI : Nat}
    {sP sDP sWP sS sDS sWS sI sDI sWI : Int}
    {MP WP MS WS MI WI : List (List Int)} {DP DS DI : List Int}
    (hasm : periodicHBStepAssemblyOk q alphas betas c1 cf v P_up pairs lam sP MP sS MS = true)
    (hP : matFactorOk 3 rP sP MP sDP DP sWP WP = true)
    (hS : matFactorOk (alphas.length + 3) rS sS MS sDS DS sWS WS = true)
    (hinit : periodicHBInitAssemblyOk q alpha0 c1 cf c_g0 c_g1 c0_no c0_lb v P_up sI MI = true)
    (hI : matFactorOk 2 rI sI MI sDI DI sWI WI = true)
    {f : E → K} {g : E → E} {x : Nat → E} {f_star : K}
    {N : Nat} (hN : alphas.length + 1 ≤ N)
    (hlb : DescentLBUpTo f g x f_star N)
    (hinterp : SmoothHypoconvexInterpUpTo (q.toField K) f g x N)
    (hx1 : x 1 = x 0 - InnerSpace.smul (alpha0.toField K) (g (x 0)))
    (hhb : ∀ (m : Nat) (k : Fin alphas.length), m * alphas.length + k.val + 2 ≤ N →
      x (m * alphas.length + k.val + 2) - x (m * alphas.length + k.val + 1) =
        InnerSpace.smul (-(QRat.toField K (qVecGet alphas k.val))) (g (x (m * alphas.length + k.val + 1))) +
        InnerSpace.smul (QRat.toField K (qVecGet betas k.val))
          (x (m * alphas.length + k.val + 1) - x (m * alphas.length + k.val))) :
    ((c0_lb.toField K - ofNat K (alphas.length - 1) * c1.toField K) + c1.toField K * ofNat K N) *
        finMin (fun k => nsq (g (x k))) N ≤
      twoK K * (f (x 0) - f_star) :=
  periodicHB_direct_all_N_trajectory hasm hP hS hinit hI hN hlb hinterp hx1 hhb
    (finMin_le (fun k => nsq (g (x k))) N)
    (finMin_nonneg (fun k _ => nsq_nonneg (g (x k))))

end TrajectorySoundness

end NonconvexCyclicPEP
