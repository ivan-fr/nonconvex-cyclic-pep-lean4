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

end NonconvexCyclicPEP
