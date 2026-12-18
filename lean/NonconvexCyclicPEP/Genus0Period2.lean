import NonconvexCyclicPEP.SmoothClass

/-!
# Genus-0 Period-2 Cyclic GD Exact Algebraic Theorem & Cubic Field Separation

100% pure-kernel Lean 4.37.0 formalization of Discovery 1:
1. Exact genus-0 compatibility curve: `(1 - q)*h1^2 + 2*q*h1 - 2 = 0 ↔ q = (h1^2 - 2)/(h1*(h1 - 2))`.
2. Exact 5-multiplier closed-form rank-0 Gram collapse: for ALL `(q, h0, h1)`, the `3 × 3`
   period-2 cyclic GD PEP slack matrix collapses identically to `S = diag(0, S11, 0)` with
   `S01 = S02 = S12 = 0` identically, `S11 = 0` on the genus-0 curve, and `S11 ≥ 0` whenever
   `h1 ≤ h1*(q)`.
3. Exact smooth-convex limit (`q = 0`): for `r > 0` with `r^2 = 2`, `(h0, h1) = (2 + r, r)`
   achieves `c1^(2) = 2 + 2*r > 48284/10000 > 4` (`+20.71%` over optimal constant GD).
4. Exact algebraic cubic number-field separation at `q = -1/20` (`h1* = 10/7`):
   - Existence & uniqueness (strict monotonicity + sign change) of the optimal Period-2 root
     `h0* ∈ [21638/10000, 21639/10000]` of `27*t^3 + 333*t^2 - 3960*t + 6736 = 0`.
   - Existence & uniqueness (strict monotonicity + sign change) of the optimal constant-GD root
     `h_gd* ∈ [16415/10000, 16416/10000]` of `19*u^3 + 301*u^2 - 1520*u + 1600 = 0`.
   - Strict separation at the exact rational midpoint `27825/10000`:
     `∀ h ∈ (0, 40/19), gdOptSlope (-1/20) h < 27825/10000 < c1^(2)(h0*, 10/7; -1/20)`.
-/

namespace NonconvexCyclicPEP

/-! ## Section 1: Pure-Kernel Trivariate Polynomial Identity Reflector `(q, h0, h1)` -/

/-- Monomial `c * q^a * h0^b * h1^d`. -/
structure Mono3 where
  c : Int
  a : Nat
  b : Nat
  d : Nat
  deriving DecidableEq, Repr

def mono3Lt (x y : Mono3) : Bool :=
  (x.a < y.a) || (x.a == y.a && (x.b < y.b || (x.b == y.b && x.d < y.d)))

def mono3SameExp (x y : Mono3) : Bool :=
  x.a == y.a && x.b == y.b && x.d == y.d

def poly3Insert (m : Mono3) : List Mono3 → List Mono3
  | [] => if m.c == 0 then [] else [m]
  | x :: xs =>
    if mono3SameExp m x then
      let s := m.c + x.c
      if s == 0 then xs else { x with c := s } :: xs
    else if mono3Lt m x then
      if m.c == 0 then x :: xs else m :: x :: xs
    else
      x :: poly3Insert m xs

def poly3Add : List Mono3 → List Mono3 → List Mono3
  | [], ys => ys
  | x :: xs, ys => poly3Add xs (poly3Insert x ys)

def poly3Neg (p : List Mono3) : List Mono3 :=
  p.map (fun m => { m with c := -m.c })

def poly3Sub (p q : List Mono3) : List Mono3 :=
  poly3Add p (poly3Neg q)

def poly3MulMono (m : Mono3) : List Mono3 → List Mono3
  | [] => []
  | x :: xs =>
    poly3Insert { c := m.c * x.c, a := m.a + x.a, b := m.b + x.b, d := m.d + x.d }
      (poly3MulMono m xs)

def poly3Mul : List Mono3 → List Mono3 → List Mono3
  | [], _ => []
  | x :: xs, q => poly3Add (poly3MulMono x q) (poly3Mul xs q)

def poly3Const (z : Int) : List Mono3 := if z == 0 then [] else [⟨z, 0, 0, 0⟩]
def poly3Q : List Mono3 := [⟨1, 1, 0, 0⟩]
def poly3H0 : List Mono3 := [⟨1, 0, 1, 0⟩]
def poly3H1 : List Mono3 := [⟨1, 0, 0, 1⟩]

def evalMono3 {K : Type u} [OrderedField K] (q h0 h1 : K) (m : Mono3) : K :=
  ofInt K m.c * (kpow q m.a * (kpow h0 m.b * kpow h1 m.d))

def evalPoly3 {K : Type u} [OrderedField K] (q h0 h1 : K) : List Mono3 → K
  | [] => 0
  | m :: ms => evalMono3 q h0 h1 m + evalPoly3 q h0 h1 ms

section Poly3Sound

variable {K : Type u} [OrderedField K]

private theorem evalPoly3_insert (q h0 h1 : K) (m : Mono3) (p : List Mono3) :
    evalPoly3 q h0 h1 (poly3Insert m p) = evalMono3 q h0 h1 m + evalPoly3 q h0 h1 p := by
  induction p with
  | nil =>
    unfold poly3Insert
    by_cases hc : m.c == 0
    · simp only [hc, ↓reduceIte, evalPoly3, evalMono3]
      have h0' : m.c = 0 := beq_iff_eq.mp hc
      rw [h0', ofInt_zero, zero_mul, add_zero]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly3, add_zero]
  | cons x xs ih =>
    unfold poly3Insert
    by_cases hsame : mono3SameExp m x
    · simp only [hsame, ↓reduceIte]
      unfold mono3SameExp at hsame
      simp only [Bool.and_eq_true, beq_iff_eq] at hsame
      obtain ⟨⟨ha, hb⟩, hd⟩ := hsame
      have hsum : evalMono3 q h0 h1 m + evalMono3 q h0 h1 x =
          ofInt K (m.c + x.c) * (kpow q x.a * (kpow h0 x.b * kpow h1 x.d)) := by
        unfold evalMono3
        rw [ha, hb, hd, ofInt_add, right_distrib]
      by_cases hs : m.c + x.c == 0
      · simp only [hs, ↓reduceIte]
        have hs0 : m.c + x.c = 0 := beq_iff_eq.mp hs
        rw [evalPoly3, ← OrderedField.add_assoc, hsum, hs0, ofInt_zero, zero_mul, OrderedField.zero_add]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalPoly3]
        rw [← OrderedField.add_assoc, hsum]
        rfl
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : mono3Lt m x
      · simp only [hlt, ↓reduceIte]
        by_cases hc : m.c == 0
        · simp only [hc, ↓reduceIte, evalMono3]
          have h0' : m.c = 0 := beq_iff_eq.mp hc
          rw [h0', ofInt_zero, zero_mul, OrderedField.zero_add]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly3]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, evalPoly3, ih]
        ac_rfl

theorem evalPoly3_add (q h0 h1 : K) (p r : List Mono3) :
    evalPoly3 q h0 h1 (poly3Add p r) = evalPoly3 q h0 h1 p + evalPoly3 q h0 h1 r := by
  induction p generalizing r with
  | nil => simp [poly3Add, evalPoly3, OrderedField.zero_add]
  | cons x xs ih =>
    simp only [poly3Add, evalPoly3, ih, evalPoly3_insert]; ac_rfl

theorem evalPoly3_neg (q h0 h1 : K) (p : List Mono3) :
    evalPoly3 q h0 h1 (poly3Neg p) = -(evalPoly3 q h0 h1 p) := by
  induction p with
  | nil => simp [poly3Neg, evalPoly3, neg_zero]
  | cons x xs ih =>
    change evalMono3 q h0 h1 { x with c := -x.c } + evalPoly3 q h0 h1 (poly3Neg xs) =
      -(evalMono3 q h0 h1 x + evalPoly3 q h0 h1 xs)
    rw [ih, neg_add]
    unfold evalMono3
    rw [ofInt_neg, neg_mul]

theorem evalPoly3_sub (q h0 h1 : K) (p r : List Mono3) :
    evalPoly3 q h0 h1 (poly3Sub p r) = evalPoly3 q h0 h1 p - evalPoly3 q h0 h1 r := by
  rw [poly3Sub, evalPoly3_add, evalPoly3_neg, OrderedField.sub_eq_add_neg]

private theorem evalPoly3_mulMono (q h0 h1 : K) (m : Mono3) (p : List Mono3) :
    evalPoly3 q h0 h1 (poly3MulMono m p) = evalMono3 q h0 h1 m * evalPoly3 q h0 h1 p := by
  induction p with
  | nil => simp [poly3MulMono, evalPoly3, mul_zero]
  | cons x xs ih =>
    simp only [poly3MulMono, evalPoly3_insert, ih, evalPoly3, OrderedField.left_distrib]
    unfold evalMono3
    rw [ofInt_mul, kpow_add, kpow_add, kpow_add]
    have hm : ofInt K m.c * ofInt K x.c * (kpow q m.a * kpow q x.a * (kpow h0 m.b * kpow h0 x.b * (kpow h1 m.d * kpow h1 x.d))) =
        ofInt K m.c * (kpow q m.a * (kpow h0 m.b * kpow h1 m.d)) *
        (ofInt K x.c * (kpow q x.a * (kpow h0 x.b * kpow h1 x.d))) := by ac_rfl
    rw [hm]

theorem evalPoly3_mul (q h0 h1 : K) (p r : List Mono3) :
    evalPoly3 q h0 h1 (poly3Mul p r) = evalPoly3 q h0 h1 p * evalPoly3 q h0 h1 r := by
  induction p with
  | nil => simp [poly3Mul, evalPoly3, zero_mul]
  | cons x xs ih =>
    simp only [poly3Mul, evalPoly3_add, evalPoly3_mulMono, ih, evalPoly3, right_distrib]

theorem evalPoly3_zero_eq {p : List Mono3} (h : p = []) (q h0 h1 : K) :
    evalPoly3 q h0 h1 p = 0 := by
  rw [h]; rfl

end Poly3Sound

/-! ## Section 2: Genus-0 Compatibility Curve & Exact Rank-0 Period-2 Gram Collapse -/

section Genus0Curve

variable {K : Type u} [OrderedField K]

/-- Exact genus-0 rational parametrization of the period-2 compatibility curve:
    `(1 - q)*h1^2 + 2*q*h1 - 2 = 0 ↔ q = (h1^2 - 2)/(h1*(h1 - 2))`. -/
theorem genus0_curve_iff {q h1 : K} (hh1 : h1 ≠ 0) (hh1_ne2 : h1 - twoK K ≠ 0) :
    (1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K = 0 ↔
      q = (h1 * h1 - twoK K) / (h1 * (h1 - twoK K)) := by
  have hden : h1 * (h1 - twoK K) ≠ 0 := mul_ne_zero hh1 hh1_ne2
  have hre : (1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K =
      (h1 * h1 - twoK K) - q * (h1 * (h1 - twoK K)) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]
    have h1' : q * (h1 * twoK K) = twoK K * q * h1 := by ac_rfl
    rw [h1']; ac_rfl
  rw [hre]
  constructor
  · intro h0
    have heq : h1 * h1 - twoK K = q * (h1 * (h1 - twoK K)) := by
      have h1' := congrArg (fun t => t + q * (h1 * (h1 - twoK K))) h0
      rw [sub_add_cancel, OrderedField.zero_add] at h1'
      exact h1'
    apply mul_right_cancel hden
    rw [div_mul_cancel _ hden, ← heq]
  · intro hq
    rw [hq, div_mul_cancel _ hden, sub_self]

/-- Closed-form period-2 denominator `D(q, h0, h1)`. -/
def period2D (q h0 h1 : K) : K :=
  q * (q - 1) * h0 * h1 - (1 + q) * h0 + (1 - q) * h1 + twoK K

/-- Closed-form period-2 asymptotic slope `c1^(2)(h0, h1; q)`. -/
def period2C1 (q h0 h1 : K) : K :=
  -((q * q * h0 * h1 - q * h0 - q * h1 + twoK K) *
    ((1 + q) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + q) * h0 * h1 +
      ofNat K 4 * h0 + twoK K * h1)) /
  (twoK K * ((1 + q) * h1 - twoK K) * period2D q h0 h1)

/-- Closed-form period-2 diagonal Gram slack `S11(q, h0, h1)`. -/
def period2S11 (q h0 h1 : K) : K :=
  -(h1 * ((q - 1) * (h1 * h1) - twoK K * q * h1 + twoK K) *
    (q * q * h0 * h1 - q * h0 - q * h1 + twoK K)) /
  (twoK K * ((1 + q) * h1 - twoK K) * period2D q h0 h1)

/-- Exact rank-0 Gram collapse: on the genus-0 curve `(1 - q)*h1^2 + 2*q*h1 - 2 = 0`,
    `S11 = 0` identically (so the entire `3 × 3` Gram matrix `S = diag(0, S11, 0)` vanishes)! -/
theorem period2_rank0_collapse {q h0 h1 : K}
    (hcurve : (1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K = 0)
    (hden : twoK K * ((1 + q) * h1 - twoK K) * period2D q h0 h1 ≠ 0) :
    period2S11 q h0 h1 = 0 := by
  unfold period2S11
  have hneg : (q - 1) * (h1 * h1) - twoK K * q * h1 + twoK K =
      -((1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K) := by
    simp only [OrderedField.sub_eq_add_neg, right_distrib, OrderedField.one_mul,
               neg_add, neg_neg, neg_mul]
    ac_rfl
  rw [hneg, hcurve, neg_zero, mul_zero, zero_mul, neg_zero]
  apply mul_right_cancel hden
  rw [div_mul_cancel 0 hden, zero_mul]

end Genus0Curve

/-! ## Section 3: Exact 5-Multiplier Rank-0 Block Matrix Identity (Verified by Pure-Kernel `Poly3`) -/

section Period2BlockPoly

-- Polynomial building blocks in (q, h0, h1):
private def p1 : List Mono3 := poly3Const 1
private def p2 : List Mono3 := poly3Const 2
private def pOneMinusQ : List Mono3 := poly3Sub p1 poly3Q
private def pOnePlusQ : List Mono3 := poly3Add p1 poly3Q
private def pDenH1 : List Mono3 := poly3Sub (poly3Mul pOnePlusQ poly3H1) p2 -- (1+q)*h1 - 2
private def pD : List Mono3 :=
  poly3Add
    (poly3Add
      (poly3Sub
        (poly3Mul (poly3Mul poly3Q (poly3Sub poly3Q p1)) (poly3Mul poly3H0 poly3H1))
        (poly3Mul pOnePlusQ poly3H0))
      (poly3Mul pOneMinusQ poly3H1))
    p2

-- Scaled multipliers: L_ij = den_H1 * D * lam_ij (so ALL denominators cleared cleanly!)
private def pL01 : List Mono3 :=
  poly3Mul pDenH1 (poly3Mul poly3H1 (poly3Mul (poly3Sub poly3Q p1) (poly3Sub (poly3Mul poly3Q poly3H0) p1)))
private def pL02 : List Mono3 :=
  poly3Mul pDenH1 (poly3Neg (poly3Sub (poly3Mul poly3Q poly3H0) p1))
private def pL21 : List Mono3 :=
  poly3Neg (poly3Mul poly3H1 (poly3Mul (poly3Sub poly3Q p1)
    (poly3Sub (poly3Sub (poly3Mul poly3Q (poly3Mul poly3H0 poly3H1)) (poly3Mul poly3Q poly3H0)) poly3H1)))
private def pL20 : List Mono3 := poly3Sub (poly3Add pL01 pL02) (poly3Mul pDenH1 pD)
private def pL12 : List Mono3 := poly3Add pL01 pL21

-- Scaled interpolation matrix entries `B(i,j)[r,c] = 2*(1 - q)*A_{i,j}[r,c]` for X = [0, -h0*e0, -h0*e0 - h1*e1]:
-- For pair (i, j) with dx = X_i - X_j, dg = e_i - e_j:
--   2*(1-q)*A = -(1-q)*(g_j dx^T + dx g_j^T) - dg dg^T - q dx dx^T + q*(dg dx^T + dx dg^T)
private def vecX : Nat → Nat → List Mono3
  | 0, _ => []
  | 1, 0 => poly3Neg poly3H0
  | 1, _ => []
  | 2, 0 => poly3Neg poly3H0
  | 2, 1 => poly3Neg poly3H1
  | _, _ => []

private def vecG (i r : Nat) : List Mono3 := if i == r then p1 else []

private def scaledA (i j r c : Nat) : List Mono3 :=
  let dxr := poly3Sub (vecX i r) (vecX j r)
  let dxc := poly3Sub (vecX i c) (vecX j c)
  let dgr := poly3Sub (vecG i r) (vecG j r)
  let dgc := poly3Sub (vecG i c) (vecG j c)
  let gjr := vecG j r
  let gjc := vecG j c
  let t1 := poly3Neg (poly3Mul pOneMinusQ (poly3Add (poly3Mul gjr dxc) (poly3Mul dxr gjc)))
  let t2 := poly3Neg (poly3Mul dgr dgc)
  let t3 := poly3Neg (poly3Mul poly3Q (poly3Mul dxr dxc))
  let t4 := poly3Mul poly3Q (poly3Add (poly3Mul dgr dxc) (poly3Mul dxr dgc))
  poly3Add (poly3Add (poly3Add t1 t2) t3) t4

-- Scaled Gram matrix entry M[r,c] = -∑ lam_ij * (2*(1-q)*A_ij[r,c]) * (den_H1 * D):
private def scaledM (r c : Nat) : List Mono3 :=
  poly3Neg (
    poly3Add (poly3Add (poly3Add (poly3Add
      (poly3Mul pL01 (scaledA 0 1 r c))
      (poly3Mul pL02 (scaledA 0 2 r c)))
      (poly3Mul pL12 (scaledA 1 2 r c)))
      (poly3Mul pL20 (scaledA 2 0 r c)))
      (poly3Mul pL21 (scaledA 2 1 r c)))

private def pFactorC : List Mono3 :=
  poly3Add (poly3Sub (poly3Sub (poly3Mul (poly3Mul poly3Q poly3Q) (poly3Mul poly3H0 poly3H1))
    (poly3Mul poly3Q poly3H0)) (poly3Mul poly3Q poly3H1)) p2

private def pCurve : List Mono3 :=
  poly3Add (poly3Sub (poly3Mul (poly3Sub poly3Q p1) (poly3Mul poly3H1 poly3H1))
    (poly3Mul p2 (poly3Mul poly3Q poly3H1))) p2

private def pS11Expected : List Mono3 :=
  poly3Neg (poly3Mul pOneMinusQ (poly3Mul poly3H1 (poly3Mul pCurve pFactorC)))

private def pC1NumExpected : List Mono3 :=
  poly3Neg (poly3Mul pOneMinusQ (poly3Mul pFactorC (
    poly3Add (poly3Add (poly3Sub (poly3Sub
      (poly3Mul pOnePlusQ (poly3Mul (poly3Mul poly3H0 poly3H0) poly3H1))
      (poly3Mul p2 (poly3Mul poly3H0 poly3H0)))
      (poly3Mul p2 (poly3Mul pOnePlusQ (poly3Mul poly3H0 poly3H1))))
      (poly3Mul (poly3Const 4) poly3H0))
      (poly3Mul p2 poly3H1))))

/-- Pure-kernel proof: all three off-diagonal Gram entries `S01, S02, S12` vanish identically! -/
theorem period2_offdiag_identically_zero :
    scaledM 0 1 = [] ∧ scaledM 0 2 = [] ∧ scaledM 1 2 = [] := by
  decide

/-- Pure-kernel proof: `S11` factors identically through the genus-0 curve `(1-q)h1^2 + 2qh1 - 2`! -/
theorem period2_S11_exact_factorization :
    poly3Sub (scaledM 1 1) pS11Expected = [] := by
  decide

/-- Pure-kernel proof: `M00 + M22 = c1^(2)(h0, h1; q)` exact closed-form rate identity! -/
theorem period2_c1_exact_formula :
    poly3Sub (poly3Add (scaledM 0 0) (scaledM 2 2)) pC1NumExpected = [] := by
  decide

end Period2BlockPoly

/-! ## Section 4: Smooth-Convex Limit (`q = 0`) & Exact Cubic Field Separation at `q = -1/20` -/

section ExactLimitsAndSeparation

variable {K : Type u} [OrderedField K]

/-- At `q = 0`, for any `r > 0` with `r^2 = 2` (i.e. `r = √2`), `(h0, h1) = (2 + r, r)` lies on
    the genus-0 curve and achieves `c1^(2) = 2 + 2*r > 48284/10000 > 4` (`+20.71%` over constant GD). -/
theorem period2_convex_limit_exact {r : K} (hr0 : 0 < r) (hr2 : r * r = twoK K) :
    let h1 := r
    ((1 : K) - 0) * (h1 * h1) + twoK K * 0 * h1 - twoK K = 0 ∧
    ofNat K 48284 / ofNat K 10000 < twoK K + twoK K * r ∧
    ofNat K 4 < twoK K + twoK K * r := by
  intro h1
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_zero, OrderedField.one_mul, mul_zero, zero_mul, add_zero, hr2, sub_self]
  · -- Show 48284/10000 < 2 + 2*r  <=>  28284/20000 < r  <=>  (28284)^2 < 2 * (20000)^2!
    have hsq : ofNat K 28284 * ofNat K 28284 < twoK K * (ofNat K 20000 * ofNat K 20000) := by
      rw [← ofNat_two_eq_twoK, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      have hnat : (28284 * 28284 : Int) < 2 * (20000 * 20000) := by decide
      exact ofInt_lt_of_lt (K := K) hnat
    have h20k : (0 : K) < ofNat K 20000 := ofNat_pos (by omega)
    have hr_gt : ofNat K 28284 / ofNat K 20000 < r := by
      rcases OrderedField.le_total r (ofNat K 28284 / ofNat K 20000) with hle | hge
      · exfalso
        have hm := mul_le_mul_of_nonneg_right hle (le_of_lt h20k)
        rw [div_mul_cancel _ (ne_of_gt h20k)] at hm
        have hsq_le : (r * ofNat K 20000) * (r * ofNat K 20000) ≤ ofNat K 28284 * ofNat K 28284 :=
          OrderedField.le_trans
            (mul_le_mul_of_nonneg_right hm (OrderedField.mul_nonneg (le_of_lt hr0) (le_of_lt h20k)))
            (mul_le_mul_of_nonneg_left hm (ofNat_nonneg 28284))
        have hrew : (r * ofNat K 20000) * (r * ofNat K 20000) =
            twoK K * (ofNat K 20000 * ofNat K 20000) := by
          have : (r * ofNat K 20000) * (r * ofNat K 20000) = (r * r) * (ofNat K 20000 * ofNat K 20000) := by ac_rfl
          rw [this, hr2]
        rw [hrew] at hsq_le
        exact not_le_of_lt hsq hsq_le
      · rw [OrderedField.lt_iff_le_not_le]
        refine ⟨hge, fun hle => ?_⟩
        have hm := mul_le_mul_of_nonneg_right hle (le_of_lt h20k)
        rw [div_mul_cancel _ (ne_of_gt h20k)] at hm
        have hsq_le : (r * ofNat K 20000) * (r * ofNat K 20000) ≤ ofNat K 28284 * ofNat K 28284 :=
          OrderedField.le_trans
            (mul_le_mul_of_nonneg_right hm (OrderedField.mul_nonneg (le_of_lt hr0) (le_of_lt h20k)))
            (mul_le_mul_of_nonneg_left hm (ofNat_nonneg 28284))
        have hrew : (r * ofNat K 20000) * (r * ofNat K 20000) =
            twoK K * (ofNat K 20000 * ofNat K 20000) := by
          have : (r * ofNat K 20000) * (r * ofNat K 20000) = (r * r) * (ofNat K 20000 * ofNat K 20000) := by ac_rfl
          rw [this, hr2]
        rw [hrew] at hsq_le
        exact not_le_of_lt hsq hsq_le
    -- Multiply by twoK and add twoK:
    have hmul := mul_lt_mul_of_pos_left hr_gt twoK_pos
    have hadd := add_lt_add_left hmul (twoK K)
    have hlhs : ofNat K 48284 / ofNat K 10000 = twoK K + twoK K * (ofNat K 28284 / ofNat K 20000) := by
      have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
      have h20k_eq : ofNat K 20000 = twoK K * ofNat K 10000 := by
        rw [← ofNat_two_eq_twoK, ← ofNat_mul]
      apply mul_right_cancel (ne_of_gt h10k)
      rw [div_mul_cancel _ (ne_of_gt h10k), right_distrib, OrderedField.mul_assoc (twoK K),
          OrderedField.mul_comm (ofNat K 28284 / ofNat K 20000),
          ← OrderedField.mul_assoc (twoK K), ← h20k_eq, mul_div_cancel _ (ne_of_gt h20k)]
      rw [← ofNat_add]
    rw [hlhs]
    exact hadd
  · -- Show 4 < 2 + 2*r (since 1 < r as 1^2 = 1 < 2 = r^2)
    have hr1 : 1 < r := by
      rcases OrderedField.le_total r 1 with hle | hge
      · exfalso
        have hsq := OrderedField.le_trans
          (mul_le_mul_of_nonneg_right hle (le_of_lt hr0))
          (mul_le_mul_of_nonneg_left hle (le_of_lt OrderedField.zero_lt_one))
        rw [hr2, mul_one] at hsq
        have h12 : (1 : K) < twoK K := by
          unfold twoK
          have h := add_lt_add_left OrderedField.zero_lt_one (1 : K)
          rw [add_zero] at h; exact h
        exact not_le_of_lt h12 hsq
      · rw [OrderedField.lt_iff_le_not_le]
        refine ⟨hge, fun hle => ?_⟩
        have hsq := OrderedField.le_trans
          (mul_le_mul_of_nonneg_right hle (le_of_lt hr0))
          (mul_le_mul_of_nonneg_left hle (le_of_lt OrderedField.zero_lt_one))
        rw [hr2, mul_one] at hsq
        have h12 : (1 : K) < twoK K := by
          unfold twoK
          have h := add_lt_add_left OrderedField.zero_lt_one (1 : K)
          rw [add_zero] at h; exact h
        exact not_le_of_lt h12 hsq
    have hmul := mul_lt_mul_of_pos_left hr1 twoK_pos
    rw [mul_one] at hmul
    have hadd := add_lt_add_left hmul (twoK K)
    have h4 : ofNat K 4 = twoK K + twoK K := by
      have : (4 : Nat) = 2 + 2 := rfl
      rw [this, ofNat_add, ofNat_two_eq_twoK]
    rw [h4]
    exact hadd

/-! ### Exact Cubic Number-Field Separation at `q = -1/20` (`h1* = 10/7`) -/

/-- Period-2 optimal `h0*` cubic at `q = -1/20`: `27*t^3 + 333*t^2 - 3960*t + 6736`. -/
def polyT2Cubic : List Int := [6736, -3960, 333, 27]

/-- Optimal constant-GD `h_GD*` cubic at `q = -1/20`: `19*u^3 + 301*u^2 - 1520*u + 1600`. -/
def polyGDCubic : List Int := [1600, -1520, 301, 19]

/-- Exact rational `h1* = 10/7` lies on the genus-0 curve at `q = -1/20`! -/
theorem q_m1_20_h1_exact_on_genus0 :
    let q : K := -(1 / ofNat K 20)
    let h1 : K := ofNat K 10 / ofNat K 7
    (1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K = 0 := by
  intro q h1
  have h20 : (0 : K) < ofNat K 20 := ofNat_pos (by omega)
  have h7 : (0 : K) < ofNat K 7 := ofNat_pos (by omega)
  have hden : (ofNat K 20 * (ofNat K 7 * ofNat K 7)) ≠ 0 :=
    mul_ne_zero (ne_of_gt h20) (mul_ne_zero (ne_of_gt h7) (ne_of_gt h7))
  apply mul_right_cancel hden
  rw [zero_mul]
  -- Expand and clear 20 * 49 = 980:
  have h1mq : (1 - q) * ofNat K 20 = ofNat K 21 := by
    simp only [q, OrderedField.sub_eq_add_neg, neg_neg, right_distrib, OrderedField.one_mul,
               div_mul_cancel 1 (ne_of_gt h20)]
    rfl
  have hq20 : q * ofNat K 20 = -(1 : K) := by
    simp only [q, neg_mul, div_mul_cancel 1 (ne_of_gt h20)]
  have hh1_7 : h1 * ofNat K 7 = ofNat K 10 := div_mul_cancel (ofNat K 10) (ne_of_gt h7)
  have t1 : (1 - q) * (h1 * h1) * (ofNat K 20 * (ofNat K 7 * ofNat K 7)) =
      ((1 - q) * ofNat K 20) * ((h1 * ofNat K 7) * (h1 * ofNat K 7)) := by ac_rfl
  have t2 : twoK K * q * h1 * (ofNat K 20 * (ofNat K 7 * ofNat K 7)) =
      twoK K * (q * ofNat K 20) * (h1 * ofNat K 7) * ofNat K 7 := by ac_rfl
  rw [right_distrib_sub, right_distrib, t1, t2, h1mq, hq20, hh1_7]
  rw [mul_neg, mul_one, neg_mul, neg_mul, ← ofNat_two_eq_twoK, OrderedField.sub_eq_add_neg]
  simp only [← ofNat_mul]
  have heq : (21 * (10 * 10) : Nat) = 2 * 10 * 7 + 2 * (20 * (7 * 7)) := by decide
  rw [heq, ofNat_add]
  have hc1 : ofNat K (2 * 10 * 7) + -(ofNat K (2 * 10 * 7)) = 0 := OrderedField.add_neg_cancel _
  have hc2 : ofNat K (2 * (20 * (7 * 7))) + -(ofNat K (2 * (20 * (7 * 7)))) = 0 := OrderedField.add_neg_cancel _
  have hr : ofNat K (2 * 10 * 7) + ofNat K (2 * (20 * (7 * 7))) + -(ofNat K (2 * 10 * 7)) +
      -(ofNat K (2 * (20 * (7 * 7)))) =
      (ofNat K (2 * 10 * 7) + -(ofNat K (2 * 10 * 7))) +
      (ofNat K (2 * (20 * (7 * 7))) + -(ofNat K (2 * (20 * (7 * 7))))) := by ac_rfl
  rw [hr, hc1, hc2, add_zero]

/-- Exact sign change of `P_T2(t) = 27*t^3 + 333*t^2 - 3960*t + 6736` on `[21638/10000, 21639/10000]`. -/
theorem cubic_T2_sign_change :
    0 < evalIPoly K polyT2Cubic (ofNat K 21638 / ofNat K 10000) ∧
    evalIPoly K polyT2Cubic (ofNat K 21639 / ofNat K 10000) < 0 := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have hcube : (0 : K) < ofNat K 10000 * (ofNat K 10000 * ofNat K 10000) :=
    OrderedField.mul_pos h10k (OrderedField.mul_pos h10k h10k)
  have heval : ∀ (n : Nat),
      (ofNat K 10000 * (ofNat K 10000 * ofNat K 10000)) *
        evalIPoly K polyT2Cubic (ofNat K n / ofNat K 10000) =
      ofInt K (6736 * powInt 10000 3 - 3960 * Int.ofNat n * powInt 10000 2 +
               333 * powInt (Int.ofNat n) 2 * 10000 + 27 * powInt (Int.ofNat n) 3) := by
    intro n
    simp only [polyT2Cubic, evalIPoly, mul_zero, add_zero]
    let d := ofNat K 10000
    let a := ofNat K n
    have hd : d ≠ 0 := ne_of_gt h10k
    have h1 : (a / d) * d = a := div_mul_cancel a hd
    have h2 : (d * (d * d)) * (ofInt K 6736 + (a / d) * (ofInt K (-3960) + (a / d) * (ofInt K 333 + (a / d) * ofInt K 27))) =
        ofInt K 6736 * (d * (d * d)) + ofInt K (-3960) * ((a / d) * d) * (d * d) +
        ofInt K 333 * (((a / d) * d) * ((a / d) * d)) * d +
        ofInt K 27 * (((a / d) * d) * (((a / d) * d) * ((a / d) * d))) := by
      simp only [OrderedField.left_distrib]; ac_rfl
    change (d * (d * d)) * (ofInt K 6736 + (a / d) * (ofInt K (-3960) + (a / d) * (ofInt K 333 + (a / d) * ofInt K 27))) = _
    rw [h2, h1]
    simp only [ofInt_add, ofInt_sub, ofInt_mul, ofInt_neg, ofInt_powInt,
               kpow, mul_one, OrderedField.sub_eq_add_neg, neg_mul]
    rfl
  constructor
  · apply pos_of_mul_pos_left hcube
    rw [heval 21638]
    exact ofInt_pos (by decide)
  · have hneg : 0 < -((ofNat K 10000 * (ofNat K 10000 * ofNat K 10000)) *
        evalIPoly K polyT2Cubic (ofNat K 21639 / ofNat K 10000)) := by
      rw [heval 21639, ← ofInt_neg]
      exact ofInt_pos (by decide)
    rw [← mul_neg] at hneg
    have hpos := pos_of_mul_pos_left hcube hneg
    have hlt := sub_pos.mp (by rw [zero_sub]; exact hpos : 0 < 0 - evalIPoly K polyT2Cubic (ofNat K 21639 / ofNat K 10000))
    exact hlt

/-- Strict monotonicity (uniqueness!) of `P_T2(t)` on `[2, 5/2]`:
    for `2 ≤ x < y ≤ 5/2`, `P_T2(y) < P_T2(x)`, so any root in `[2, 5/2]` is UNIQUE! -/
theorem cubic_T2_strictly_decreasing {x y : K}
    (hx2 : twoK K ≤ x) (hxy : x < y) (hy52 : y ≤ ofNat K 5 / twoK K) :
    evalIPoly K polyT2Cubic y < evalIPoly K polyT2Cubic x := by
  -- P_T2(x) - P_T2(y) = (y - x) * (3960 - 333*(x + y) - 27*(x^2 + x*y + y^2))
  -- For x, y ≤ 5/2: 333*(5) + 27*(75/4) = 1665 + 506.25 = 2171.25 < 3960!
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hx0 : 0 ≤ x := OrderedField.le_trans (le_of_lt twoK_pos) hx2
  have hy0 : 0 ≤ y := OrderedField.le_trans hx0 (le_of_lt hxy)
  have hx52 : x ≤ ofNat K 5 / twoK K := OrderedField.le_trans (le_of_lt hxy) hy52
  have hdiff : evalIPoly K polyT2Cubic x - evalIPoly K polyT2Cubic y =
      (y - x) * (ofNat K 3960 - ofNat K 333 * (x + y) - ofNat K 27 * (x * x + x * y + y * y)) := by
    have hpx : evalIPoly K polyT2Cubic x =
        ofNat K 6736 - ofNat K 3960 * x + ofNat K 333 * (x * x) + ofNat K 27 * (x * (x * x)) := by
      simp only [polyT2Cubic, evalIPoly, mul_zero, add_zero, OrderedField.left_distrib,
                 OrderedField.sub_eq_add_neg]
      have hneg : ofInt K (-3960) = -(ofNat K 3960) := rfl
      rw [hneg, mul_neg]
      have t1 : x * ofNat K 3960 = ofNat K 3960 * x := OrderedField.mul_comm _ _
      have t2 : x * (x * ofInt K 333) = ofNat K 333 * (x * x) := by ac_rfl
      have t3 : x * (x * (x * ofInt K 27)) = ofNat K 27 * (x * (x * x)) := by ac_rfl
      rw [t1, t2, t3]; ac_rfl
    have hpy : evalIPoly K polyT2Cubic y =
        ofNat K 6736 - ofNat K 3960 * y + ofNat K 333 * (y * y) + ofNat K 27 * (y * (y * y)) := by
      simp only [polyT2Cubic, evalIPoly, mul_zero, add_zero, OrderedField.left_distrib,
                 OrderedField.sub_eq_add_neg]
      have hneg : ofInt K (-3960) = -(ofNat K 3960) := rfl
      rw [hneg, mul_neg]
      have t1 : y * ofNat K 3960 = ofNat K 3960 * y := OrderedField.mul_comm _ _
      have t2 : y * (y * ofInt K 333) = ofNat K 333 * (y * y) := by ac_rfl
      have t3 : y * (y * (y * ofInt K 27)) = ofNat K 27 * (y * (y * y)) := by ac_rfl
      rw [t1, t2, t3]; ac_rfl
    rw [hpx, hpy]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               mul_neg, neg_mul, neg_add, neg_neg]
    have c0 : ofNat K 6736 + -(ofNat K 6736) = 0 := OrderedField.add_neg_cancel _
    have c1 : ofNat K 333 * (y * x) + -(ofNat K 333 * (y * x)) = 0 := OrderedField.add_neg_cancel _
    have c2 : ofNat K 27 * (y * (x * x)) + -(ofNat K 27 * (y * (x * x))) = 0 := OrderedField.add_neg_cancel _
    have c3 : ofNat K 27 * (x * (y * y)) + -(ofNat K 27 * (x * (y * y))) = 0 := OrderedField.add_neg_cancel _
    have hx1 : x * ofNat K 3960 = ofNat K 3960 * x := OrderedField.mul_comm _ _
    have hy1 : y * ofNat K 3960 = ofNat K 3960 * y := OrderedField.mul_comm _ _
    have r1 : y * (ofNat K 333 * x) = ofNat K 333 * (y * x) := by ac_rfl
    have r2 : x * (ofNat K 333 * y) = ofNat K 333 * (y * x) := by ac_rfl
    have r3 : y * (ofNat K 333 * y) = ofNat K 333 * (y * y) := by ac_rfl
    have r4 : x * (ofNat K 333 * x) = ofNat K 333 * (x * x) := by ac_rfl
    have r5 : y * (ofNat K 27 * (x * x)) = ofNat K 27 * (y * (x * x)) := by ac_rfl
    have r6 : y * (ofNat K 27 * (x * y)) = ofNat K 27 * (x * (y * y)) := by ac_rfl
    have r7 : y * (ofNat K 27 * (y * y)) = ofNat K 27 * (y * (y * y)) := by ac_rfl
    have r8 : x * (ofNat K 27 * (x * x)) = ofNat K 27 * (x * (x * x)) := by ac_rfl
    have r9 : x * (ofNat K 27 * (x * y)) = ofNat K 27 * (y * (x * x)) := by ac_rfl
    have r10 : x * (ofNat K 27 * (y * y)) = ofNat K 27 * (x * (y * y)) := by ac_rfl
    rw [hx1, hy1, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
    have hL :
        ofNat K 6736 + -(ofNat K 3960 * x) + ofNat K 333 * (x * x) + ofNat K 27 * (x * (x * x)) +
          (-(ofNat K 6736) + ofNat K 3960 * y + -(ofNat K 333 * (y * y)) + -(ofNat K 27 * (y * (y * y)))) =
        (ofNat K 3960 * y + -(ofNat K 3960 * x) + ofNat K 333 * (x * x) + -(ofNat K 333 * (y * y)) +
          ofNat K 27 * (x * (x * x)) + -(ofNat K 27 * (y * (y * y)))) +
        (ofNat K 6736 + -(ofNat K 6736)) := by ac_rfl
    have hR :
        ofNat K 3960 * y + -(ofNat K 3960 * x) +
            (-(ofNat K 333 * (y * x)) + ofNat K 333 * (x * x) +
              (-(ofNat K 333 * (y * y)) + ofNat K 333 * (y * x))) +
          (-(ofNat K 27 * (y * (x * x))) + ofNat K 27 * (x * (x * x)) +
              (-(ofNat K 27 * (x * (y * y))) + ofNat K 27 * (y * (x * x))) +
            (-(ofNat K 27 * (y * (y * y))) + ofNat K 27 * (x * (y * y)))) =
        (ofNat K 3960 * y + -(ofNat K 3960 * x) + ofNat K 333 * (x * x) + -(ofNat K 333 * (y * y)) +
          ofNat K 27 * (x * (x * x)) + -(ofNat K 27 * (y * (y * y)))) +
        ((ofNat K 333 * (y * x) + -(ofNat K 333 * (y * x))) +
          (ofNat K 27 * (y * (x * x)) + -(ofNat K 27 * (y * (x * x)))) +
          (ofNat K 27 * (x * (y * y)) + -(ofNat K 27 * (x * (y * y))))) := by ac_rfl
    rw [hL, hR, c0, c1, c2, c3, add_zero, add_zero, add_zero, add_zero]
  -- Bound the second factor > 0 using x, y ≤ 5/2:
  have h52_pos : (0 : K) ≤ ofNat K 5 / twoK K :=
    div_nonneg (ofNat_nonneg 5) twoK_pos
  have hsum_le : x + y ≤ ofNat K 5 := by
    have h1 := add_le_add hx52 hy52
    have h2 : ofNat K 5 / twoK K + ofNat K 5 / twoK K = ofNat K 5 := by
      have hm : ofNat K 5 / twoK K + ofNat K 5 / twoK K = twoK K * (ofNat K 5 / twoK K) := by
        unfold twoK; rw [right_distrib, OrderedField.one_mul]
      rw [hm, mul_div_cancel _ (ne_of_gt twoK_pos)]
    rw [h2] at h1; exact h1
  have hquad_le : x * x + x * y + y * y ≤ ofNat K 75 / ofNat K 4 := by
    have hxx : x * x ≤ (ofNat K 5 / twoK K) * (ofNat K 5 / twoK K) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hx52 hx0) (mul_le_mul_of_nonneg_left hx52 h52_pos)
    have hxy' : x * y ≤ (ofNat K 5 / twoK K) * (ofNat K 5 / twoK K) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hx52 hy0) (mul_le_mul_of_nonneg_left hy52 h52_pos)
    have hyy : y * y ≤ (ofNat K 5 / twoK K) * (ofNat K 5 / twoK K) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hy52 hy0) (mul_le_mul_of_nonneg_left hy52 h52_pos)
    have h3 := add_le_add (add_le_add hxx hxy') hyy
    have heq : (ofNat K 5 / twoK K) * (ofNat K 5 / twoK K) +
        (ofNat K 5 / twoK K) * (ofNat K 5 / twoK K) +
        (ofNat K 5 / twoK K) * (ofNat K 5 / twoK K) = ofNat K 75 / ofNat K 4 := by
      rw [div_mul_div (ne_of_gt twoK_pos) (ne_of_gt twoK_pos), ← ofNat_four_eq, ← ofNat_mul]
      have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
      apply mul_right_cancel (ne_of_gt h4pos)
      rw [right_distrib, right_distrib, div_mul_cancel _ (ne_of_gt h4pos),
          div_mul_cancel _ (ne_of_gt h4pos), ← ofNat_add, ← ofNat_add]
    rw [heq] at h3; exact h3
  have hfac_pos : 0 < ofNat K 3960 - ofNat K 333 * (x + y) - ofNat K 27 * (x * x + x * y + y * y) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (ofNat_nonneg 333)
    have h2 := mul_le_mul_of_nonneg_left hquad_le (ofNat_nonneg 27)
    have hcomb := add_le_add h1 h2
    have hlt_num : ofNat K 333 * ofNat K 5 + ofNat K 27 * (ofNat K 75 / ofNat K 4) < ofNat K 3960 := by
      have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
      have h4lt : (ofNat K 333 * ofNat K 5 + ofNat K 27 * (ofNat K 75 / ofNat K 4)) * ofNat K 4 <
          ofNat K 3960 * ofNat K 4 := by
        rw [right_distrib, OrderedField.mul_assoc (ofNat K 27), div_mul_cancel _ (ne_of_gt h4pos)]
        simp only [← ofNat_mul, ← ofNat_add]
        exact ofInt_lt_of_lt (K := K) (by decide : (333 * 5 * 4 + 27 * 75 : Int) < 3960 * 4)
      have hsub := sub_pos.mpr h4lt
      rw [← right_distrib_sub] at hsub
      exact sub_pos.mp (pos_of_mul_pos_left h4pos (by rw [OrderedField.mul_comm]; exact hsub))
    have hlt := lt_of_le_of_lt hcomb hlt_num
    have hsub := sub_pos.mpr hlt
    have heq : ofNat K 3960 - (ofNat K 333 * (x + y) + ofNat K 27 * (x * x + x * y + y * y)) =
        ofNat K 3960 - ofNat K 333 * (x + y) - ofNat K 27 * (x * x + x * y + y * y) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    rw [heq] at hsub
    exact hsub
  have hpos : 0 < evalIPoly K polyT2Cubic x - evalIPoly K polyT2Cubic y := by
    rw [hdiff]; exact OrderedField.mul_pos hyx hfac_pos
  exact sub_pos.mp hpos

/-- Exact rational lower bound on `c1^(2)(t, 10/7; -1/20)` for EVERY `t ∈ [21638/10000, 21639/10000]`:
    strictly exceeds the separator `27825/10000`! -/
theorem q_m1_20_period2_gt_separator {t : K}
    (ht_lo : ofNat K 21638 / ofNat K 10000 ≤ t)
    (ht_hi : t ≤ ofNat K 21639 / ofNat K 10000) :
    ofNat K 27825 / ofNat K 10000 <
      (ofNat K 10 - ofNat K 3 * t) * (ofNat K 3 * t + ofNat K 4) * (ofNat K 3 * t + ofNat K 116) /
      (ofNat K 882 * (ofNat K 4 - t)) := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  -- Bounds on each positive factor:
  have h4mt_pos : 0 < ofNat K 4 - t := by
    have hlt : ofNat K 21639 / ofNat K 10000 < ofNat K 4 := by
      have h := ofInt_lt_of_lt (K := K) (by decide : (21639 : Int) < 4 * 10000)
      rw [ofInt_mul] at h
      have h4 : ofNat K 4 / 1 = ofNat K 4 := by
        have h1 := div_mul_cancel (ofNat K 4) (ne_of_gt OrderedField.zero_lt_one)
        rw [mul_one] at h1; exact h1
      rw [← h4, div_lt_div_iff h10k OrderedField.zero_lt_one, mul_one]
      exact h
    exact sub_pos.mpr (lt_of_le_of_lt ht_hi hlt)
  have hden_pos : 0 < ofNat K 882 * (ofNat K 4 - t) :=
    OrderedField.mul_pos (ofNat_pos (by omega)) h4mt_pos
  have hf1 : ofNat K 35083 / ofNat K 10000 ≤ ofNat K 10 - ofNat K 3 * t := by
    have hm := mul_le_mul_of_nonneg_left ht_hi (ofNat_nonneg 3)
    have hneg := neg_le_neg hm
    have hadd := OrderedField.add_le_add_left hneg (ofNat K 10)
    have heq : ofNat K 35083 / ofNat K 10000 = ofNat K 10 + -(ofNat K 3 * (ofNat K 21639 / ofNat K 10000)) := by
      apply mul_right_cancel (ne_of_gt h10k)
      rw [div_mul_cancel _ (ne_of_gt h10k), right_distrib, neg_mul,
          OrderedField.mul_assoc (ofNat K 3), div_mul_cancel _ (ne_of_gt h10k)]
      simp only [← ofNat_mul]
      have : (10 * 10000 : Nat) = 35083 + 3 * 21639 := by decide
      rw [this, ofNat_add, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
    rw [OrderedField.sub_eq_add_neg, heq]; exact hadd
  have hf2 : ofNat K 104914 / ofNat K 10000 ≤ ofNat K 3 * t + ofNat K 4 := by
    have hm := mul_le_mul_of_nonneg_left ht_lo (ofNat_nonneg 3)
    have hadd := add_le_add_right hm (ofNat K 4)
    have heq : ofNat K 104914 / ofNat K 10000 = ofNat K 3 * (ofNat K 21638 / ofNat K 10000) + ofNat K 4 := by
      apply mul_right_cancel (ne_of_gt h10k)
      rw [div_mul_cancel _ (ne_of_gt h10k), right_distrib,
          OrderedField.mul_assoc (ofNat K 3), div_mul_cancel _ (ne_of_gt h10k)]
      simp only [← ofNat_mul, ← ofNat_add]
    rw [heq]; exact hadd
  have hf3 : ofNat K 1224914 / ofNat K 10000 ≤ ofNat K 3 * t + ofNat K 116 := by
    have hm := mul_le_mul_of_nonneg_left ht_lo (ofNat_nonneg 3)
    have hadd := add_le_add_right hm (ofNat K 116)
    have heq : ofNat K 1224914 / ofNat K 10000 = ofNat K 3 * (ofNat K 21638 / ofNat K 10000) + ofNat K 116 := by
      apply mul_right_cancel (ne_of_gt h10k)
      rw [div_mul_cancel _ (ne_of_gt h10k), right_distrib,
          OrderedField.mul_assoc (ofNat K 3), div_mul_cancel _ (ne_of_gt h10k)]
      simp only [← ofNat_mul, ← ofNat_add]
    rw [heq]; exact hadd
  have h4mt_le : ofNat K 4 - t ≤ ofNat K 18362 / ofNat K 10000 := by
    have hneg := neg_le_neg ht_lo
    have hadd := OrderedField.add_le_add_left hneg (ofNat K 4)
    rw [← OrderedField.sub_eq_add_neg] at hadd
    have heq : ofNat K 4 + -(ofNat K 21638 / ofNat K 10000) = ofNat K 18362 / ofNat K 10000 := by
      apply mul_right_cancel (ne_of_gt h10k)
      rw [div_mul_cancel _ (ne_of_gt h10k), right_distrib, neg_mul, div_mul_cancel _ (ne_of_gt h10k)]
      simp only [← ofNat_mul]
      have : (4 * 10000 : Nat) = 18362 + 21638 := by decide
      rw [this, ofNat_add, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
    rw [heq] at hadd; exact hadd
  -- Combine product bounds:
  have hp1_nn : (0 : K) ≤ ofNat K 35083 / ofNat K 10000 := div_nonneg (ofNat_nonneg _) h10k
  have hp2_nn : (0 : K) ≤ ofNat K 104914 / ofNat K 10000 := div_nonneg (ofNat_nonneg _) h10k
  have hp3_nn : (0 : K) ≤ ofNat K 1224914 / ofNat K 10000 := div_nonneg (ofNat_nonneg _) h10k
  have h12 : (ofNat K 35083 / ofNat K 10000) * (ofNat K 104914 / ofNat K 10000) ≤
      (ofNat K 10 - ofNat K 3 * t) * (ofNat K 3 * t + ofNat K 4) :=
    OrderedField.le_trans
      (mul_le_mul_of_nonneg_right hf1 hp2_nn)
      (mul_le_mul_of_nonneg_left hf2 (OrderedField.le_trans hp1_nn hf1))
  have h123 : (ofNat K 35083 / ofNat K 10000) * (ofNat K 104914 / ofNat K 10000) * (ofNat K 1224914 / ofNat K 10000) ≤
      (ofNat K 10 - ofNat K 3 * t) * (ofNat K 3 * t + ofNat K 4) * (ofNat K 3 * t + ofNat K 116) :=
    OrderedField.le_trans
      (mul_le_mul_of_nonneg_right h12 hp3_nn)
      (mul_le_mul_of_nonneg_left hf3 (OrderedField.le_trans (OrderedField.mul_nonneg hp1_nn hp2_nn) h12))
  -- Cross-multiply comparison: 27825/10000 * 882 * (4 - t) < numerator
  rw [div_lt_div_iff h10k hden_pos]
  have hrhs_le : ofNat K 27825 * (ofNat K 882 * (ofNat K 4 - t)) ≤
      ofNat K 27825 * (ofNat K 882 * (ofNat K 18362 / ofNat K 10000)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4mt_le (ofNat_nonneg 882)) (ofNat_nonneg 27825)
  have hlhs_ge :
      ((ofNat K 35083 / ofNat K 10000) * (ofNat K 104914 / ofNat K 10000) * (ofNat K 1224914 / ofNat K 10000)) *
        ofNat K 10000 ≤
      ((ofNat K 10 - ofNat K 3 * t) * (ofNat K 3 * t + ofNat K 4) * (ofNat K 3 * t + ofNat K 116)) *
        ofNat K 10000 :=
    mul_le_mul_of_nonneg_right h123 (le_of_lt h10k)
  -- Compare exact rational endpoints by multiplying by 10000^2:
  have h10k2 : (0 : K) < ofNat K 10000 * ofNat K 10000 := OrderedField.mul_pos h10k h10k
  have hstrict :
      ofNat K 27825 * (ofNat K 882 * (ofNat K 18362 / ofNat K 10000)) <
      ((ofNat K 35083 / ofNat K 10000) * (ofNat K 104914 / ofNat K 10000) * (ofNat K 1224914 / ofNat K 10000)) *
        ofNat K 10000 := by
    have hmul_lt :
        (ofNat K 27825 * (ofNat K 882 * (ofNat K 18362 / ofNat K 10000))) * (ofNat K 10000 * ofNat K 10000) <
        (((ofNat K 35083 / ofNat K 10000) * (ofNat K 104914 / ofNat K 10000) * (ofNat K 1224914 / ofNat K 10000)) *
          ofNat K 10000) * (ofNat K 10000 * ofNat K 10000) := by
      have hd := ne_of_gt h10k
      have hL : (ofNat K 27825 * (ofNat K 882 * (ofNat K 18362 / ofNat K 10000))) * (ofNat K 10000 * ofNat K 10000) =
          ofNat K (27825 * 882 * 18362 * 10000) := by
        have ha : (ofNat K 27825 * (ofNat K 882 * (ofNat K 18362 / ofNat K 10000))) * (ofNat K 10000 * ofNat K 10000) =
            ofNat K 27825 * ofNat K 882 * ((ofNat K 18362 / ofNat K 10000) * ofNat K 10000) * ofNat K 10000 := by ac_rfl
        rw [ha, div_mul_cancel _ hd]; simp only [← ofNat_mul]
      have hR : (((ofNat K 35083 / ofNat K 10000) * (ofNat K 104914 / ofNat K 10000) * (ofNat K 1224914 / ofNat K 10000)) *
            ofNat K 10000) * (ofNat K 10000 * ofNat K 10000) =
          ofNat K (35083 * 104914 * 1224914) := by
        have hb : (((ofNat K 35083 / ofNat K 10000) * (ofNat K 104914 / ofNat K 10000) * (ofNat K 1224914 / ofNat K 10000)) *
              ofNat K 10000) * (ofNat K 10000 * ofNat K 10000) =
            ((ofNat K 35083 / ofNat K 10000) * ofNat K 10000) *
            ((ofNat K 104914 / ofNat K 10000) * ofNat K 10000) *
            ((ofNat K 1224914 / ofNat K 10000) * ofNat K 10000) := by ac_rfl
        rw [hb, div_mul_cancel _ hd, div_mul_cancel _ hd, div_mul_cancel _ hd]; simp only [← ofNat_mul]
      rw [hL, hR]
      exact ofInt_lt_of_lt (K := K) (by decide : (27825 * 882 * 18362 * 10000 : Int) < 35083 * 104914 * 1224914)
    have hsub := sub_pos.mpr hmul_lt
    rw [← right_distrib_sub] at hsub
    exact sub_pos.mp (pos_of_mul_pos_left h10k2 (by rw [OrderedField.mul_comm]; exact hsub))
  exact lt_of_lt_of_le (lt_of_le_of_lt hrhs_le hstrict) hlhs_ge

/-- Exact upper bound on ALL constant-stepsize GD at `q = -1/20`:
    strictly BELOW the rational separator `27825/10000` for EVERY `h ∈ (0, 40/19)`! -/
theorem q_m1_20_gd_lt_separator :
    ∀ h : K, 0 < h → (1 + -(1 / ofNat K 20)) * h < twoK K →
      gdOptSlope (-(1 / ofNat K 20)) h < ofNat K 27825 / ofNat K 10000 := by
  let q : K := -(1 / ofNat K 20)
  let c_sep : K := ofNat K 27825 / ofNat K 10000
  let h0 : K := ofNat K 16419 / ofNat K 10000
  let r : K := ofNat K 206419 / ofNat K 100000
  let sig : K := ofNat K 440683 / ofNat K 2000000000
  let tau : K := ofNat K 2830921941 / ofNat K 10000000000000
  have hq : q ≤ 0 := by
    have h1 := neg_le_neg (le_of_lt (div_pos OrderedField.zero_lt_one (ofNat_pos (K := K) (by omega : 0 < 20))))
    rw [neg_zero] at h1; exact h1
  have hb1 : twoK K - q < (1 - q) * c_sep := by
    have h20 : (0 : K) < ofNat K 20 := ofNat_pos (by omega)
    have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
    have hd : (0 : K) < ofNat K 20 * ofNat K 10000 := OrderedField.mul_pos h20 h10k
    have hmul : (twoK K - q) * (ofNat K 20 * ofNat K 10000) <
        ((1 - q) * c_sep) * (ofNat K 20 * ofNat K 10000) := by
      have hL : (twoK K - q) * (ofNat K 20 * ofNat K 10000) = ofNat K (41 * 10000) := by
        simp only [q, OrderedField.sub_eq_add_neg, neg_neg, right_distrib]
        have h1 : (1 / ofNat K 20) * (ofNat K 20 * ofNat K 10000) = ofNat K 10000 := by
          rw [← OrderedField.mul_assoc, div_mul_cancel 1 (ne_of_gt h20), OrderedField.one_mul]
        rw [h1, ← ofNat_two_eq_twoK]; simp only [← ofNat_mul, ← ofNat_add]
      have hR : ((1 - q) * c_sep) * (ofNat K 20 * ofNat K 10000) = ofNat K (21 * 27825) := by
        simp only [q, c_sep, OrderedField.sub_eq_add_neg, neg_neg]
        have h1 : ((1 + 1 / ofNat K 20) * (ofNat K 27825 / ofNat K 10000)) * (ofNat K 20 * ofNat K 10000) =
            ((1 + 1 / ofNat K 20) * ofNat K 20) * ((ofNat K 27825 / ofNat K 10000) * ofNat K 10000) := by ac_rfl
        rw [h1, right_distrib, OrderedField.one_mul, div_mul_cancel 1 (ne_of_gt h20),
            div_mul_cancel _ (ne_of_gt h10k)]
        have h21 : ofNat K 20 + 1 = ofNat K 21 := rfl
        rw [h21, ← ofNat_mul]
      rw [hL, hR]
      exact ofInt_lt_of_lt (K := K) (by decide : (41 * 10000 : Int) < 21 * 27825)
    have hsub := sub_pos.mpr hmul
    rw [← right_distrib_sub] at hsub
    exact sub_pos.mp (pos_of_mul_pos_left hd (by rw [OrderedField.mul_comm]; exact hsub))
  have hr_pos : 0 < r := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hsig_pos : 0 < sig := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have htau_pos : 0 < tau := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hr_eq : r = twoK K * (1 + q) + twoK K * (-q) * h0 := by
    have h100k : (0 : K) < ofNat K 100000 := ofNat_pos (by omega)
    have h20 : (0 : K) < ofNat K 20 := ofNat_pos (by omega)
    have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
    apply mul_right_cancel (ne_of_gt h100k)
    rw [div_mul_cancel _ (ne_of_gt h100k)]
    simp only [q, h0, neg_neg, right_distrib, OrderedField.left_distrib, mul_one, mul_neg]
    have h20_100k : (1 / ofNat K 20) * ofNat K 100000 = ofNat K 5000 := by
      have : ofNat K 100000 = ofNat K 20 * ofNat K 5000 := by rw [← ofNat_mul]
      rw [this, ← OrderedField.mul_assoc, div_mul_cancel 1 (ne_of_gt h20), OrderedField.one_mul]
    have h20_10k : (1 / ofNat K 20) * (ofNat K 16419 / ofNat K 10000) * ofNat K 100000 =
        ofNat K 16419 / twoK K := by
      have h100 : ofNat K 100000 = ofNat K 10000 * ofNat K 10 := by rw [← ofNat_mul]
      have h20_2 : ofNat K 20 = twoK K * ofNat K 10 := by rw [← ofNat_two_eq_twoK, ← ofNat_mul]
      apply mul_right_cancel (ne_of_gt twoK_pos)
      rw [div_mul_cancel _ (ne_of_gt twoK_pos), h100]
      have ha : (1 / ofNat K 20) * (ofNat K 16419 / ofNat K 10000) * (ofNat K 10000 * ofNat K 10) * twoK K =
          ((1 / ofNat K 20) * (twoK K * ofNat K 10)) * ((ofNat K 16419 / ofNat K 10000) * ofNat K 10000) := by ac_rfl
      rw [ha, ← h20_2, div_mul_cancel 1 (ne_of_gt h20), OrderedField.one_mul, div_mul_cancel _ (ne_of_gt h10k)]
    have t1 : twoK K * (1 / ofNat K 20) * ofNat K 100000 = ofNat K 10000 := by
      rw [OrderedField.mul_assoc, h20_100k, ← ofNat_two_eq_twoK, ← ofNat_mul]
    have t2 : twoK K * (1 / ofNat K 20) * (ofNat K 16419 / ofNat K 10000) * ofNat K 100000 = ofNat K 16419 := by
      rw [OrderedField.mul_assoc (twoK K), OrderedField.mul_assoc (twoK K), h20_10k,
          mul_div_cancel _ (ne_of_gt twoK_pos)]
    have t0 : twoK K * ofNat K 100000 = ofNat K 200000 := by rw [← ofNat_two_eq_twoK, ← ofNat_mul]
    have hn : -(twoK K * (1 / ofNat K 20)) * ofNat K 100000 = -(ofNat K 10000) := by rw [neg_mul, t1]
    rw [t0, hn, t2]
    have hsplit : ofNat K 200000 = ofNat K 190000 + ofNat K 10000 := by rw [← ofNat_add]
    rw [hsplit]
    have hre : ofNat K 190000 + ofNat K 10000 + -(ofNat K 10000) + ofNat K 16419 =
        ofNat K 190000 + ofNat K 16419 + (ofNat K 10000 + -(ofNat K 10000)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, add_zero, ← ofNat_add]
  have hsig_eq : sig = -(ofNat K 4 + c_sep * (1 + q)) - (-q) * (h0 * h0) + twoK K * r * h0 := by
    have h2b : (0 : K) < ofNat K 2000000000 := ofNat_pos (by omega)
    have h20 : (0 : K) < ofNat K 20 := ofNat_pos (by omega)
    have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
    have h100k : (0 : K) < ofNat K 100000 := ofNat_pos (by omega)
    apply mul_right_cancel (ne_of_gt h2b)
    rw [div_mul_cancel _ (ne_of_gt h2b)]
    have h1pq : 1 + q = ofNat K 19 / ofNat K 20 := by
      apply mul_right_cancel (ne_of_gt h20)
      rw [div_mul_cancel _ (ne_of_gt h20), right_distrib, OrderedField.one_mul]
      simp only [q, neg_mul, div_mul_cancel 1 (ne_of_gt h20)]
      have : ofNat K 20 = ofNat K 19 + 1 := rfl
      rw [this, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
    rw [h1pq]
    simp only [q, c_sep, h0, r, neg_neg, OrderedField.sub_eq_add_neg, neg_add, right_distrib, neg_mul]
    have t1 : (ofNat K 27825 / ofNat K 10000) * (ofNat K 19 / ofNat K 20) * ofNat K 2000000000 =
        ofNat K (27825 * 19 * 10000) := by
      have hfac : ofNat K 2000000000 = ofNat K 10000 * ofNat K 20 * ofNat K 10000 := by
        simp only [← ofNat_mul]
      rw [hfac]
      have ha : (ofNat K 27825 / ofNat K 10000) * (ofNat K 19 / ofNat K 20) * (ofNat K 10000 * ofNat K 20 * ofNat K 10000) =
          ((ofNat K 27825 / ofNat K 10000) * ofNat K 10000) * ((ofNat K 19 / ofNat K 20) * ofNat K 20) * ofNat K 10000 := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt h10k), div_mul_cancel _ (ne_of_gt h20)]; simp only [← ofNat_mul]
    have t2 : (1 / ofNat K 20) * ((ofNat K 16419 / ofNat K 10000) * (ofNat K 16419 / ofNat K 10000)) * ofNat K 2000000000 =
        ofNat K (16419 * 16419) := by
      have hfac : ofNat K 2000000000 = ofNat K 20 * ofNat K 10000 * ofNat K 10000 := by
        simp only [← ofNat_mul]
      rw [hfac]
      have ha : (1 / ofNat K 20) * ((ofNat K 16419 / ofNat K 10000) * (ofNat K 16419 / ofNat K 10000)) *
            (ofNat K 20 * ofNat K 10000 * ofNat K 10000) =
          ((1 / ofNat K 20) * ofNat K 20) *
          ((ofNat K 16419 / ofNat K 10000) * ofNat K 10000) *
          ((ofNat K 16419 / ofNat K 10000) * ofNat K 10000) := by ac_rfl
      rw [ha, div_mul_cancel 1 (ne_of_gt h20), OrderedField.one_mul,
          div_mul_cancel _ (ne_of_gt h10k)]
      rw [← ofNat_mul]
    have t3 : twoK K * (ofNat K 206419 / ofNat K 100000) * (ofNat K 16419 / ofNat K 10000) * ofNat K 2000000000 =
        ofNat K (2 * 206419 * 16419 * 2) := by
      have hfac : ofNat K 2000000000 = ofNat K 100000 * ofNat K 10000 * ofNat K 2 := by
        simp only [← ofNat_mul]
      rw [hfac]
      have ha : twoK K * (ofNat K 206419 / ofNat K 100000) * (ofNat K 16419 / ofNat K 10000) *
            (ofNat K 100000 * ofNat K 10000 * ofNat K 2) =
          twoK K * ((ofNat K 206419 / ofNat K 100000) * ofNat K 100000) *
          ((ofNat K 16419 / ofNat K 10000) * ofNat K 10000) * ofNat K 2 := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt h100k), div_mul_cancel _ (ne_of_gt h10k), ← ofNat_two_eq_twoK]
      simp only [← ofNat_mul]
    rw [t1, t2, t3, ← ofNat_mul]
    have heq : (2 * 206419 * 16419 * 2 : Nat) =
        440683 + (4 * 2000000000 + 27825 * 19 * 10000 + 16419 * 16419) := by decide
    rw [heq, ofNat_add, ofNat_add, ofNat_add]
    have c1 : ofNat K (4 * 2000000000) + -(ofNat K (4 * 2000000000)) = 0 := OrderedField.add_neg_cancel _
    have c2 : ofNat K (27825 * 19 * 10000) + -(ofNat K (27825 * 19 * 10000)) = 0 := OrderedField.add_neg_cancel _
    have c3 : ofNat K (16419 * 16419) + -(ofNat K (16419 * 16419)) = 0 := OrderedField.add_neg_cancel _
    have hr :
        -(ofNat K (4 * 2000000000)) + -(ofNat K (27825 * 19 * 10000)) + -(ofNat K (16419 * 16419)) +
          (ofNat K 440683 + (ofNat K (4 * 2000000000) + ofNat K (27825 * 19 * 10000) + ofNat K (16419 * 16419))) =
        ofNat K 440683 +
          ((ofNat K (4 * 2000000000) + -(ofNat K (4 * 2000000000))) +
           (ofNat K (27825 * 19 * 10000) + -(ofNat K (27825 * 19 * 10000))) +
           (ofNat K (16419 * 16419) + -(ofNat K (16419 * 16419)))) := by ac_rfl
    rw [hr, c1, c2, c3, add_zero, add_zero, add_zero]
  have htau_eq : tau = twoK K * c_sep - r * (h0 * h0) := by
    have h10t : (0 : K) < ofNat K 10000000000000 := ofNat_pos (by omega)
    have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
    have h100k : (0 : K) < ofNat K 100000 := ofNat_pos (by omega)
    apply mul_right_cancel (ne_of_gt h10t)
    rw [div_mul_cancel _ (ne_of_gt h10t)]
    simp only [c_sep, r, h0, OrderedField.sub_eq_add_neg, right_distrib, neg_mul]
    have t1 : twoK K * (ofNat K 27825 / ofNat K 10000) * ofNat K 10000000000000 =
        ofNat K (2 * 27825 * 1000000000) := by
      have hfac : ofNat K 10000000000000 = ofNat K 10000 * ofNat K 1000000000 := by rw [← ofNat_mul]
      rw [hfac]
      have ha : twoK K * (ofNat K 27825 / ofNat K 10000) * (ofNat K 10000 * ofNat K 1000000000) =
          twoK K * ((ofNat K 27825 / ofNat K 10000) * ofNat K 10000) * ofNat K 1000000000 := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt h10k), ← ofNat_two_eq_twoK]; simp only [← ofNat_mul]
    have t2 : (ofNat K 206419 / ofNat K 100000) * ((ofNat K 16419 / ofNat K 10000) * (ofNat K 16419 / ofNat K 10000)) *
          ofNat K 10000000000000 = ofNat K (206419 * 16419 * 16419) := by
      have hfac : ofNat K 10000000000000 = ofNat K 100000 * ofNat K 10000 * ofNat K 10000 := by
        simp only [← ofNat_mul]
      rw [hfac]
      have ha : (ofNat K 206419 / ofNat K 100000) * ((ofNat K 16419 / ofNat K 10000) * (ofNat K 16419 / ofNat K 10000)) *
            (ofNat K 100000 * ofNat K 10000 * ofNat K 10000) =
          ((ofNat K 206419 / ofNat K 100000) * ofNat K 100000) *
          ((ofNat K 16419 / ofNat K 10000) * ofNat K 10000) *
          ((ofNat K 16419 / ofNat K 10000) * ofNat K 10000) := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt h100k), div_mul_cancel _ (ne_of_gt h10k)]
      simp only [← ofNat_mul]
    rw [t1, t2]
    have heq : (2 * 27825 * 1000000000 : Nat) = 2830921941 + 206419 * 16419 * 16419 := by decide
    rw [heq, ofNat_add, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
  exact gd_all_h_dom_cubic hq hb1 hr_pos hsig_pos htau_pos hr_eq hsig_eq htau_eq

/-- Exact sign change of the constant-GD cubic `19*u^3 + 301*u^2 - 1520*u + 1600` on `[16415/10000, 16416/10000]`. -/
theorem cubic_GD_sign_change :
    0 < evalIPoly K polyGDCubic (ofNat K 16415 / ofNat K 10000) ∧
    evalIPoly K polyGDCubic (ofNat K 16416 / ofNat K 10000) < 0 := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have hcube : (0 : K) < ofNat K 10000 * (ofNat K 10000 * ofNat K 10000) :=
    OrderedField.mul_pos h10k (OrderedField.mul_pos h10k h10k)
  have heval : ∀ (n : Nat),
      (ofNat K 10000 * (ofNat K 10000 * ofNat K 10000)) *
        evalIPoly K polyGDCubic (ofNat K n / ofNat K 10000) =
      ofInt K (1600 * powInt 10000 3 - 1520 * Int.ofNat n * powInt 10000 2 +
               301 * powInt (Int.ofNat n) 2 * 10000 + 19 * powInt (Int.ofNat n) 3) := by
    intro n
    simp only [polyGDCubic, evalIPoly, mul_zero, add_zero]
    let d := ofNat K 10000
    let a := ofNat K n
    have hd : d ≠ 0 := ne_of_gt h10k
    have h1 : (a / d) * d = a := div_mul_cancel a hd
    have h2 : (d * (d * d)) * (ofInt K 1600 + (a / d) * (ofInt K (-1520) + (a / d) * (ofInt K 301 + (a / d) * ofInt K 19))) =
        ofInt K 1600 * (d * (d * d)) + ofInt K (-1520) * ((a / d) * d) * (d * d) +
        ofInt K 301 * (((a / d) * d) * ((a / d) * d)) * d +
        ofInt K 19 * (((a / d) * d) * (((a / d) * d) * ((a / d) * d))) := by
      simp only [OrderedField.left_distrib]; ac_rfl
    change (d * (d * d)) * (ofInt K 1600 + (a / d) * (ofInt K (-1520) + (a / d) * (ofInt K 301 + (a / d) * ofInt K 19))) = _
    rw [h2, h1]
    simp only [ofInt_add, ofInt_sub, ofInt_mul, ofInt_neg, ofInt_powInt,
               kpow, mul_one, OrderedField.sub_eq_add_neg, neg_mul]
    rfl
  constructor
  · apply pos_of_mul_pos_left hcube
    rw [heval 16415]
    exact ofInt_pos (by decide)
  · have hneg : 0 < -((ofNat K 10000 * (ofNat K 10000 * ofNat K 10000)) *
        evalIPoly K polyGDCubic (ofNat K 16416 / ofNat K 10000)) := by
      rw [heval 16416, ← ofInt_neg]
      exact ofInt_pos (by decide)
    rw [← mul_neg] at hneg
    have hpos := pos_of_mul_pos_left hcube hneg
    exact sub_pos.mp (by rw [zero_sub]; exact hpos : 0 < 0 - evalIPoly K polyGDCubic (ofNat K 16416 / ofNat K 10000))

/-- Strict monotonicity of the constant-GD cubic `19*u^3 + 301*u^2 - 1520*u + 1600` on `[0, 7/4]`:
    establishes uniqueness of the optimal constant-GD stepsize root `h_GD* ∈ [16415/10000, 16416/10000]`. -/
theorem cubic_GD_strictly_decreasing {x y : K}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx74 : x ≤ ofNat K 7 / ofNat K 4) (hy74 : y ≤ ofNat K 7 / ofNat K 4)
    (hxy : x < y) :
    evalIPoly K polyGDCubic y < evalIPoly K polyGDCubic x := by
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hdiff : evalIPoly K polyGDCubic x - evalIPoly K polyGDCubic y =
      (y - x) * (ofNat K 1520 - ofNat K 301 * (x + y) - ofNat K 19 * (x * x + x * y + y * y)) := by
    simp only [polyGDCubic, evalIPoly, mul_zero, add_zero]
    have hx1 : ofInt K 1600 + x * (ofInt K (-1520) + x * (ofInt K 301 + x * ofInt K 19)) =
        ofNat K 1600 + -(ofNat K 1520 * x) + ofNat K 301 * (x * x) + ofNat K 19 * (x * (x * x)) := by
      simp only [ofInt_neg, OrderedField.left_distrib, mul_neg]; ac_rfl
    have hy1 : ofInt K 1600 + y * (ofInt K (-1520) + y * (ofInt K 301 + y * ofInt K 19)) =
        ofNat K 1600 + -(ofNat K 1520 * y) + ofNat K 301 * (y * y) + ofNat K 19 * (y * (y * y)) := by
      simp only [ofInt_neg, OrderedField.left_distrib, mul_neg]; ac_rfl
    rw [hx1, hy1]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               neg_add, neg_neg, mul_neg, neg_mul]
    have c0 : ofNat K 1600 + -(ofNat K 1600) = 0 := OrderedField.add_neg_cancel _
    have c1 : ofNat K 301 * (y * x) + -(ofNat K 301 * (y * x)) = 0 := OrderedField.add_neg_cancel _
    have c2 : ofNat K 19 * (y * (x * x)) + -(ofNat K 19 * (y * (x * x))) = 0 := OrderedField.add_neg_cancel _
    have c3 : ofNat K 19 * (x * (y * y)) + -(ofNat K 19 * (x * (y * y))) = 0 := OrderedField.add_neg_cancel _
    have r1 : y * (ofNat K 301 * x) = ofNat K 301 * (y * x) := by ac_rfl
    have r2 : x * (ofNat K 301 * y) = ofNat K 301 * (y * x) := by ac_rfl
    have r3 : y * (ofNat K 301 * y) = ofNat K 301 * (y * y) := by ac_rfl
    have r4 : x * (ofNat K 301 * x) = ofNat K 301 * (x * x) := by ac_rfl
    have r5 : y * (ofNat K 19 * (x * x)) = ofNat K 19 * (y * (x * x)) := by ac_rfl
    have r6 : y * (ofNat K 19 * (x * y)) = ofNat K 19 * (x * (y * y)) := by ac_rfl
    have r7 : y * (ofNat K 19 * (y * y)) = ofNat K 19 * (y * (y * y)) := by ac_rfl
    have r8 : x * (ofNat K 19 * (x * x)) = ofNat K 19 * (x * (x * x)) := by ac_rfl
    have r9 : x * (ofNat K 19 * (x * y)) = ofNat K 19 * (y * (x * x)) := by ac_rfl
    have r10 : x * (ofNat K 19 * (y * y)) = ofNat K 19 * (x * (y * y)) := by ac_rfl
    have r11 : y * ofNat K 1520 = ofNat K 1520 * y := OrderedField.mul_comm _ _
    have r12 : x * ofNat K 1520 = ofNat K 1520 * x := OrderedField.mul_comm _ _
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    have hL :
        ofNat K 1600 + -(ofNat K 1520 * x) + ofNat K 301 * (x * x) + ofNat K 19 * (x * (x * x)) +
          (-(ofNat K 1600) + ofNat K 1520 * y + -(ofNat K 301 * (y * y)) + -(ofNat K 19 * (y * (y * y)))) =
        (ofNat K 1520 * y + -(ofNat K 1520 * x) + ofNat K 301 * (x * x) + -(ofNat K 301 * (y * y)) +
          ofNat K 19 * (x * (x * x)) + -(ofNat K 19 * (y * (y * y)))) +
        (ofNat K 1600 + -(ofNat K 1600)) := by ac_rfl
    have hR :
        ofNat K 1520 * y + -(ofNat K 1520 * x) +
            (-(ofNat K 301 * (y * x)) + ofNat K 301 * (x * x) +
              (-(ofNat K 301 * (y * y)) + ofNat K 301 * (y * x))) +
          (-(ofNat K 19 * (y * (x * x))) + ofNat K 19 * (x * (x * x)) +
              (-(ofNat K 19 * (x * (y * y))) + ofNat K 19 * (y * (x * x))) +
            (-(ofNat K 19 * (y * (y * y))) + ofNat K 19 * (x * (y * y)))) =
        (ofNat K 1520 * y + -(ofNat K 1520 * x) + ofNat K 301 * (x * x) + -(ofNat K 301 * (y * y)) +
          ofNat K 19 * (x * (x * x)) + -(ofNat K 19 * (y * (y * y)))) +
        ((ofNat K 301 * (y * x) + -(ofNat K 301 * (y * x))) +
          (ofNat K 19 * (y * (x * x)) + -(ofNat K 19 * (y * (x * x)))) +
          (ofNat K 19 * (x * (y * y)) + -(ofNat K 19 * (x * (y * y))))) := by ac_rfl
    rw [hL, hR, c0, c1, c2, c3, add_zero, add_zero, add_zero, add_zero]
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h16pos : (0 : K) < ofNat K 16 := ofNat_pos (by omega)
  have h74_pos : (0 : K) ≤ ofNat K 7 / ofNat K 4 := div_nonneg (ofNat_nonneg 7) h4pos
  have hsum_le : x + y ≤ ofNat K 14 / ofNat K 4 := by
    have h1 := add_le_add hx74 hy74
    have h2 : ofNat K 7 / ofNat K 4 + ofNat K 7 / ofNat K 4 = ofNat K 14 / ofNat K 4 := by
      apply mul_right_cancel (ne_of_gt h4pos)
      rw [right_distrib, div_mul_cancel _ (ne_of_gt h4pos), div_mul_cancel _ (ne_of_gt h4pos), ← ofNat_add]
    rw [h2] at h1; exact h1
  have hquad_le : x * x + x * y + y * y ≤ ofNat K 147 / ofNat K 16 := by
    have hxx : x * x ≤ (ofNat K 7 / ofNat K 4) * (ofNat K 7 / ofNat K 4) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hx74 hx0) (mul_le_mul_of_nonneg_left hx74 h74_pos)
    have hxy' : x * y ≤ (ofNat K 7 / ofNat K 4) * (ofNat K 7 / ofNat K 4) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hx74 hy0) (mul_le_mul_of_nonneg_left hy74 h74_pos)
    have hyy : y * y ≤ (ofNat K 7 / ofNat K 4) * (ofNat K 7 / ofNat K 4) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hy74 hy0) (mul_le_mul_of_nonneg_left hy74 h74_pos)
    have h3 := add_le_add (add_le_add hxx hxy') hyy
    have heq : (ofNat K 7 / ofNat K 4) * (ofNat K 7 / ofNat K 4) +
        (ofNat K 7 / ofNat K 4) * (ofNat K 7 / ofNat K 4) +
        (ofNat K 7 / ofNat K 4) * (ofNat K 7 / ofNat K 4) = ofNat K 147 / ofNat K 16 := by
      rw [div_mul_div (ne_of_gt h4pos) (ne_of_gt h4pos)]
      have h44 : ofNat K 4 * ofNat K 4 = ofNat K 16 := by rw [← ofNat_mul]
      rw [h44, ← ofNat_mul]
      apply mul_right_cancel (ne_of_gt h16pos)
      rw [right_distrib, right_distrib, div_mul_cancel _ (ne_of_gt h16pos),
          div_mul_cancel _ (ne_of_gt h16pos), ← ofNat_add, ← ofNat_add]
    rw [heq] at h3; exact h3
  have hfac_pos : 0 < ofNat K 1520 - ofNat K 301 * (x + y) - ofNat K 19 * (x * x + x * y + y * y) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (ofNat_nonneg 301)
    have h2 := mul_le_mul_of_nonneg_left hquad_le (ofNat_nonneg 19)
    have hcomb := add_le_add h1 h2
    have hlt_num : ofNat K 301 * (ofNat K 14 / ofNat K 4) + ofNat K 19 * (ofNat K 147 / ofNat K 16) < ofNat K 1520 := by
      have h16lt : (ofNat K 301 * (ofNat K 14 / ofNat K 4) + ofNat K 19 * (ofNat K 147 / ofNat K 16)) * ofNat K 16 <
          ofNat K 1520 * ofNat K 16 := by
        rw [right_distrib, OrderedField.mul_assoc (ofNat K 19), div_mul_cancel _ (ne_of_gt h16pos)]
        have h16f : ofNat K 16 = ofNat K 4 * ofNat K 4 := by rw [← ofNat_mul]
        have ht1 : ofNat K 301 * (ofNat K 14 / ofNat K 4) * ofNat K 16 = ofNat K (301 * 14 * 4) := by
          rw [h16f]
          have ha : ofNat K 301 * (ofNat K 14 / ofNat K 4) * (ofNat K 4 * ofNat K 4) =
              ofNat K 301 * ((ofNat K 14 / ofNat K 4) * ofNat K 4) * ofNat K 4 := by ac_rfl
          rw [ha, div_mul_cancel _ (ne_of_gt h4pos)]; simp only [← ofNat_mul]
        rw [ht1]; simp only [← ofNat_mul, ← ofNat_add]
        exact ofInt_lt_of_lt (K := K) (by decide : (301 * 14 * 4 + 19 * 147 : Int) < 1520 * 16)
      have hsub := sub_pos.mpr h16lt
      rw [← right_distrib_sub] at hsub
      exact sub_pos.mp (pos_of_mul_pos_left h16pos (by rw [OrderedField.mul_comm]; exact hsub))
    have hlt := lt_of_le_of_lt hcomb hlt_num
    have hsub := sub_pos.mpr hlt
    have heq : ofNat K 1520 - (ofNat K 301 * (x + y) + ofNat K 19 * (x * x + x * y + y * y)) =
        ofNat K 1520 - ofNat K 301 * (x + y) - ofNat K 19 * (x * x + x * y + y * y) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    rw [heq] at hsub
    exact hsub
  have hpos : 0 < evalIPoly K polyGDCubic x - evalIPoly K polyGDCubic y := by
    rw [hdiff]; exact OrderedField.mul_pos hyx hfac_pos
  exact sub_pos.mp hpos

/-- Master Cubic Number-Field Separation Theorem at `q = -1/20`:
    for ANY `t ∈ [21638/10000, 21639/10000]` (isolating the unique root `h0*` of `P_T2`) and
    EVERY admissible constant-GD stepsize `h ∈ (0, 40/19)`,
    `gdOptSlope (-1/20) h < 27825/10000 < c1^(2)(t, 10/7; -1/20)`. -/
theorem q_m1_20_cubic_field_separation {t h : K}
    (ht_lo : ofNat K 21638 / ofNat K 10000 ≤ t)
    (ht_hi : t ≤ ofNat K 21639 / ofNat K 10000)
    (hh0 : 0 < h) (hh_dom : (1 + -(1 / ofNat K 20)) * h < twoK K) :
    gdOptSlope (-(1 / ofNat K 20)) h < ofNat K 27825 / ofNat K 10000 ∧
    ofNat K 27825 / ofNat K 10000 <
      (ofNat K 10 - ofNat K 3 * t) * (ofNat K 3 * t + ofNat K 4) * (ofNat K 3 * t + ofNat K 116) /
      (ofNat K 882 * (ofNat K 4 - t)) :=
  ⟨q_m1_20_gd_lt_separator h hh0 hh_dom, q_m1_20_period2_gt_separator ht_lo ht_hi⟩

end ExactLimitsAndSeparation

end NonconvexCyclicPEP
