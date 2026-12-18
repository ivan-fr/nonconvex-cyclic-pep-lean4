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
def p1 : List Mono3 := poly3Const 1
def p2 : List Mono3 := poly3Const 2
def pOneMinusQ : List Mono3 := poly3Sub p1 poly3Q
def pOnePlusQ : List Mono3 := poly3Add p1 poly3Q
def pDenH1 : List Mono3 := poly3Sub (poly3Mul pOnePlusQ poly3H1) p2 -- (1+q)*h1 - 2
def pD : List Mono3 :=
  poly3Add
    (poly3Add
      (poly3Sub
        (poly3Mul (poly3Mul poly3Q (poly3Sub poly3Q p1)) (poly3Mul poly3H0 poly3H1))
        (poly3Mul pOnePlusQ poly3H0))
      (poly3Mul pOneMinusQ poly3H1))
    p2

-- Scaled multipliers: L_ij = den_H1 * D * lam_ij (so ALL denominators cleared cleanly!)
def pL01 : List Mono3 :=
  poly3Mul pDenH1 (poly3Mul poly3H1 (poly3Mul (poly3Sub poly3Q p1) (poly3Sub (poly3Mul poly3Q poly3H0) p1)))
def pL02 : List Mono3 :=
  poly3Mul pDenH1 (poly3Neg (poly3Sub (poly3Mul poly3Q poly3H0) p1))
def pL21 : List Mono3 :=
  poly3Neg (poly3Mul poly3H1 (poly3Mul (poly3Sub poly3Q p1)
    (poly3Sub (poly3Sub (poly3Mul poly3Q (poly3Mul poly3H0 poly3H1)) (poly3Mul poly3Q poly3H0)) poly3H1)))
def pL20 : List Mono3 := poly3Sub (poly3Add pL01 pL02) (poly3Mul pDenH1 pD)
def pL12 : List Mono3 := poly3Add pL01 pL21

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

/-- Pure-kernel proof: exact 5-multiplier `f`-flow balance `L01 + L02 - L20 = den_H1 * D`,
    `L12 - L01 - L21 = 0`, `L20 + L21 - L02 - L12 = -den_H1 * D`! -/
theorem period2_f_flow_balance :
    poly3Sub (poly3Sub (poly3Add pL01 pL02) pL20) (poly3Mul pDenH1 pD) = [] ∧
    poly3Sub (poly3Sub pL12 pL01) pL21 = [] ∧
    poly3Add (poly3Sub (poly3Add pL20 pL21) (poly3Add pL02 pL12)) (poly3Mul pDenH1 pD) = [] := by
  decide

/-- Closed-form period-2 shifted potential `p(q, h0, h1) := -M_{00}(q, h0, h1)` (scaled by `2*(1-q)*den_H1*D`). -/
def period2P {K : Type u} [OrderedField K] (q h0 h1 : K) : K :=
  -(evalPoly3 q h0 h1 (scaledM 0 0)) /
    (twoK K * (1 - q) * ((1 + q) * h1 - twoK K) * period2D q h0 h1)

/-- Closed-form 5 multipliers of the rank-0 period-2 Lyapunov certificate. -/
def period2Lam01 {K : Type u} [OrderedField K] (q h0 h1 : K) : K :=
  evalPoly3 q h0 h1 pL01 / (((1 + q) * h1 - twoK K) * period2D q h0 h1)
def period2Lam02 {K : Type u} [OrderedField K] (q h0 h1 : K) : K :=
  evalPoly3 q h0 h1 pL02 / (((1 + q) * h1 - twoK K) * period2D q h0 h1)
def period2Lam12 {K : Type u} [OrderedField K] (q h0 h1 : K) : K :=
  evalPoly3 q h0 h1 pL12 / (((1 + q) * h1 - twoK K) * period2D q h0 h1)
def period2Lam20 {K : Type u} [OrderedField K] (q h0 h1 : K) : K :=
  evalPoly3 q h0 h1 pL20 / (((1 + q) * h1 - twoK K) * period2D q h0 h1)
def period2Lam21 {K : Type u} [OrderedField K] (q h0 h1 : K) : K :=
  evalPoly3 q h0 h1 pL21 / (((1 + q) * h1 - twoK K) * period2D q h0 h1)

/-- Helper evaluating the building blocks `p1`, `p2`, `poly3Q`, `poly3H0`, `poly3H1`. -/
theorem evalPoly3_p1 {K : Type u} [OrderedField K] (q h0 h1 : K) :
    evalPoly3 q h0 h1 p1 = 1 := by
  show evalMono3 q h0 h1 ⟨1, 0, 0, 0⟩ + 0 = 1
  simp only [evalMono3, kpow, ofInt_one, mul_one, add_zero]

theorem evalPoly3_p2 {K : Type u} [OrderedField K] (q h0 h1 : K) :
    evalPoly3 q h0 h1 p2 = twoK K := by
  show evalMono3 q h0 h1 ⟨2, 0, 0, 0⟩ + 0 = twoK K
  simp only [evalMono3, kpow, mul_one, add_zero]; exact ofNat_two_eq_twoK

theorem evalPoly3_Q {K : Type u} [OrderedField K] (q h0 h1 : K) :
    evalPoly3 q h0 h1 poly3Q = q := by
  show evalMono3 q h0 h1 ⟨1, 1, 0, 0⟩ + 0 = q
  simp only [evalMono3, kpow, ofInt_one, OrderedField.one_mul, mul_one, add_zero]

theorem evalPoly3_H0 {K : Type u} [OrderedField K] (q h0 h1 : K) :
    evalPoly3 q h0 h1 poly3H0 = h0 := by
  show evalMono3 q h0 h1 ⟨1, 0, 1, 0⟩ + 0 = h0
  simp only [evalMono3, kpow, ofInt_one, OrderedField.one_mul, mul_one, add_zero]

theorem evalPoly3_H1 {K : Type u} [OrderedField K] (q h0 h1 : K) :
    evalPoly3 q h0 h1 poly3H1 = h1 := by
  show evalMono3 q h0 h1 ⟨1, 0, 0, 1⟩ + 0 = h1
  simp only [evalMono3, kpow, ofInt_one, OrderedField.one_mul, mul_one, add_zero]

private theorem evalPoly3_p4 {K : Type u} [OrderedField K] (q h0 h1 : K) :
    evalPoly3 q h0 h1 (poly3Const 4) = ofNat K 4 := by
  show evalMono3 q h0 h1 ⟨4, 0, 0, 0⟩ + 0 = ofNat K 4
  simp only [evalMono3, kpow, mul_one, add_zero]; rfl

/-- Helper connecting `evalPoly3` of `scaledA i j` to the exact `(q, 1)`-smooth interpolation
    quadratic form on a 2-step GD trajectory `x1 = x0 - h0 • g0`, `x2 = x1 - h1 • g1`! -/
private theorem evalPoly3_interpQuad_pair {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q h0 h1 : K} (hq1 : 1 - q ≠ 0)
    {x0 x1 x2 g0 g1 g2 : E}
    (hx1 : x1 = x0 - InnerSpace.smul h0 g0)
    (hx2 : x2 = x1 - InnerSpace.smul h1 g1)
    (i j : Nat) (hi : i < 3) (hj : j < 3) :
    let X : Nat → E := fun k => if k == 0 then x0 else if k == 1 then x1 else x2
    let G : Nat → E := fun k => if k == 0 then g0 else if k == 1 then g1 else g2
    twoK K * (1 - q) * interpQuad q (X i) (X j) (G i) (G j) =
      evalPoly3 q h0 h1 (scaledA i j 0 0) * nsq g0 +
      twoK K * evalPoly3 q h0 h1 (scaledA i j 0 1) * InnerSpace.ip g0 g1 +
      twoK K * evalPoly3 q h0 h1 (scaledA i j 0 2) * InnerSpace.ip g0 g2 +
      evalPoly3 q h0 h1 (scaledA i j 1 1) * nsq g1 +
      twoK K * evalPoly3 q h0 h1 (scaledA i j 1 2) * InnerSpace.ip g1 g2 +
      evalPoly3 q h0 h1 (scaledA i j 2 2) * nsq g2 := by
  intro X G
  have h2q_ne : twoK K * (1 - q) ≠ 0 := mul_ne_zero (ne_of_gt twoK_pos) hq1
  -- Bilinear form helper for two vectors u = u0•g0 + u1•g1 + u2•g2, v = v0•g0 + v1•g1 + v2•g2:
  have hbilin : ∀ (u0 u1 u2 v0 v1 v2 : K) (u v : E),
      (∀ w : E, InnerSpace.ip u w = u0 * InnerSpace.ip g0 w + u1 * InnerSpace.ip g1 w + u2 * InnerSpace.ip g2 w) →
      (∀ w : E, InnerSpace.ip v w = v0 * InnerSpace.ip g0 w + v1 * InnerSpace.ip g1 w + v2 * InnerSpace.ip g2 w) →
      twoK K * InnerSpace.ip u v =
        (u0 * v0 + v0 * u0) * nsq g0 +
        twoK K * (u0 * v1 + v0 * u1) * InnerSpace.ip g0 g1 +
        twoK K * (u0 * v2 + v0 * u2) * InnerSpace.ip g0 g2 +
        (u1 * v1 + v1 * u1) * nsq g1 +
        twoK K * (u1 * v2 + v1 * u2) * InnerSpace.ip g1 g2 +
        (u2 * v2 + v2 * u2) * nsq g2 := by
    intro u0 u1 u2 v0 v1 v2 u v hu hv
    have hv_r : ∀ w : E, InnerSpace.ip w v = v0 * InnerSpace.ip w g0 + v1 * InnerSpace.ip w g1 + v2 * InnerSpace.ip w g2 := by
      intro w
      rw [InnerSpace.ip_comm w v, hv w, InnerSpace.ip_comm g0 w, InnerSpace.ip_comm g1 w, InnerSpace.ip_comm g2 w]
    rw [hu v, hv_r g0, hv_r g1, hv_r g2]
    unfold nsq
    rw [InnerSpace.ip_comm g1 g0, InnerSpace.ip_comm g2 g0, InnerSpace.ip_comm g2 g1]
    have h2 : ∀ a : K, twoK K * a = a + a := fun a => by unfold twoK; rw [right_distrib, OrderedField.one_mul]
    simp only [OrderedField.left_distrib, right_distrib, h2]; ac_rfl
  have hsq_lin : ∀ (u0 u1 u2 : K) (u : E),
      (∀ w : E, InnerSpace.ip u w = u0 * InnerSpace.ip g0 w + u1 * InnerSpace.ip g1 w + u2 * InnerSpace.ip g2 w) →
      nsq u =
        (u0 * u0) * nsq g0 +
        twoK K * (u0 * u1) * InnerSpace.ip g0 g1 +
        twoK K * (u0 * u2) * InnerSpace.ip g0 g2 +
        (u1 * u1) * nsq g1 +
        twoK K * (u1 * u2) * InnerSpace.ip g1 g2 +
        (u2 * u2) * nsq g2 := by
    intro u0 u1 u2 u hu
    have hu_r : ∀ w : E, InnerSpace.ip w u = u0 * InnerSpace.ip w g0 + u1 * InnerSpace.ip w g1 + u2 * InnerSpace.ip w g2 := by
      intro w; rw [InnerSpace.ip_comm w u, hu w, InnerSpace.ip_comm g0 w, InnerSpace.ip_comm g1 w, InnerSpace.ip_comm g2 w]
    unfold nsq; rw [hu u, hu_r g0, hu_r g1, hu_r g2]
    rw [InnerSpace.ip_comm g1 g0, InnerSpace.ip_comm g2 g0, InnerSpace.ip_comm g2 g1]
    have h2 : ∀ a : K, twoK K * a = a + a := fun a => by unfold twoK; rw [right_distrib, OrderedField.one_mul]
    simp only [OrderedField.left_distrib, right_distrib, h2]; ac_rfl
  -- Show X k - x0 = ∑ (vecX k r) • g_r and G k = ∑ (vecG k r) • g_r:
  have hX_rep : ∀ k < 3, ∀ w : E,
      InnerSpace.ip (X k - x0) w =
        evalPoly3 q h0 h1 (vecX k 0) * InnerSpace.ip g0 w +
        evalPoly3 q h0 h1 (vecX k 1) * InnerSpace.ip g1 w +
        evalPoly3 q h0 h1 (vecX k 2) * InnerSpace.ip g2 w := by
    intro k hk w
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · change InnerSpace.ip (x0 - x0) w = evalPoly3 q h0 h1 [] * InnerSpace.ip g0 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g1 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g2 w
      simp only [evalPoly3, zero_mul, add_zero, ip_sub_left, sub_self]
    · change InnerSpace.ip (x1 - x0) w = evalPoly3 q h0 h1 (poly3Neg poly3H0) * InnerSpace.ip g0 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g1 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g2 w
      rw [hx1, ip_sub_left, ip_sub_left, InnerSpace.ip_smul_left, evalPoly3_neg, evalPoly3_H0]
      simp only [evalPoly3, zero_mul, add_zero, neg_mul, OrderedField.sub_eq_add_neg]
      have hc : InnerSpace.ip x0 w + -(InnerSpace.ip x0 w) = 0 := OrderedField.add_neg_cancel _
      have hr : InnerSpace.ip x0 w + -(h0 * InnerSpace.ip g0 w) + -(InnerSpace.ip x0 w) =
          -(h0 * InnerSpace.ip g0 w) + (InnerSpace.ip x0 w + -(InnerSpace.ip x0 w)) := by ac_rfl
      rw [hr, hc, add_zero]
    · change InnerSpace.ip (x2 - x0) w = evalPoly3 q h0 h1 (poly3Neg poly3H0) * InnerSpace.ip g0 w + evalPoly3 q h0 h1 (poly3Neg poly3H1) * InnerSpace.ip g1 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g2 w
      rw [hx2, hx1, ip_sub_left, ip_sub_left, ip_sub_left, InnerSpace.ip_smul_left, InnerSpace.ip_smul_left,
          evalPoly3_neg, evalPoly3_neg, evalPoly3_H0, evalPoly3_H1]
      simp only [evalPoly3, zero_mul, add_zero, neg_mul, OrderedField.sub_eq_add_neg]
      have hc : InnerSpace.ip x0 w + -(InnerSpace.ip x0 w) = 0 := OrderedField.add_neg_cancel _
      have hr : InnerSpace.ip x0 w + -(h0 * InnerSpace.ip g0 w) + -(h1 * InnerSpace.ip g1 w) + -(InnerSpace.ip x0 w) =
          -(h0 * InnerSpace.ip g0 w) + -(h1 * InnerSpace.ip g1 w) + (InnerSpace.ip x0 w + -(InnerSpace.ip x0 w)) := by ac_rfl
      rw [hr, hc, add_zero]
  have hG_rep : ∀ k < 3, ∀ w : E,
      InnerSpace.ip (G k) w =
        evalPoly3 q h0 h1 (vecG k 0) * InnerSpace.ip g0 w +
        evalPoly3 q h0 h1 (vecG k 1) * InnerSpace.ip g1 w +
        evalPoly3 q h0 h1 (vecG k 2) * InnerSpace.ip g2 w := by
    intro k hk w
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · change InnerSpace.ip g0 w = evalPoly3 q h0 h1 p1 * InnerSpace.ip g0 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g1 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g2 w
      simp only [evalPoly3, evalPoly3_p1, OrderedField.one_mul, zero_mul, add_zero]
    · change InnerSpace.ip g1 w = evalPoly3 q h0 h1 [] * InnerSpace.ip g0 w + evalPoly3 q h0 h1 p1 * InnerSpace.ip g1 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g2 w
      simp only [evalPoly3, evalPoly3_p1, OrderedField.one_mul, zero_mul, add_zero, OrderedField.zero_add]
    · change InnerSpace.ip g2 w = evalPoly3 q h0 h1 [] * InnerSpace.ip g0 w + evalPoly3 q h0 h1 [] * InnerSpace.ip g1 w + evalPoly3 q h0 h1 p1 * InnerSpace.ip g2 w
      simp only [evalPoly3, evalPoly3_p1, OrderedField.one_mul, zero_mul, add_zero, OrderedField.zero_add]
  -- Deduce representations for dx = X i - X j, dg = G i - G j, gj = G j:
  let dx : Nat → K := fun r => evalPoly3 q h0 h1 (poly3Sub (vecX i r) (vecX j r))
  let dg : Nat → K := fun r => evalPoly3 q h0 h1 (poly3Sub (vecG i r) (vecG j r))
  let gj : Nat → K := fun r => evalPoly3 q h0 h1 (vecG j r)
  have hdx_rep : ∀ w : E, InnerSpace.ip (X i - X j) w =
      dx 0 * InnerSpace.ip g0 w + dx 1 * InnerSpace.ip g1 w + dx 2 * InnerSpace.ip g2 w := by
    intro w
    have hdiff : InnerSpace.ip (X i - X j) w = InnerSpace.ip (X i - x0) w - InnerSpace.ip (X j - x0) w := by
      simp only [ip_sub_left, OrderedField.sub_eq_add_neg, neg_add, neg_neg]
      have hc : -(InnerSpace.ip x0 w) + InnerSpace.ip x0 w = 0 := neg_add_cancel _
      have hr : InnerSpace.ip (X i) w + -(InnerSpace.ip x0 w) + (-(InnerSpace.ip (X j) w) + InnerSpace.ip x0 w) =
          InnerSpace.ip (X i) w + -(InnerSpace.ip (X j) w) + (-(InnerSpace.ip x0 w) + InnerSpace.ip x0 w) := by ac_rfl
      rw [hr, hc, add_zero]
    rw [hdiff, hX_rep i hi w, hX_rep j hj w]
    simp only [dx, evalPoly3_sub, OrderedField.sub_eq_add_neg, right_distrib, neg_mul, neg_add]; ac_rfl
  have hdg_rep : ∀ w : E, InnerSpace.ip (G i - G j) w =
      dg 0 * InnerSpace.ip g0 w + dg 1 * InnerSpace.ip g1 w + dg 2 * InnerSpace.ip g2 w := by
    intro w
    rw [ip_sub_left, hG_rep i hi w, hG_rep j hj w]
    simp only [dg, evalPoly3_sub, OrderedField.sub_eq_add_neg, right_distrib, neg_mul, neg_add]; ac_rfl
  have hgj_rep : ∀ w : E, InnerSpace.ip (G j) w =
      gj 0 * InnerSpace.ip g0 w + gj 1 * InnerSpace.ip g1 w + gj 2 * InnerSpace.ip g2 w :=
    hG_rep j hj
  -- Expand 2*(1-q)*interpQuad without distributing 1-q prematurely:
  have hbase : twoK K * (1 - q) * interpQuad q (X i) (X j) (G i) (G j) =
      -(1 - q) * (twoK K * InnerSpace.ip (G j) (X i - X j)) - nsq (G i - G j) -
      q * nsq (X i - X j) + q * (twoK K * InnerSpace.ip (G i - G j) (X i - X j)) := by
    unfold interpQuad
    have t1 : twoK K * (1 - q) * -(InnerSpace.ip (G j) (X i - X j)) =
        -(1 - q) * (twoK K * InnerSpace.ip (G j) (X i - X j)) := by
      rw [mul_neg, neg_mul]; ac_rfl
    have t2 : twoK K * (1 - q) * (1 / (twoK K * (1 - q)) * nsq (G i - G j)) = nsq (G i - G j) := by
      rw [← OrderedField.mul_assoc, mul_div_cancel 1 h2q_ne, OrderedField.one_mul]
    have t3 : twoK K * (1 - q) * (q / (twoK K * (1 - q)) * nsq (X i - X j)) = q * nsq (X i - X j) := by
      rw [← OrderedField.mul_assoc, mul_div_cancel q h2q_ne]
    have t4 : twoK K * (1 - q) * (q / (1 - q) * InnerSpace.ip (G i - G j) (X i - X j)) =
        q * (twoK K * InnerSpace.ip (G i - G j) (X i - X j)) := by
      have ha : twoK K * (1 - q) * (q / (1 - q) * InnerSpace.ip (G i - G j) (X i - X j)) =
          twoK K * ((1 - q) * (q / (1 - q))) * InnerSpace.ip (G i - G j) (X i - X j) := by ac_rfl
      rw [ha, mul_div_cancel q hq1]; ac_rfl
    rw [OrderedField.left_distrib, left_distrib_sub, left_distrib_sub, t1, t2, t3, t4]
  -- Evaluate scaledA i j r c symbolically:
  have hA_ev : ∀ r c : Nat,
      evalPoly3 q h0 h1 (scaledA i j r c) =
        -(1 - q) * (gj r * dx c + dx r * gj c) - dg r * dg c -
        q * (dx r * dx c) + q * (dg r * dx c + dx r * dg c) := by
    intro r c
    unfold scaledA pOneMinusQ
    simp only [evalPoly3_add, evalPoly3_neg, evalPoly3_mul, dx, dg, gj,
               evalPoly3_sub, evalPoly3_p1, evalPoly3_Q, OrderedField.sub_eq_add_neg, neg_mul]
  rw [hbase,
      hbilin (gj 0) (gj 1) (gj 2) (dx 0) (dx 1) (dx 2) (G j) (X i - X j) hgj_rep hdx_rep,
      hsq_lin (dg 0) (dg 1) (dg 2) (G i - G j) hdg_rep,
      hsq_lin (dx 0) (dx 1) (dx 2) (X i - X j) hdx_rep,
      hbilin (dg 0) (dg 1) (dg 2) (dx 0) (dx 1) (dx 2) (G i - G j) (X i - X j) hdg_rep hdx_rep,
      hA_ev 0 0, hA_ev 0 1, hA_ev 0 2, hA_ev 1 1, hA_ev 1 2, hA_ev 2 2]
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
  ac_rfl

/-- **End-to-End Period-2 Cyclic GD Single-Block Trajectory Drop**:
    On ANY `[OrderedField K]` and `[InnerSpace K E]`, given ANY 2-step GD trajectory
    `x1 = x0 - h0 • g0`, `x2 = x1 - h1 • g1` satisfying `SmoothHypoconvexInterp q f g`
    with positive denominators `2 - (1+q)h1 > 0`, `D > 0`, nonnegative multipliers
    `lam_ij ≥ 0`, and `S11 ≥ 0`, the shifted potential `V(x) = f(x) + p * ‖g(x)‖²` satisfies:
    `period2C1 q h0 h1 * ‖g2‖² ≤ (f x0 - f x2) + period2P q h0 h1 * (‖g0‖² - ‖g2‖²)`. -/
theorem period2_trajectory_block_drop {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q h0 h1 : K} {f : E → K} {g : E → E} {x0 x1 x2 : E}
    (hq1 : 0 < 1 - q)
    (hden_h1 : 0 < twoK K - (1 + q) * h1)
    (hD : 0 < period2D q h0 h1)
    (hl01 : 0 ≤ period2Lam01 q h0 h1)
    (hl02 : 0 ≤ period2Lam02 q h0 h1)
    (hl12 : 0 ≤ period2Lam12 q h0 h1)
    (hl20 : 0 ≤ period2Lam20 q h0 h1)
    (hl21 : 0 ≤ period2Lam21 q h0 h1)
    (hS11 : 0 ≤ period2S11 q h0 h1)
    (hx1 : x1 = x0 - InnerSpace.smul h0 (g x0))
    (hx2 : x2 = x1 - InnerSpace.smul h1 (g x1))
    (hQ01 : SmoothHypoconvexInterp q f g x0 x1)
    (hQ02 : SmoothHypoconvexInterp q f g x0 x2)
    (hQ12 : SmoothHypoconvexInterp q f g x1 x2)
    (hQ20 : SmoothHypoconvexInterp q f g x2 x0)
    (hQ21 : SmoothHypoconvexInterp q f g x2 x1) :
    period2C1 q h0 h1 * nsq (g x2) ≤
      (f x0 - f x2) + period2P q h0 h1 * (nsq (g x0) - nsq (g x2)) := by
  let denH1 : K := (1 + q) * h1 - twoK K
  have hdenH1_neg : denH1 < 0 := by
    have heq : denH1 = -(twoK K - (1 + q) * h1) := by
      simp only [denH1, OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [heq]
    have h := sub_pos.mp (by rw [zero_sub, neg_neg]; exact hden_h1 : 0 < 0 - -(twoK K - (1 + q) * h1))
    exact h
  have hdenH1_ne : denH1 ≠ 0 := ne_of_lt hdenH1_neg
  have hD_ne : period2D q h0 h1 ≠ 0 := ne_of_gt hD
  have hDen_ne : denH1 * period2D q h0 h1 ≠ 0 := mul_ne_zero hdenH1_ne hD_ne
  have hFull_ne : twoK K * (1 - q) * denH1 * period2D q h0 h1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt twoK_pos) (ne_of_gt hq1)) hdenH1_ne) hD_ne
  -- Nonnegative combination ∑ lam_ij * Q_ij + S11 * ‖g1‖² ≥ 0:
  have hsum_nn :
      0 ≤ period2Lam01 q h0 h1 * (f x0 - f x1 + interpQuad q x0 x1 (g x0) (g x1)) +
          period2Lam02 q h0 h1 * (f x0 - f x2 + interpQuad q x0 x2 (g x0) (g x2)) +
          period2Lam12 q h0 h1 * (f x1 - f x2 + interpQuad q x1 x2 (g x1) (g x2)) +
          period2Lam20 q h0 h1 * (f x2 - f x0 + interpQuad q x2 x0 (g x2) (g x0)) +
          period2Lam21 q h0 h1 * (f x2 - f x1 + interpQuad q x2 x1 (g x2) (g x1)) +
          period2S11 q h0 h1 * nsq (g x1) :=
    add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg
            (add_nonneg (OrderedField.mul_nonneg hl01 hQ01) (OrderedField.mul_nonneg hl02 hQ02))
            (OrderedField.mul_nonneg hl12 hQ12))
          (OrderedField.mul_nonneg hl20 hQ20))
        (OrderedField.mul_nonneg hl21 hQ21))
      (OrderedField.mul_nonneg hS11 (nsq_nonneg (g x1)))
  -- Prove exact identity: (f x0 - f x2) + p*(‖g0‖² - ‖g2‖²) - c1*‖g2‖² == RHS of hsum_nn!
  -- First, f-flow balance from `period2_f_flow_balance`:
  have hfb := period2_f_flow_balance
  have hdenH1_ev : evalPoly3 q h0 h1 pDenH1 = denH1 := by
    unfold pDenH1 pOnePlusQ denH1
    rw [evalPoly3_sub, evalPoly3_mul, evalPoly3_add, evalPoly3_p1, evalPoly3_Q, evalPoly3_H1, evalPoly3_p2]
  have hD_ev : evalPoly3 q h0 h1 pD = period2D q h0 h1 := by
    unfold pD pOnePlusQ pOneMinusQ period2D
    rw [evalPoly3_add, evalPoly3_add, evalPoly3_sub, evalPoly3_mul, evalPoly3_mul, evalPoly3_sub,
        evalPoly3_mul, evalPoly3_mul, evalPoly3_add, evalPoly3_mul, evalPoly3_sub,
        evalPoly3_p1, evalPoly3_p2, evalPoly3_Q, evalPoly3_H0, evalPoly3_H1]
    ac_rfl
  have hf_bal1 : period2Lam01 q h0 h1 + period2Lam02 q h0 h1 - period2Lam20 q h0 h1 = 1 := by
    unfold period2Lam01 period2Lam02 period2Lam20
    apply mul_right_cancel hDen_ne
    rw [right_distrib_sub, right_distrib, div_mul_cancel _ hDen_ne, div_mul_cancel _ hDen_ne,
        div_mul_cancel _ hDen_ne, OrderedField.one_mul]
    have hz := evalPoly3_zero_eq hfb.1 q h0 h1
    rw [evalPoly3_sub, evalPoly3_sub, evalPoly3_add, evalPoly3_mul, hdenH1_ev, hD_ev] at hz
    have := congrArg (fun t => t + denH1 * period2D q h0 h1) hz
    rw [sub_add_cancel, OrderedField.zero_add] at this
    exact this
  have hf_bal2 : period2Lam12 q h0 h1 - period2Lam01 q h0 h1 - period2Lam21 q h0 h1 = 0 := by
    unfold period2Lam12 period2Lam01 period2Lam21
    apply mul_right_cancel hDen_ne
    rw [right_distrib_sub, right_distrib_sub, div_mul_cancel _ hDen_ne, div_mul_cancel _ hDen_ne,
        div_mul_cancel _ hDen_ne, zero_mul]
    have hz := evalPoly3_zero_eq hfb.2.1 q h0 h1
    rw [evalPoly3_sub, evalPoly3_sub] at hz
    exact hz
  have hf_part :
      period2Lam01 q h0 h1 * (f x0 - f x1) +
      period2Lam02 q h0 h1 * (f x0 - f x2) +
      period2Lam12 q h0 h1 * (f x1 - f x2) +
      period2Lam20 q h0 h1 * (f x2 - f x0) +
      period2Lam21 q h0 h1 * (f x2 - f x1) = f x0 - f x2 := by
    have hre :
        period2Lam01 q h0 h1 * (f x0 - f x1) +
        period2Lam02 q h0 h1 * (f x0 - f x2) +
        period2Lam12 q h0 h1 * (f x1 - f x2) +
        period2Lam20 q h0 h1 * (f x2 - f x0) +
        period2Lam21 q h0 h1 * (f x2 - f x1) =
        (period2Lam01 q h0 h1 + period2Lam02 q h0 h1 - period2Lam20 q h0 h1) * (f x0 - f x2) +
        (period2Lam12 q h0 h1 - period2Lam01 q h0 h1 - period2Lam21 q h0 h1) * (f x1 - f x2) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 mul_neg, neg_mul, neg_add, neg_neg]
      have c1 : period2Lam01 q h0 h1 * f x2 + -(period2Lam01 q h0 h1 * f x2) = 0 := OrderedField.add_neg_cancel _
      have hr :
          (period2Lam01 q h0 h1 * f x0 + -(period2Lam01 q h0 h1 * f x1) +
            (period2Lam02 q h0 h1 * f x0 + -(period2Lam02 q h0 h1 * f x2)) +
            (period2Lam12 q h0 h1 * f x1 + -(period2Lam12 q h0 h1 * f x2)) +
            (period2Lam20 q h0 h1 * f x2 + -(period2Lam20 q h0 h1 * f x0)) +
            (period2Lam21 q h0 h1 * f x2 + -(period2Lam21 q h0 h1 * f x1))) +
          (period2Lam01 q h0 h1 * f x2 + -(period2Lam01 q h0 h1 * f x2)) =
          period2Lam01 q h0 h1 * f x0 + period2Lam02 q h0 h1 * f x0 + -(period2Lam20 q h0 h1 * f x0) +
            (-(period2Lam01 q h0 h1 * f x2) + -(period2Lam02 q h0 h1 * f x2) + period2Lam20 q h0 h1 * f x2) +
          (period2Lam12 q h0 h1 * f x1 + -(period2Lam01 q h0 h1 * f x1) + -(period2Lam21 q h0 h1 * f x1) +
            (-(period2Lam12 q h0 h1 * f x2) + period2Lam01 q h0 h1 * f x2 + period2Lam21 q h0 h1 * f x2)) := by ac_rfl
      rw [c1, add_zero] at hr; exact hr
    rw [hre, hf_bal1, hf_bal2, OrderedField.one_mul, zero_mul, add_zero]
  -- Next, quadratic part from `evalPoly3_interpQuad_pair` + `period2_offdiag_identically_zero`,
  -- `period2_S11_exact_factorization`, `period2_c1_exact_formula`:
  have hquad_part :
      period2Lam01 q h0 h1 * interpQuad q x0 x1 (g x0) (g x1) +
      period2Lam02 q h0 h1 * interpQuad q x0 x2 (g x0) (g x2) +
      period2Lam12 q h0 h1 * interpQuad q x1 x2 (g x1) (g x2) +
      period2Lam20 q h0 h1 * interpQuad q x2 x0 (g x2) (g x0) +
      period2Lam21 q h0 h1 * interpQuad q x2 x1 (g x2) (g x1) +
      period2S11 q h0 h1 * nsq (g x1) =
      period2P q h0 h1 * (nsq (g x0) - nsq (g x2)) - period2C1 q h0 h1 * nsq (g x2) := by
    apply mul_right_cancel hFull_ne
    have hscale_lam : ∀ (pL : List Mono3) (Q : K),
        (evalPoly3 q h0 h1 pL / (denH1 * period2D q h0 h1) * Q) *
          (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
        evalPoly3 q h0 h1 pL * (twoK K * (1 - q) * Q) := by
      intro pL Q
      have ha : (evalPoly3 q h0 h1 pL / (denH1 * period2D q h0 h1) * Q) *
          (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
          ((evalPoly3 q h0 h1 pL / (denH1 * period2D q h0 h1)) * (denH1 * period2D q h0 h1)) *
            (twoK K * (1 - q) * Q) := by ac_rfl
      rw [ha, div_mul_cancel _ hDen_ne]
    rw [right_distrib_sub, right_distrib, right_distrib, right_distrib, right_distrib, right_distrib]
    unfold period2Lam01 period2Lam02 period2Lam12 period2Lam20 period2Lam21
    change evalPoly3 q h0 h1 pL01 / (denH1 * period2D q h0 h1) * interpQuad q x0 x1 (g x0) (g x1) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) +
           evalPoly3 q h0 h1 pL02 / (denH1 * period2D q h0 h1) * interpQuad q x0 x2 (g x0) (g x2) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) +
           evalPoly3 q h0 h1 pL12 / (denH1 * period2D q h0 h1) * interpQuad q x1 x2 (g x1) (g x2) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) +
           evalPoly3 q h0 h1 pL20 / (denH1 * period2D q h0 h1) * interpQuad q x2 x0 (g x2) (g x0) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) +
           evalPoly3 q h0 h1 pL21 / (denH1 * period2D q h0 h1) * interpQuad q x2 x1 (g x2) (g x1) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) +
           period2S11 q h0 h1 * nsq (g x1) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) = _
    rw [hscale_lam pL01, hscale_lam pL02, hscale_lam pL12, hscale_lam pL20, hscale_lam pL21]
    have hq01 := evalPoly3_interpQuad_pair (g2 := g x2) (ne_of_gt hq1) hx1 hx2 0 1 (by omega) (by omega)
    have hq02 := evalPoly3_interpQuad_pair (g2 := g x2) (ne_of_gt hq1) hx1 hx2 0 2 (by omega) (by omega)
    have hq12 := evalPoly3_interpQuad_pair (g2 := g x2) (ne_of_gt hq1) hx1 hx2 1 2 (by omega) (by omega)
    have hq20 := evalPoly3_interpQuad_pair (g2 := g x2) (ne_of_gt hq1) hx1 hx2 2 0 (by omega) (by omega)
    have hq21 := evalPoly3_interpQuad_pair (g2 := g x2) (ne_of_gt hq1) hx1 hx2 2 1 (by omega) (by omega)
    change twoK K * (1 - q) * interpQuad q x0 x1 (g x0) (g x1) = _ at hq01
    change twoK K * (1 - q) * interpQuad q x0 x2 (g x0) (g x2) = _ at hq02
    change twoK K * (1 - q) * interpQuad q x1 x2 (g x1) (g x2) = _ at hq12
    change twoK K * (1 - q) * interpQuad q x2 x0 (g x2) (g x0) = _ at hq20
    change twoK K * (1 - q) * interpQuad q x2 x1 (g x2) (g x1) = _ at hq21
    rw [hq01, hq02, hq12, hq20, hq21]
    -- Collect by basis inner products using scaledM:
    have hM_def : ∀ r c,
        evalPoly3 q h0 h1 pL01 * evalPoly3 q h0 h1 (scaledA 0 1 r c) +
        evalPoly3 q h0 h1 pL02 * evalPoly3 q h0 h1 (scaledA 0 2 r c) +
        evalPoly3 q h0 h1 pL12 * evalPoly3 q h0 h1 (scaledA 1 2 r c) +
        evalPoly3 q h0 h1 pL20 * evalPoly3 q h0 h1 (scaledA 2 0 r c) +
        evalPoly3 q h0 h1 pL21 * evalPoly3 q h0 h1 (scaledA 2 1 r c) =
        -(evalPoly3 q h0 h1 (scaledM r c)) := by
      intro r c
      unfold scaledM
      rw [evalPoly3_neg, evalPoly3_add, evalPoly3_add, evalPoly3_add, evalPoly3_add,
          evalPoly3_mul, evalPoly3_mul, evalPoly3_mul, evalPoly3_mul, evalPoly3_mul, neg_neg]
    have hoff := period2_offdiag_identically_zero
    have hM01 : evalPoly3 q h0 h1 (scaledM 0 1) = 0 := evalPoly3_zero_eq hoff.1 q h0 h1
    have hM02 : evalPoly3 q h0 h1 (scaledM 0 2) = 0 := evalPoly3_zero_eq hoff.2.1 q h0 h1
    have hM12 : evalPoly3 q h0 h1 (scaledM 1 2) = 0 := evalPoly3_zero_eq hoff.2.2 q h0 h1
    have hS11_sc : period2S11 q h0 h1 * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
        evalPoly3 q h0 h1 (scaledM 1 1) := by
      have hz := evalPoly3_zero_eq period2_S11_exact_factorization q h0 h1
      rw [evalPoly3_sub] at hz
      have heq := congrArg (fun t => t + evalPoly3 q h0 h1 pS11Expected) hz
      rw [sub_add_cancel, OrderedField.zero_add] at heq
      rw [heq]
      unfold period2S11
      have hd1 : twoK K * denH1 * period2D q h0 h1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt twoK_pos) hdenH1_ne) hD_ne
      have ha : (-(h1 * ((q - 1) * (h1 * h1) - twoK K * q * h1 + twoK K) *
            (q * q * h0 * h1 - q * h0 - q * h1 + twoK K)) /
          (twoK K * denH1 * period2D q h0 h1)) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
          (1 - q) * (-(h1 * ((q - 1) * (h1 * h1) - twoK K * q * h1 + twoK K) *
            (q * q * h0 * h1 - q * h0 - q * h1 + twoK K)) /
          (twoK K * denH1 * period2D q h0 h1) * (twoK K * denH1 * period2D q h0 h1)) := by ac_rfl
      rw [ha, div_mul_cancel _ hd1]
      unfold pS11Expected pOneMinusQ pCurve pFactorC
      rw [evalPoly3_neg, evalPoly3_mul, evalPoly3_sub, evalPoly3_mul, evalPoly3_mul,
          evalPoly3_add, evalPoly3_sub, evalPoly3_mul, evalPoly3_sub, evalPoly3_mul,
          evalPoly3_mul, evalPoly3_mul, evalPoly3_add, evalPoly3_sub, evalPoly3_sub,
          evalPoly3_mul, evalPoly3_mul, evalPoly3_mul, evalPoly3_mul, evalPoly3_mul,
          evalPoly3_p1, evalPoly3_p2, evalPoly3_Q, evalPoly3_H0, evalPoly3_H1]
      rw [mul_neg]; ac_rfl
    have hC1_sc : period2C1 q h0 h1 * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
        evalPoly3 q h0 h1 (scaledM 0 0) + evalPoly3 q h0 h1 (scaledM 2 2) := by
      have hz := evalPoly3_zero_eq period2_c1_exact_formula q h0 h1
      rw [evalPoly3_sub, evalPoly3_add] at hz
      have heq := congrArg (fun t => t + evalPoly3 q h0 h1 pC1NumExpected) hz
      rw [sub_add_cancel, OrderedField.zero_add] at heq
      rw [heq]
      unfold period2C1
      have hd1 : twoK K * denH1 * period2D q h0 h1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt twoK_pos) hdenH1_ne) hD_ne
      have ha : (-((q * q * h0 * h1 - q * h0 - q * h1 + twoK K) *
            ((1 + q) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + q) * h0 * h1 +
              ofNat K 4 * h0 + twoK K * h1)) /
          (twoK K * denH1 * period2D q h0 h1)) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
          (1 - q) * (-((q * q * h0 * h1 - q * h0 - q * h1 + twoK K) *
            ((1 + q) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + q) * h0 * h1 +
              ofNat K 4 * h0 + twoK K * h1)) /
          (twoK K * denH1 * period2D q h0 h1) * (twoK K * denH1 * period2D q h0 h1)) := by ac_rfl
      rw [ha, div_mul_cancel _ hd1]
      unfold pC1NumExpected pOneMinusQ pOnePlusQ pFactorC
      rw [evalPoly3_neg, evalPoly3_mul, evalPoly3_sub, evalPoly3_mul,
          evalPoly3_add, evalPoly3_sub, evalPoly3_sub, evalPoly3_mul, evalPoly3_mul, evalPoly3_mul, evalPoly3_mul, evalPoly3_mul,
          evalPoly3_add, evalPoly3_add, evalPoly3_sub, evalPoly3_sub,
          evalPoly3_mul, evalPoly3_add, evalPoly3_mul, evalPoly3_mul,
          evalPoly3_mul, evalPoly3_mul,
          evalPoly3_mul, evalPoly3_mul, evalPoly3_add, evalPoly3_mul,
          evalPoly3_mul, evalPoly3_mul,
          evalPoly3_p1, evalPoly3_p2, evalPoly3_p4, evalPoly3_Q, evalPoly3_H0, evalPoly3_H1]
      rw [mul_neg]; ac_rfl
    have hP_sc : period2P q h0 h1 * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
        -(evalPoly3 q h0 h1 (scaledM 0 0)) := by
      unfold period2P
      exact div_mul_cancel _ hFull_ne
    -- Assemble both sides!
    have hL_collect :
        evalPoly3 q h0 h1 pL01 * (evalPoly3 q h0 h1 (scaledA 0 1 0 0) * nsq (g x0) +
          twoK K * evalPoly3 q h0 h1 (scaledA 0 1 0 1) * InnerSpace.ip (g x0) (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 0 1 0 2) * InnerSpace.ip (g x0) (g x2) +
          evalPoly3 q h0 h1 (scaledA 0 1 1 1) * nsq (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 0 1 1 2) * InnerSpace.ip (g x1) (g x2) +
          evalPoly3 q h0 h1 (scaledA 0 1 2 2) * nsq (g x2)) +
        evalPoly3 q h0 h1 pL02 * (evalPoly3 q h0 h1 (scaledA 0 2 0 0) * nsq (g x0) +
          twoK K * evalPoly3 q h0 h1 (scaledA 0 2 0 1) * InnerSpace.ip (g x0) (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 0 2 0 2) * InnerSpace.ip (g x0) (g x2) +
          evalPoly3 q h0 h1 (scaledA 0 2 1 1) * nsq (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 0 2 1 2) * InnerSpace.ip (g x1) (g x2) +
          evalPoly3 q h0 h1 (scaledA 0 2 2 2) * nsq (g x2)) +
        evalPoly3 q h0 h1 pL12 * (evalPoly3 q h0 h1 (scaledA 1 2 0 0) * nsq (g x0) +
          twoK K * evalPoly3 q h0 h1 (scaledA 1 2 0 1) * InnerSpace.ip (g x0) (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 1 2 0 2) * InnerSpace.ip (g x0) (g x2) +
          evalPoly3 q h0 h1 (scaledA 1 2 1 1) * nsq (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 1 2 1 2) * InnerSpace.ip (g x1) (g x2) +
          evalPoly3 q h0 h1 (scaledA 1 2 2 2) * nsq (g x2)) +
        evalPoly3 q h0 h1 pL20 * (evalPoly3 q h0 h1 (scaledA 2 0 0 0) * nsq (g x0) +
          twoK K * evalPoly3 q h0 h1 (scaledA 2 0 0 1) * InnerSpace.ip (g x0) (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 2 0 0 2) * InnerSpace.ip (g x0) (g x2) +
          evalPoly3 q h0 h1 (scaledA 2 0 1 1) * nsq (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 2 0 1 2) * InnerSpace.ip (g x1) (g x2) +
          evalPoly3 q h0 h1 (scaledA 2 0 2 2) * nsq (g x2)) +
        evalPoly3 q h0 h1 pL21 * (evalPoly3 q h0 h1 (scaledA 2 1 0 0) * nsq (g x0) +
          twoK K * evalPoly3 q h0 h1 (scaledA 2 1 0 1) * InnerSpace.ip (g x0) (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 2 1 0 2) * InnerSpace.ip (g x0) (g x2) +
          evalPoly3 q h0 h1 (scaledA 2 1 1 1) * nsq (g x1) +
          twoK K * evalPoly3 q h0 h1 (scaledA 2 1 1 2) * InnerSpace.ip (g x1) (g x2) +
          evalPoly3 q h0 h1 (scaledA 2 1 2 2) * nsq (g x2)) =
        -(evalPoly3 q h0 h1 (scaledM 0 0)) * nsq (g x0) +
        twoK K * -(evalPoly3 q h0 h1 (scaledM 0 1)) * InnerSpace.ip (g x0) (g x1) +
        twoK K * -(evalPoly3 q h0 h1 (scaledM 0 2)) * InnerSpace.ip (g x0) (g x2) +
        -(evalPoly3 q h0 h1 (scaledM 1 1)) * nsq (g x1) +
        twoK K * -(evalPoly3 q h0 h1 (scaledM 1 2)) * InnerSpace.ip (g x1) (g x2) +
        -(evalPoly3 q h0 h1 (scaledM 2 2)) * nsq (g x2) := by
      rw [← hM_def 0 0, ← hM_def 0 1, ← hM_def 0 2, ← hM_def 1 1, ← hM_def 1 2, ← hM_def 2 2]
      simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    rw [hL_collect, hM01, hM02, hM12]
    simp only [neg_zero, mul_zero, zero_mul, add_zero]
    have hS11_t : period2S11 q h0 h1 * nsq (g x1) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
        evalPoly3 q h0 h1 (scaledM 1 1) * nsq (g x1) := by
      have ha : period2S11 q h0 h1 * nsq (g x1) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
          (period2S11 q h0 h1 * (twoK K * (1 - q) * denH1 * period2D q h0 h1)) * nsq (g x1) := by ac_rfl
      rw [ha, hS11_sc]
    have hP_t : period2P q h0 h1 * (nsq (g x0) - nsq (g x2)) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
        -(evalPoly3 q h0 h1 (scaledM 0 0)) * (nsq (g x0) - nsq (g x2)) := by
      have ha : period2P q h0 h1 * (nsq (g x0) - nsq (g x2)) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
          (period2P q h0 h1 * (twoK K * (1 - q) * denH1 * period2D q h0 h1)) * (nsq (g x0) - nsq (g x2)) := by ac_rfl
      rw [ha, hP_sc]
    have hC1_t : period2C1 q h0 h1 * nsq (g x2) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
        (evalPoly3 q h0 h1 (scaledM 0 0) + evalPoly3 q h0 h1 (scaledM 2 2)) * nsq (g x2) := by
      have ha : period2C1 q h0 h1 * nsq (g x2) * (twoK K * (1 - q) * denH1 * period2D q h0 h1) =
          (period2C1 q h0 h1 * (twoK K * (1 - q) * denH1 * period2D q h0 h1)) * nsq (g x2) := by ac_rfl
      rw [ha, hC1_sc]
    rw [hS11_t, hP_t, hC1_t]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
    have c1 : -(evalPoly3 q h0 h1 (scaledM 1 1) * nsq (g x1)) + evalPoly3 q h0 h1 (scaledM 1 1) * nsq (g x1) = 0 := neg_add_cancel _
    have c2 : evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x2) + -(evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x2)) = 0 := OrderedField.add_neg_cancel _
    have hL : -(evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x0)) + -(evalPoly3 q h0 h1 (scaledM 1 1) * nsq (g x1)) +
        -(evalPoly3 q h0 h1 (scaledM 2 2) * nsq (g x2)) + evalPoly3 q h0 h1 (scaledM 1 1) * nsq (g x1) =
        -(evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x0)) + -(evalPoly3 q h0 h1 (scaledM 2 2) * nsq (g x2)) +
        (-(evalPoly3 q h0 h1 (scaledM 1 1) * nsq (g x1)) + evalPoly3 q h0 h1 (scaledM 1 1) * nsq (g x1)) := by ac_rfl
    have hR : -(evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x0)) + evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x2) +
        (-(evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x2)) + -(evalPoly3 q h0 h1 (scaledM 2 2) * nsq (g x2))) =
        -(evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x0)) + -(evalPoly3 q h0 h1 (scaledM 2 2) * nsq (g x2)) +
        (evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x2) + -(evalPoly3 q h0 h1 (scaledM 0 0) * nsq (g x2))) := by ac_rfl
    rw [hL, hR, c1, c2, add_zero]
  -- Combine hf_part and hquad_part with hsum_nn:
  have htot_eq :
      period2Lam01 q h0 h1 * (f x0 - f x1 + interpQuad q x0 x1 (g x0) (g x1)) +
      period2Lam02 q h0 h1 * (f x0 - f x2 + interpQuad q x0 x2 (g x0) (g x2)) +
      period2Lam12 q h0 h1 * (f x1 - f x2 + interpQuad q x1 x2 (g x1) (g x2)) +
      period2Lam20 q h0 h1 * (f x2 - f x0 + interpQuad q x2 x0 (g x2) (g x0)) +
      period2Lam21 q h0 h1 * (f x2 - f x1 + interpQuad q x2 x1 (g x2) (g x1)) +
      period2S11 q h0 h1 * nsq (g x1) =
      ((f x0 - f x2) + period2P q h0 h1 * (nsq (g x0) - nsq (g x2))) - period2C1 q h0 h1 * nsq (g x2) := by
    have hsplit :
        period2Lam01 q h0 h1 * (f x0 - f x1 + interpQuad q x0 x1 (g x0) (g x1)) +
        period2Lam02 q h0 h1 * (f x0 - f x2 + interpQuad q x0 x2 (g x0) (g x2)) +
        period2Lam12 q h0 h1 * (f x1 - f x2 + interpQuad q x1 x2 (g x1) (g x2)) +
        period2Lam20 q h0 h1 * (f x2 - f x0 + interpQuad q x2 x0 (g x2) (g x0)) +
        period2Lam21 q h0 h1 * (f x2 - f x1 + interpQuad q x2 x1 (g x2) (g x1)) +
        period2S11 q h0 h1 * nsq (g x1) =
        (period2Lam01 q h0 h1 * (f x0 - f x1) +
         period2Lam02 q h0 h1 * (f x0 - f x2) +
         period2Lam12 q h0 h1 * (f x1 - f x2) +
         period2Lam20 q h0 h1 * (f x2 - f x0) +
         period2Lam21 q h0 h1 * (f x2 - f x1)) +
        (period2Lam01 q h0 h1 * interpQuad q x0 x1 (g x0) (g x1) +
         period2Lam02 q h0 h1 * interpQuad q x0 x2 (g x0) (g x2) +
         period2Lam12 q h0 h1 * interpQuad q x1 x2 (g x1) (g x2) +
         period2Lam20 q h0 h1 * interpQuad q x2 x0 (g x2) (g x0) +
         period2Lam21 q h0 h1 * interpQuad q x2 x1 (g x2) (g x1) +
         period2S11 q h0 h1 * nsq (g x1)) := by
      simp only [OrderedField.left_distrib]; ac_rfl
    rw [hsplit, hf_part, hquad_part]
    simp only [OrderedField.sub_eq_add_neg]; ac_rfl
  rw [htot_eq] at hsum_nn
  exact sub_nonneg.mp hsum_nn

/-- **End-to-End Period-2 Cyclic GD All-`M` Finite-Horizon Trajectory Guarantee (`WithLB`)**:
    Telescopes `period2_trajectory_block_drop` across ANY `M` periods (`N = 2*M` steps) on ANY
    real inner product space `E`, requiring `hgmin` ONLY on the finite horizon `0 ≤ k ≤ 2*M`! -/
theorem period2_trajectory_telescope_with_lb {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q h0 h1 f_star gmin : K} {f : E → K} {g : E → E} {x : Nat → E}
    (hq1 : 0 < 1 - q)
    (hden_h1 : 0 < twoK K - (1 + q) * h1)
    (hD : 0 < period2D q h0 h1)
    (hl01 : 0 ≤ period2Lam01 q h0 h1)
    (hl02 : 0 ≤ period2Lam02 q h0 h1)
    (hl12 : 0 ≤ period2Lam12 q h0 h1)
    (hl20 : 0 ≤ period2Lam20 q h0 h1)
    (hl21 : 0 ≤ period2Lam21 q h0 h1)
    (hS11 : 0 ≤ period2S11 q h0 h1)
    (hp : 0 ≤ period2P q h0 h1)
    (hc1 : 0 ≤ period2C1 q h0 h1)
    (hlb : DescentLB f g f_star)
    (hstep0 : ∀ m : Nat, x (m * 2 + 1) = x (m * 2) - InnerSpace.smul h0 (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul h1 (g (x (m * 2 + 1))))
    (hinterp : ∀ i j : Nat, SmoothHypoconvexInterp q f g (x i) (x j))
    (M : Nat)
    (hgmin : ∀ k : Nat, k ≤ M * 2 → gmin ≤ nsq (g (x k))) :
    (1 + twoK K * period2P q h0 h1 + ofNat K (M * 2) * period2C1 q h0 h1) * gmin ≤
      twoK K * (f (x 0) - f_star) + twoK K * period2P q h0 h1 * nsq (g (x 0)) := by
  have hblock : ∀ m : Nat, m < M → period2C1 q h0 h1 * gmin ≤
      (f (x (m * 2)) - f (x ((m + 1) * 2))) +
      period2P q h0 h1 * (nsq (g (x (m * 2))) - nsq (g (x ((m + 1) * 2)))) := by
    intro m hm
    have hdrop := period2_trajectory_block_drop hq1 hden_h1 hD hl01 hl02 hl12 hl20 hl21 hS11
      (hstep0 m) (hstep1 m)
      (hinterp (m * 2) (m * 2 + 1)) (hinterp (m * 2) ((m + 1) * 2))
      (hinterp (m * 2 + 1) ((m + 1) * 2)) (hinterp ((m + 1) * 2) (m * 2))
      (hinterp ((m + 1) * 2) (m * 2 + 1))
    exact OrderedField.le_trans (mul_le_mul_of_nonneg_left (hgmin ((m + 1) * 2) (by omega)) hc1) hdrop
  have htele := periodic_gd_telescope_with_lb (T := 2) M hlb hp (hgmin (M * 2) (Nat.le_refl _)) hblock
  have hsc := mul_le_mul_of_nonneg_left htele (le_of_lt twoK_pos)
  have hL : twoK K * ((1 / twoK K + period2P q h0 h1 + ofNat K M * period2C1 q h0 h1) * gmin) =
      (1 + twoK K * period2P q h0 h1 + ofNat K (M * 2) * period2C1 q h0 h1) * gmin := by
    rw [← OrderedField.mul_assoc, OrderedField.left_distrib, OrderedField.left_distrib,
        mul_div_cancel 1 (ne_of_gt twoK_pos), ofNat_mul, ofNat_two_eq_twoK]
    have hm : twoK K * (ofNat K M * period2C1 q h0 h1) = ofNat K M * twoK K * period2C1 q h0 h1 := by ac_rfl
    rw [hm]
  have hR : twoK K * ((f (x 0) - f_star) + period2P q h0 h1 * nsq (g (x 0))) =
      twoK K * (f (x 0) - f_star) + twoK K * period2P q h0 h1 * nsq (g (x 0)) := by
    rw [OrderedField.left_distrib, OrderedField.mul_assoc]
  rw [hL, hR] at hsc
  exact hsc

/-- Explicit `finMin` corollary of `period2_trajectory_telescope_with_lb` directly bounding
    `min_{0 ≤ k ≤ 2*M} ‖g(x_k)‖²`. -/
theorem period2_trajectory_telescope_finMin {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]
    {q h0 h1 f_star : K} {f : E → K} {g : E → E} {x : Nat → E}
    (hq1 : 0 < 1 - q)
    (hden_h1 : 0 < twoK K - (1 + q) * h1)
    (hD : 0 < period2D q h0 h1)
    (hl01 : 0 ≤ period2Lam01 q h0 h1)
    (hl02 : 0 ≤ period2Lam02 q h0 h1)
    (hl12 : 0 ≤ period2Lam12 q h0 h1)
    (hl20 : 0 ≤ period2Lam20 q h0 h1)
    (hl21 : 0 ≤ period2Lam21 q h0 h1)
    (hS11 : 0 ≤ period2S11 q h0 h1)
    (hp : 0 ≤ period2P q h0 h1)
    (hc1 : 0 ≤ period2C1 q h0 h1)
    (hlb : DescentLB f g f_star)
    (hstep0 : ∀ m : Nat, x (m * 2 + 1) = x (m * 2) - InnerSpace.smul h0 (g (x (m * 2))))
    (hstep1 : ∀ m : Nat, x ((m + 1) * 2) = x (m * 2 + 1) - InnerSpace.smul h1 (g (x (m * 2 + 1))))
    (hinterp : ∀ i j : Nat, SmoothHypoconvexInterp q f g (x i) (x j))
    (M : Nat) :
    (1 + twoK K * period2P q h0 h1 + ofNat K (M * 2) * period2C1 q h0 h1) *
        finMin (fun k => nsq (g (x k))) (M * 2) ≤
      twoK K * (f (x 0) - f_star) + twoK K * period2P q h0 h1 * nsq (g (x 0)) :=
  period2_trajectory_telescope_with_lb hq1 hden_h1 hD hl01 hl02 hl12 hl20 hl21 hS11 hp hc1
    hlb hstep0 hstep1 hinterp M (finMin_le (fun k => nsq (g (x k))) (M * 2))

/-- Exact factored polynomial for `scaledM 0 0 = (q - 1) * ((1 + q) * h1 - 2) * pPNum`. -/
def pPNum : List Mono3 :=
  let q2 := poly3Mul poly3Q poly3Q
  let h02 := poly3Mul poly3H0 poly3H0
  let h03 := poly3Mul h02 poly3H0
  poly3Sub
    (poly3Sub
      (poly3Add
        (poly3Add
          (poly3Add
            (poly3Sub
              (poly3Sub
                (poly3Sub (poly3Mul (poly3Mul h03 poly3H1) q2) (poly3Mul h03 poly3Q))
                (poly3Mul (poly3Mul (poly3Mul (poly3Const 2) h02) poly3H1) q2))
              (poly3Mul (poly3Mul h02 poly3H1) poly3Q))
            (poly3Mul (poly3Mul (poly3Const 2) h02) poly3Q))
          (poly3Mul (poly3Const 2) h02))
        (poly3Mul (poly3Mul (poly3Const 3) poly3H0) (poly3Mul poly3H1 poly3Q)))
      (poly3Mul (poly3Const 3) poly3H0))
    poly3H1

/-- Exact kernel factorization `scaledM 0 0 = (q - 1) * denH1 * pPNum`. -/
theorem period2_M00_exact_factorization :
    poly3Sub (scaledM 0 0) (poly3Mul (poly3Mul (poly3Sub poly3Q (poly3Const 1)) pDenH1) pPNum) = [] := by
  decide

/-- Closed-form potential numerator `period2PNum q h0 h1`. -/
def period2PNum {K : Type u} [OrderedField K] (q h0 h1 : K) : K :=
  h0 * h0 * h0 * h1 * (q * q) - h0 * h0 * h0 * q -
  twoK K * (h0 * h0) * h1 * (q * q) - (h0 * h0) * h1 * q +
  twoK K * (h0 * h0) * q + twoK K * (h0 * h0) +
  ofNat K 3 * h0 * (h1 * q) - ofNat K 3 * h0 - h1

/-- Exact closed form `period2P q h0 h1 = period2PNum q h0 h1 / (2 * period2D q h0 h1)`. -/
theorem period2P_eq_closed_form {K : Type u} [OrderedField K] {q h0 h1 : K}
    (hq1 : 1 - q ≠ 0) (hden_h1 : twoK K - (1 + q) * h1 ≠ 0) (hD : period2D q h0 h1 ≠ 0) :
    period2P q h0 h1 = period2PNum q h0 h1 / (twoK K * period2D q h0 h1) := by
  let denH1 : K := (1 + q) * h1 - twoK K
  have hden_ne : denH1 ≠ 0 := by
    intro h; apply hden_h1
    have hneg : twoK K - (1 + q) * h1 = -denH1 := by
      simp only [denH1, OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [hneg, h, neg_zero]
  have h1mq_neg : -(q - 1) = 1 - q := by
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
  have hM00 : evalPoly3 q h0 h1 (scaledM 0 0) = (q - 1) * denH1 * period2PNum q h0 h1 := by
    have hz := evalPoly3_zero_eq period2_M00_exact_factorization q h0 h1
    rw [evalPoly3_sub] at hz
    have heq := congrArg (fun t => t + evalPoly3 q h0 h1 (poly3Mul (poly3Mul (poly3Sub poly3Q (poly3Const 1)) pDenH1) pPNum)) hz
    rw [sub_add_cancel, OrderedField.zero_add] at heq
    rw [heq]
    have h1c : evalPoly3 q h0 h1 (poly3Const 1) = 1 := by
      show evalMono3 q h0 h1 ⟨1, 0, 0, 0⟩ + 0 = 1
      simp only [evalMono3, kpow, ofInt_one, mul_one, add_zero]
    have h2c : evalPoly3 q h0 h1 (poly3Const 2) = twoK K := by
      show evalMono3 q h0 h1 ⟨2, 0, 0, 0⟩ + 0 = twoK K
      simp only [evalMono3, kpow, mul_one, add_zero]; exact ofNat_two_eq_twoK
    have h3 : evalPoly3 q h0 h1 (poly3Const 3) = ofNat K 3 := by
      show evalMono3 q h0 h1 ⟨3, 0, 0, 0⟩ + 0 = ofNat K 3
      simp only [evalMono3, kpow, mul_one, add_zero]; rfl
    unfold pDenH1 pOnePlusQ pPNum period2PNum denH1
    simp only [evalPoly3_add, evalPoly3_sub, evalPoly3_mul, evalPoly3_p1, evalPoly3_p2, h1c, h2c, h3,
               evalPoly3_Q, evalPoly3_H0, evalPoly3_H1]
  unfold period2P
  rw [hM00]
  have hd1 : twoK K * (1 - q) * denH1 * period2D q h0 h1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt twoK_pos) hq1) hden_ne) hD
  have hd2 : twoK K * period2D q h0 h1 ≠ 0 := mul_ne_zero (ne_of_gt twoK_pos) hD
  rw [div_eq_div_iff hd1 hd2]
  have hL : -((q - 1) * denH1 * period2PNum q h0 h1) = (1 - q) * denH1 * period2PNum q h0 h1 := by
    rw [← neg_mul, ← neg_mul, h1mq_neg]
  rw [hL]; ac_rfl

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

/-! ### Exact Pure-Kernel Rational Enclosure of the Phase Transition `q_crit^(2) ∈ (-0.050701, -0.050700)` -/

/-- Exact rational right-side witness at `q_R = -507/10000 = -0.050700`:
    `(h0, h1) = (21576/10000, 1428768/1000000)` has `D > 0`, `2 - (1+q_R)h1 > 0`, `S11 > 0`,
    and `period2C1 q_R h0 h1 > 27753508/10000000 > gdOptSlope q_R h` for EVERY admissible `h`,
    certifying `q_crit^(2) < -0.050700`! -/
theorem q_crit_period2_right_bound :
    let qR : K := -(ofNat K 507 / ofNat K 10000)
    let h0 : K := ofNat K 21576 / ofNat K 10000
    let h1 : K := ofNat K 1428768 / ofNat K 1000000
    let cSep : K := ofNat K 27753508 / ofNat K 10000000
    (0 < twoK K - (1 + qR) * h1 ∧ 0 < period2D qR h0 h1 ∧ 0 < period2S11 qR h0 h1) ∧
    (cSep < period2C1 qR h0 h1) ∧
    (∀ h : K, 0 < h → (1 + qR) * h < twoK K → gdOptSlope qR h < cSep) := by
  intro qR h0 h1 cSep
  -- Use QRat exact reflection for all rational inequalities!
  let qR_q : QRat := ⟨-507, 10000⟩
  let h0_q : QRat := ⟨21576, 10000⟩
  let h1_q : QRat := ⟨1428768, 1000000⟩
  let cSep_q : QRat := ⟨27753508, 10000000⟩
  have hqR_eq : qR = qR_q.toField K := by
    simp only [qR, qR_q, QRat.toField, ofInt_neg, neg_div (ofNat_ne_zero (by omega : 0 < 10000))]; rfl
  have hh0_eq : h0 = h0_q.toField K := rfl
  have hh1_eq : h1 = h1_q.toField K := rfl
  have hcSep_eq : cSep = cSep_q.toField K := rfl
  have h2K : twoK K = (QRat.ofInt 2).toField K := by rw [QRat.toField_ofInt]; exact ofNat_two_eq_twoK.symm
  have h4K : ofNat K 4 = (QRat.ofInt 4).toField K := by rw [QRat.toField_ofInt]; rfl
  have h1K : (1 : K) = QRat.one.toField K := by rw [show QRat.one = QRat.ofInt 1 from rfl, QRat.toField_ofInt, ofInt_one]
  -- Evaluate exact rational values via QRat arithmetic (checked by pure-kernel `decide`):
  have hden_pos : 0 < twoK K - (1 + qR) * h1 := by
    have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
    have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
    have hd := OrderedField.mul_pos h10k h1m
    have hm : 0 < (twoK K - (1 + qR) * h1) * (ofNat K 10000 * ofNat K 1000000) := by
      rw [right_distrib_sub]
      have h1pq : (1 + qR) * ofNat K 10000 = ofNat K 9493 := by
        simp only [qR, right_distrib, OrderedField.one_mul, neg_mul, div_mul_cancel _ (ne_of_gt h10k)]
        have : (10000 : Nat) = 9493 + 507 := rfl
        rw [this, ofNat_add, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]
      have hR : (1 + qR) * h1 * (ofNat K 10000 * ofNat K 1000000) = ofNat K (9493 * 1428768) := by
        have ha : (1 + qR) * h1 * (ofNat K 10000 * ofNat K 1000000) =
            ((1 + qR) * ofNat K 10000) * (h1 * ofNat K 1000000) := by ac_rfl
        rw [ha, h1pq, div_mul_cancel _ (ne_of_gt h1m), ← ofNat_mul]
      have hL : twoK K * (ofNat K 10000 * ofNat K 1000000) = ofNat K (2 * 10000 * 1000000) := by
        rw [← ofNat_two_eq_twoK]; simp only [← ofNat_mul]
      rw [hL, hR]
      exact sub_pos.mpr (ofInt_lt_of_lt (K := K) (by decide : (9493 * 1428768 : Int) < 2 * 10000 * 1000000))
    exact pos_of_mul_pos_left hd (by rw [OrderedField.mul_comm]; exact hm)
  -- For D, S11, c1: clear common integer denominators cleanly!
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have hscale_q : qR * ofNat K 10000 = ofInt K (-507) := by
    simp only [qR, neg_mul, div_mul_cancel _ (ne_of_gt h10k)]; rfl
  have hscale_h0 : h0 * ofNat K 10000 = ofInt K 21576 := by
    simp only [h0, div_mul_cancel _ (ne_of_gt h10k)]; rfl
  have hscale_h1 : h1 * ofNat K 1000000 = ofInt K 1428768 := by
    simp only [h1, div_mul_cancel _ (ne_of_gt h1m)]; rfl
  have h1pq : (1 + qR) * ofNat K 10000 = ofInt K 9493 := by
    simp only [qR, right_distrib, OrderedField.one_mul, neg_mul, div_mul_cancel _ (ne_of_gt h10k)]
    have : (10000 : Nat) = 9493 + 507 := rfl
    rw [this, ofNat_add, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]; rfl
  have h1mq : (1 - qR) * ofNat K 10000 = ofInt K 10507 := by
    simp only [qR, OrderedField.sub_eq_add_neg, neg_neg, right_distrib, OrderedField.one_mul,
               div_mul_cancel _ (ne_of_gt h10k), ← ofNat_add]; rfl
  have hqm1 : (qR - 1) * ofNat K 10000 = ofInt K (-10507) := by
    have heq : qR - 1 = -(1 - qR) := by simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [heq, neg_mul, h1mq, ← ofInt_neg]
  have hD_val : period2D qR h0 h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
      ofInt K ((-507) * (-10507) * 21576 * 1428768 - 9493 * 21576 * 10000 * 1000000 +
               10507 * 1428768 * 10000 * 10000 + 2 * 10000 * 10000 * 10000 * 1000000) := by
    unfold period2D
    rw [right_distrib, right_distrib, right_distrib_sub]
    have t1 : qR * (qR - 1) * h0 * h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
        (qR * ofNat K 10000) * ((qR - 1) * ofNat K 10000) * (h0 * ofNat K 10000) * (h1 * ofNat K 1000000) := by ac_rfl
    have t2 : (1 + qR) * h0 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
        ((1 + qR) * ofNat K 10000) * (h0 * ofNat K 10000) * ofNat K 10000 * ofNat K 1000000 := by ac_rfl
    have t3 : (1 - qR) * h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
        ((1 - qR) * ofNat K 10000) * (h1 * ofNat K 1000000) * ofNat K 10000 * ofNat K 10000 := by ac_rfl
    rw [t1, t2, t3, hscale_q, hqm1, hscale_h0, hscale_h1, h1pq, h1mq, ← ofNat_two_eq_twoK]
    simp only [ofInt_add, ofInt_sub, ofInt_mul, show ∀ k : Nat, ofNat K k = ofInt K (Int.ofNat k) from fun _ => rfl,
               OrderedField.mul_assoc]; rfl
  have hDden_pos : (0 : K) < ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000 :=
    OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos h10k h10k) h10k) h1m
  have hD_pos : 0 < period2D qR h0 h1 := by
    apply pos_of_mul_pos_left hDden_pos
    rw [OrderedField.mul_comm, hD_val]
    exact ofInt_pos (by decide)
  have hfacC_val : (qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K) *
      (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
      ofInt K ((-507) * (-507) * 21576 * 1428768 - (-507) * 21576 * 10000 * 1000000 -
               (-507) * 1428768 * 10000 * 10000 + 2 * 10000 * 10000 * 10000 * 1000000) := by
    rw [right_distrib, right_distrib_sub, right_distrib_sub]
    have t1 : qR * qR * h0 * h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
        (qR * ofNat K 10000) * (qR * ofNat K 10000) * (h0 * ofNat K 10000) * (h1 * ofNat K 1000000) := by ac_rfl
    have t2 : qR * h0 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
        (qR * ofNat K 10000) * (h0 * ofNat K 10000) * ofNat K 10000 * ofNat K 1000000 := by ac_rfl
    have t3 : qR * h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
        (qR * ofNat K 10000) * (h1 * ofNat K 1000000) * ofNat K 10000 * ofNat K 10000 := by ac_rfl
    rw [t1, t2, t3, hscale_q, hscale_h0, hscale_h1, ← ofNat_two_eq_twoK]
    simp only [ofInt_add, ofInt_sub, ofInt_mul, show ∀ k : Nat, ofNat K k = ofInt K (Int.ofNat k) from fun _ => rfl,
               OrderedField.mul_assoc]; rfl
  have hfacC_pos : 0 < qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K := by
    apply pos_of_mul_pos_left hDden_pos; rw [OrderedField.mul_comm, hfacC_val]; exact ofInt_pos (by decide)
  have hcurve_pos : 0 < (qR - 1) * (h1 * h1) - twoK K * qR * h1 + twoK K := by
    have hd := OrderedField.mul_pos h10k (OrderedField.mul_pos h1m h1m)
    apply pos_of_mul_pos_left hd
    rw [OrderedField.mul_comm]
    rw [right_distrib, right_distrib_sub]
    have t1 : (qR - 1) * (h1 * h1) * (ofNat K 10000 * (ofNat K 1000000 * ofNat K 1000000)) =
        ((qR - 1) * ofNat K 10000) * ((h1 * ofNat K 1000000) * (h1 * ofNat K 1000000)) := by ac_rfl
    have t2 : twoK K * qR * h1 * (ofNat K 10000 * (ofNat K 1000000 * ofNat K 1000000)) =
        twoK K * (qR * ofNat K 10000) * (h1 * ofNat K 1000000) * ofNat K 1000000 := by ac_rfl
    rw [t1, t2, hqm1, hscale_q, hscale_h1, ← ofNat_two_eq_twoK]
    have heq : ofInt K (-10507) * (ofInt K 1428768 * ofInt K 1428768) -
        ofNat K 2 * ofInt K (-507) * ofInt K 1428768 * ofNat K 1000000 +
        ofNat K 2 * (ofNat K 10000 * (ofNat K 1000000 * ofNat K 1000000)) =
        ofInt K ((-10507) * (1428768 * 1428768) - 2 * (-507) * 1428768 * 1000000 +
                 2 * (10000 * (1000000 * 1000000))) := by
      simp only [ofInt_add, ofInt_sub, ofInt_mul]; rfl
    rw [heq]; exact ofInt_pos (by decide)
  have hS11_pos : 0 < period2S11 qR h0 h1 := by
    unfold period2S11
    have hden_neg : (1 + qR) * h1 - twoK K = -(twoK K - (1 + qR) * h1) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [hden_neg]
    have hrew : -(h1 * ((qR - 1) * (h1 * h1) - twoK K * qR * h1 + twoK K) *
        (qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K)) /
      (twoK K * -(twoK K - (1 + qR) * h1) * period2D qR h0 h1) =
      (h1 * ((qR - 1) * (h1 * h1) - twoK K * qR * h1 + twoK K) *
        (qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K)) /
      (twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1) := by
      have hd1 : twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1 ≠ 0 :=
        ne_of_gt (OrderedField.mul_pos (OrderedField.mul_pos twoK_pos hden_pos) hD_pos)
      have hd2 : twoK K * -(twoK K - (1 + qR) * h1) * period2D qR h0 h1 ≠ 0 := by
        rw [mul_neg, neg_mul]; exact fun h => hd1 (by have := congrArg (fun t => -t) h; rw [neg_neg, neg_zero] at this; exact this)
      rw [div_eq_div_iff hd2 hd1]
      have hdm : twoK K * -(twoK K - (1 + qR) * h1) * period2D qR h0 h1 =
          -(twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1) := by rw [mul_neg, neg_mul]
      rw [hdm]; exact (neg_mul _ _).trans (mul_neg _ _).symm
    rw [hrew]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos (div_pos (ofNat_pos (by omega)) h1m) hcurve_pos) hfacC_pos)
      (OrderedField.mul_pos (OrderedField.mul_pos twoK_pos hden_pos) hD_pos)
  -- cSep < period2C1 qR h0 h1:
  have hc1_gt : cSep < period2C1 qR h0 h1 := by
    unfold period2C1
    have hden_neg : (1 + qR) * h1 - twoK K = -(twoK K - (1 + qR) * h1) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [hden_neg]
    have hrew : -((qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K) *
        ((1 + qR) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + qR) * h0 * h1 +
          ofNat K 4 * h0 + twoK K * h1)) /
      (twoK K * -(twoK K - (1 + qR) * h1) * period2D qR h0 h1) =
      ((qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K) *
        ((1 + qR) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + qR) * h0 * h1 +
          ofNat K 4 * h0 + twoK K * h1)) /
      (twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1) := by
      have hd1 : twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1 ≠ 0 :=
        ne_of_gt (OrderedField.mul_pos (OrderedField.mul_pos twoK_pos hden_pos) hD_pos)
      have hd2 : twoK K * -(twoK K - (1 + qR) * h1) * period2D qR h0 h1 ≠ 0 := by
        rw [mul_neg, neg_mul]; exact fun h => hd1 (by have := congrArg (fun t => -t) h; rw [neg_neg, neg_zero] at this; exact this)
      rw [div_eq_div_iff hd2 hd1]
      have hdm : twoK K * -(twoK K - (1 + qR) * h1) * period2D qR h0 h1 =
          -(twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1) := by rw [mul_neg, neg_mul]
      rw [hdm]; exact (neg_mul _ _).trans (mul_neg _ _).symm
    rw [hrew]
    have h10m : (0 : K) < ofNat K 10000000 := ofNat_pos (by omega)
    have hpos_den := OrderedField.mul_pos (OrderedField.mul_pos twoK_pos hden_pos) hD_pos
    rw [div_lt_div_iff h10m hpos_den]
    -- Multiply both sides by (10000^3 * 1000000) * (10000^3 * 1000000) > 0:
    have hfacB_val : ((1 + qR) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + qR) * h0 * h1 +
        ofNat K 4 * h0 + twoK K * h1) *
        (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
        ofInt K (9493 * (21576 * 21576) * 1428768 - 2 * (21576 * 21576) * 10000 * 1000000 -
                 2 * 9493 * 21576 * 1428768 * 10000 + 4 * 21576 * 10000 * 10000 * 1000000 +
                 2 * 1428768 * 10000 * 10000 * 10000) := by
      rw [right_distrib, right_distrib, right_distrib_sub, right_distrib_sub]
      have t1 : (1 + qR) * (h0 * h0) * h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
          ((1 + qR) * ofNat K 10000) * ((h0 * ofNat K 10000) * (h0 * ofNat K 10000)) * (h1 * ofNat K 1000000) := by ac_rfl
      have t2 : twoK K * (h0 * h0) * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
          twoK K * ((h0 * ofNat K 10000) * (h0 * ofNat K 10000)) * ofNat K 10000 * ofNat K 1000000 := by ac_rfl
      have t3 : twoK K * (1 + qR) * h0 * h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
          twoK K * ((1 + qR) * ofNat K 10000) * (h0 * ofNat K 10000) * (h1 * ofNat K 1000000) * ofNat K 10000 := by ac_rfl
      have t4 : ofNat K 4 * h0 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
          ofNat K 4 * (h0 * ofNat K 10000) * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000 := by ac_rfl
      have t5 : twoK K * h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) =
          twoK K * (h1 * ofNat K 1000000) * ofNat K 10000 * ofNat K 10000 * ofNat K 10000 := by ac_rfl
      rw [t1, t2, t3, t4, t5, h1pq, hscale_h0, hscale_h1, ← ofNat_two_eq_twoK]
      simp only [ofInt_add, ofInt_sub, ofInt_mul, show ∀ k : Nat, ofNat K k = ofInt K (Int.ofNat k) from fun _ => rfl,
                 OrderedField.mul_assoc]; rfl
    have hden_val : (twoK K - (1 + qR) * h1) * (ofNat K 10000 * ofNat K 1000000) =
        ofInt K (2 * 10000 * 1000000 - 9493 * 1428768) := by
      rw [right_distrib_sub]
      have t1 : (1 + qR) * h1 * (ofNat K 10000 * ofNat K 1000000) =
          ((1 + qR) * ofNat K 10000) * (h1 * ofNat K 1000000) := by ac_rfl
      rw [t1, h1pq, hscale_h1, ← ofNat_two_eq_twoK, ← OrderedField.mul_assoc]; simp only [ofInt_sub, ofInt_mul]; rfl
    have hmul_lt :
        (ofNat K 27753508 * (twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1)) *
          ((ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) *
           (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000)) <
        (((qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K) *
          ((1 + qR) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + qR) * h0 * h1 +
            ofNat K 4 * h0 + twoK K * h1)) * ofNat K 10000000) *
          ((ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) *
           (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000)) := by
      have hL :
          (ofNat K 27753508 * (twoK K * (twoK K - (1 + qR) * h1) * period2D qR h0 h1)) *
            ((ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) *
             (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000)) =
          ofNat K 27753508 * twoK K * ((twoK K - (1 + qR) * h1) * (ofNat K 10000 * ofNat K 1000000)) *
            (period2D qR h0 h1 * (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000)) *
            (ofNat K 10000 * ofNat K 10000) := by ac_rfl
      have hR :
          (((qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K) *
            ((1 + qR) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + qR) * h0 * h1 +
              ofNat K 4 * h0 + twoK K * h1)) * ofNat K 10000000) *
            ((ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000) *
             (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000)) =
          ((qR * qR * h0 * h1 - qR * h0 - qR * h1 + twoK K) *
            (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000)) *
          (((1 + qR) * (h0 * h0) * h1 - twoK K * (h0 * h0) - twoK K * (1 + qR) * h0 * h1 +
            ofNat K 4 * h0 + twoK K * h1) *
            (ofNat K 10000 * ofNat K 10000 * ofNat K 10000 * ofNat K 1000000)) *
          ofNat K 10000000 := by ac_rfl
      rw [hL, hR, hden_val, hD_val, hfacC_val, hfacB_val, ← ofNat_two_eq_twoK]
      simp only [show ∀ n : Nat, ofNat K n = ofInt K (Int.ofNat n) from fun _ => rfl, ← ofInt_mul]
      exact ofInt_lt_of_lt (K := K) (by decide)
    have hsub := sub_pos.mpr hmul_lt
    rw [← right_distrib_sub] at hsub
    exact sub_pos.mp (pos_of_mul_pos_left (OrderedField.mul_pos hDden_pos hDden_pos) (by rw [OrderedField.mul_comm]; exact hsub))
  -- GD dominance gdOptSlope qR h < cSep via exact cubic SOS:
  have hgd_dom : ∀ h : K, 0 < h → (1 + qR) * h < twoK K → gdOptSlope qR h < cSep := by
    let h0g : K := ofNat K 15323495 / ofNat K 9346056
    let rg : K := ofNat K 32163707191 / ofNat K 15576760000
    let sigg : K := ofNat K 1491095902007249 / ofNat K 22747073634150000000000
    let taug : K := ofNat K 11714260059672294997 / ofNat K 170076339216711529920000000
    have hq0 : qR ≤ 0 := by
      have h1 := neg_le_neg (le_of_lt (div_pos (ofNat_pos (K := K) (by omega : 0 < 507)) h10k))
      rw [neg_zero] at h1; exact h1
    have hb1 : twoK K - qR < (1 - qR) * cSep := by
      have h10m : (0 : K) < ofNat K 10000000 := ofNat_pos (by omega)
      have hd := OrderedField.mul_pos h10k h10m
      have hm : (twoK K - qR) * (ofNat K 10000 * ofNat K 10000000) <
          ((1 - qR) * cSep) * (ofNat K 10000 * ofNat K 10000000) := by
        have hL : (twoK K - qR) * (ofNat K 10000 * ofNat K 10000000) = ofInt K (20507 * 10000000) := by
          have ha : (twoK K - qR) * (ofNat K 10000 * ofNat K 10000000) =
              ((twoK K - qR) * ofNat K 10000) * ofNat K 10000000 := by ac_rfl
          rw [ha, right_distrib_sub, ← ofNat_two_eq_twoK, hscale_q]
          simp only [show ∀ n : Nat, ofNat K n = ofInt K (Int.ofNat n) from fun _ => rfl,
                     ← ofInt_mul, ← ofInt_sub]; rfl
        have hR : ((1 - qR) * cSep) * (ofNat K 10000 * ofNat K 10000000) = ofInt K (10507 * 27753508) := by
          have ha : ((1 - qR) * cSep) * (ofNat K 10000 * ofNat K 10000000) =
              ((1 - qR) * ofNat K 10000) * (cSep * ofNat K 10000000) := by ac_rfl
          rw [ha, h1mq, div_mul_cancel _ (ne_of_gt h10m)]
          simp only [show ∀ n : Nat, ofNat K n = ofInt K (Int.ofNat n) from fun _ => rfl, ← ofInt_mul]; rfl
        rw [hL, hR]; exact ofInt_lt_of_lt (by decide)
      have hsub := sub_pos.mpr hm
      rw [← right_distrib_sub] at hsub
      exact sub_pos.mp (pos_of_mul_pos_left hd (by rw [OrderedField.mul_comm]; exact hsub))
    -- Use QRat equality lifting for hr_eq, hsig_eq, htau_eq:
    have hr_pos : 0 < rg := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have hsig_pos : 0 < sigg := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have htau_pos : 0 < taug := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have hq_q : qR = (QRat.mk (-507) 10000).toField K := hqR_eq
    have hc_q : cSep = (QRat.mk 27753508 10000000).toField K := rfl
    have hh0_q' : h0g = (QRat.mk 15323495 9346056).toField K := rfl
    have hr_q : rg = (QRat.mk 32163707191 15576760000).toField K := rfl
    have hsig_q : sigg = (QRat.mk 1491095902007249 22747073634150000000000).toField K := rfl
    have htau_q : taug = (QRat.mk 11714260059672294997 170076339216711529920000000).toField K := rfl
    have hr_eq : rg = twoK K * (1 + qR) + twoK K * (-qR) * h0g := by
      have hok : QRat.beq ⟨32163707191, 15576760000⟩
          (QRat.add (QRat.mul (QRat.ofInt 2) (QRat.add QRat.one ⟨-507, 10000⟩))
            (QRat.mul (QRat.mul (QRat.ofInt 2) (QRat.neg ⟨-507, 10000⟩)) ⟨15323495, 9346056⟩)) = true := by decide
      have heq := QRat.toField_eq_of_beq (K := K) hok
      have hd1 : 0 < (QRat.add QRat.one ⟨-507, 10000⟩).den := QRat.norm_den_pos _ (by decide)
      have hd2 : 0 < (QRat.mul (QRat.ofInt 2) (QRat.add QRat.one ⟨-507, 10000⟩)).den := QRat.norm_den_pos _ (Nat.mul_pos (by decide) hd1)
      have hd3 : 0 < (QRat.mul (QRat.ofInt 2) (QRat.neg ⟨-507, 10000⟩)).den := QRat.norm_den_pos _ (by decide)
      have hd4 : 0 < (QRat.mul (QRat.mul (QRat.ofInt 2) (QRat.neg ⟨-507, 10000⟩)) ⟨15323495, 9346056⟩).den :=
        QRat.norm_den_pos _ (Nat.mul_pos hd3 (by decide))
      rw [QRat.toField_add hd2 hd4, QRat.toField_mul (by decide) hd1, QRat.toField_add (by decide) (by decide),
          QRat.toField_mul hd3 (by decide), QRat.toField_mul (by decide) (by decide), QRat.toField_neg (by decide),
          ← h2K, ← h1K, ← hq_q, ← hh0_q', ← hr_q] at heq
      exact heq
    have hsig_eq : sigg = -(ofNat K 4 + cSep * (1 + qR)) - (-qR) * (h0g * h0g) + twoK K * rg * h0g := by
      have hok : QRat.beq ⟨1491095902007249, 22747073634150000000000⟩
          (QRat.add
            (QRat.sub
              (QRat.neg (QRat.add (QRat.ofInt 4) (QRat.mul ⟨27753508, 10000000⟩ (QRat.add QRat.one ⟨-507, 10000⟩))))
              (QRat.mul (QRat.neg ⟨-507, 10000⟩) (QRat.mul ⟨15323495, 9346056⟩ ⟨15323495, 9346056⟩)))
            (QRat.mul (QRat.mul (QRat.ofInt 2) ⟨32163707191, 15576760000⟩) ⟨15323495, 9346056⟩)) = true := by decide
      have heq := QRat.toField_eq_of_beq (K := K) hok
      have d1 : 0 < (QRat.add QRat.one ⟨-507, 10000⟩).den := QRat.norm_den_pos _ (by decide)
      have d2 : 0 < (QRat.mul ⟨27753508, 10000000⟩ (QRat.add QRat.one ⟨-507, 10000⟩)).den := QRat.norm_den_pos _ (Nat.mul_pos (by decide) d1)
      have d3 : 0 < (QRat.add (QRat.ofInt 4) (QRat.mul ⟨27753508, 10000000⟩ (QRat.add QRat.one ⟨-507, 10000⟩))).den := QRat.norm_den_pos _ (Nat.mul_pos (by decide) d2)
      have d4 : 0 < (QRat.mul ⟨15323495, 9346056⟩ ⟨15323495, 9346056⟩).den := QRat.norm_den_pos _ (by decide)
      have d5 : 0 < (QRat.mul (QRat.neg ⟨-507, 10000⟩) (QRat.mul ⟨15323495, 9346056⟩ ⟨15323495, 9346056⟩)).den := QRat.norm_den_pos _ (Nat.mul_pos (by decide) d4)
      have d6 : 0 < (QRat.sub (QRat.neg (QRat.add (QRat.ofInt 4) (QRat.mul ⟨27753508, 10000000⟩ (QRat.add QRat.one ⟨-507, 10000⟩))))
                      (QRat.mul (QRat.neg ⟨-507, 10000⟩) (QRat.mul ⟨15323495, 9346056⟩ ⟨15323495, 9346056⟩))).den := QRat.norm_den_pos _ (Nat.mul_pos d3 d5)
      have d7 : 0 < (QRat.mul (QRat.ofInt 2) ⟨32163707191, 15576760000⟩).den := QRat.norm_den_pos _ (by decide)
      have d8 : 0 < (QRat.mul (QRat.mul (QRat.ofInt 2) ⟨32163707191, 15576760000⟩) ⟨15323495, 9346056⟩).den := QRat.norm_den_pos _ (Nat.mul_pos d7 (by decide))
      have d3n : 0 < (QRat.neg (QRat.add (QRat.ofInt 4) (QRat.mul ⟨27753508, 10000000⟩ (QRat.add QRat.one ⟨-507, 10000⟩)))).den := d3
      rw [QRat.toField_add d6 d8, QRat.toField_sub d3n d5, QRat.toField_neg d3, QRat.toField_add (by decide) d2,
          QRat.toField_mul (by decide) d1, QRat.toField_add (by decide) (by decide),
          QRat.toField_mul (by decide) d4, QRat.toField_neg (by decide), QRat.toField_mul (by decide) (by decide),
          QRat.toField_mul d7 (by decide), QRat.toField_mul (by decide) (by decide),
          ← h4K, ← h2K, ← h1K, ← hq_q, ← hc_q, ← hh0_q', ← hr_q, ← hsig_q] at heq
      exact heq
    have htau_eq : taug = twoK K * cSep - rg * (h0g * h0g) := by
      have hok : QRat.beq ⟨11714260059672294997, 170076339216711529920000000⟩
          (QRat.sub (QRat.mul (QRat.ofInt 2) ⟨27753508, 10000000⟩)
            (QRat.mul ⟨32163707191, 15576760000⟩ (QRat.mul ⟨15323495, 9346056⟩ ⟨15323495, 9346056⟩))) = true := by decide
      have heq := QRat.toField_eq_of_beq (K := K) hok
      have d1 : 0 < (QRat.mul (QRat.ofInt 2) ⟨27753508, 10000000⟩).den := QRat.norm_den_pos _ (by decide)
      have d2 : 0 < (QRat.mul ⟨15323495, 9346056⟩ ⟨15323495, 9346056⟩).den := QRat.norm_den_pos _ (by decide)
      have d3 : 0 < (QRat.mul ⟨32163707191, 15576760000⟩ (QRat.mul ⟨15323495, 9346056⟩ ⟨15323495, 9346056⟩)).den := QRat.norm_den_pos _ (Nat.mul_pos (by decide) d2)
      rw [QRat.toField_sub d1 d3, QRat.toField_mul (by decide) (by decide),
          QRat.toField_mul (by decide) d2, QRat.toField_mul (by decide) (by decide),
          ← h2K, ← hc_q, ← hh0_q', ← hr_q, ← htau_q] at heq
      exact heq
    exact gd_all_h_dom_cubic hq0 hb1 hr_pos hsig_pos htau_pos hr_eq hsig_eq htau_eq
  exact ⟨⟨hden_pos, hD_pos, hS11_pos⟩, hc1_gt, hgd_dom⟩

def qL_c3_poly : List Int := [101402000000000000, -42989225797000000, -2440259846377899]
private def qL_c3_leaves : List BernLeaf := [
  { A := 142876869, B := 142876870, L := 100000000, S := 10000000000000000,
    bs := [349988426030757763214554098701261, 349988423532639786967658898783030, 349988421034521808280503852486900] }]
private theorem check_qL_c3 : bernCoverOk qL_c3_poly 142876869 100000000 142876870 100000000 qL_c3_leaves = true := by decide

def qL_r_poly : List Int := [211738198275482000000000000, -94836191551593180677000000, -2689002569557512911834859]
private def qL_r_leaves : List BernLeaf := [
  { A := 142876869, B := 142876870, L := 100000000, S := 10000000000000000,
    bs := [707499411242290204393504787758277318850701, 707499406116284358942513593638239619874230, 707499400990278510802519829960689009062900] }]
private theorem check_qL_r : bernCoverOk qL_r_poly 142876869 100000000 142876870 100000000 qL_r_leaves = true := by decide

def qL_sig_poly : List Int := [-7367896242930649601714000000000000, 11018956056569684502672247729000000, -4102928727075139062924504284630657]
private def qL_sig_leaves : List BernLeaf := [
  { A := 142876869, B := 142876870, L := 100000000, S := 10000000000000000,
    bs := [66473448959891808139607888765659395309813223, 66438183152465640967691253996544282216240290, 66402917340936545068699480164504664838036700] }]
private theorem check_qL_sig : bernCoverOk qL_sig_poly 142876869 100000000 142876870 100000000 qL_sig_leaves = true := by decide

def qL_tau_poly : List Int := [1244537064468721238785548198758000000000000, 2977661311067784840536825019458844037000000, -2693729880801071801963409786621215502160021]
private def qL_tau_leaves : List BernLeaf := [
  { A := 142876869, B := 142876870, L := 100000000, S := 10000000000000000,
    bs := [931702910907872841261968962250939905386285672133619, 695714285160661732380090170347484747313399134679370, 459725656719720742697139576480619802619297095065100] }]
private theorem check_qL_tau : bernCoverOk qL_tau_poly 142876869 100000000 142876870 100000000 qL_tau_leaves = true := by decide

/-- Exact rational left-side refutation at `q_L = -50701/1000000 = -0.050701`:
    1. Constant GD at `h_test = 1639565/1000000` achieves `gdOptSlope q_L h_test > 27753415/10000000`.
    2. Any positive root `h1` of the genus-0 curve `(1 - q_L)*h1^2 + 2*q_L*h1 - 2 = 0` is strictly
       bracketed inside `[142876869/10^8, 142876870/10^8]`, where `c3, r, sig, tau > 0` (certified by
       1-leaf Bernstein), so EVERY admissible `h0 ≥ 0` on the genus-0 curve satisfies
       `period2C1 q_L h0 h1 < 27753415/10000000 < gdOptSlope q_L h_test`!
    Together with `q_crit_period2_right_bound`, this formally certifies `q_crit^(2) ∈ (-0.050701, -0.050700)`! -/
theorem q_crit_period2_left_bound {h1 : K}
    (hh1_pos : 0 < h1)
    (hcurve : (1 - (-(ofNat K 50701 / ofNat K 1000000))) * (h1 * h1) +
              twoK K * (-(ofNat K 50701 / ofNat K 1000000)) * h1 - twoK K = 0) :
    let qL : K := -(ofNat K 50701 / ofNat K 1000000)
    let htest : K := ofNat K 1639565 / ofNat K 1000000
    let cmid : K := ofNat K 27753415 / ofNat K 10000000
    (ofNat K 142876869 / ofNat K 100000000 ≤ h1 ∧ h1 ≤ ofNat K 142876870 / ofNat K 100000000) ∧
    (cmid < gdOptSlope qL htest) ∧
    (0 < evalIPoly K qL_c3_poly h1 ∧ 0 < evalIPoly K qL_r_poly h1 ∧
     0 < evalIPoly K qL_sig_poly h1 ∧ 0 < evalIPoly K qL_tau_poly h1) := by
  intro qL htest cmid
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have h100m : (0 : K) < ofNat K 100000000 := ofNat_pos (by omega)
  -- Helper: (1 - qL)*x^2 + 2*qL*x - 2 is strictly increasing whenever 0 < a < b and 1 ≤ b!
  have hmono : ∀ a b : K, 0 < a → a < b → 1 ≤ b →
      (1 - qL) * (a * a) + twoK K * qL * a - twoK K <
      (1 - qL) * (b * b) + twoK K * qL * b - twoK K := by
    intro a b ha hab hb1
    have hdiff : ((1 - qL) * (b * b) + twoK K * qL * b - twoK K) -
        ((1 - qL) * (a * a) + twoK K * qL * a - twoK K) =
        (b - a) * ((1 - qL) * (b + a) + twoK K * qL) := by
      let c : K := 1 - qL
      change (c * (b * b) + twoK K * qL * b - twoK K) -
          (c * (a * a) + twoK K * qL * a - twoK K) =
          (b - a) * (c * (b + a) + twoK K * qL)
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 neg_mul, neg_add, neg_neg]
      have c1 : -(twoK K) + twoK K = 0 := neg_add_cancel _
      have c2 : c * (b * a) + -(c * (b * a)) = 0 := OrderedField.add_neg_cancel _
      have m1 : b * (c * b) = c * (b * b) := by ac_rfl
      have m2 : b * (c * a) = c * (b * a) := by ac_rfl
      have m3 : a * (c * b) = c * (b * a) := by ac_rfl
      have m4 : a * (c * a) = c * (a * a) := by ac_rfl
      have m5 : b * (twoK K * qL) = twoK K * qL * b := by ac_rfl
      have m6 : a * (twoK K * qL) = twoK K * qL * a := by ac_rfl
      rw [m1, m2, m3, m4, m5, m6]
      have hL :
          c * (b * b) + twoK K * qL * b + -(twoK K) +
            (-(c * (a * a)) + -(twoK K * qL * a) + twoK K) =
          (c * (b * b) + -(c * (a * a)) + twoK K * qL * b + -(twoK K * qL * a)) +
            (-(twoK K) + twoK K) := by ac_rfl
      have hR :
          c * (b * b) + -(c * (b * a)) + (c * (b * a) + -(c * (a * a))) +
            (twoK K * qL * b + -(twoK K * qL * a)) =
          (c * (b * b) + -(c * (a * a)) + twoK K * qL * b + -(twoK K * qL * a)) +
            (c * (b * a) + -(c * (b * a))) := by ac_rfl
      rw [hL, hR, c1, c2, add_zero]
    have hqL_bound : twoK K * (-qL) < 1 - qL := by
      have hm : twoK K * (-qL) * ofNat K 1000000 < (1 - qL) * ofNat K 1000000 := by
        simp only [qL, neg_neg]
        rw [OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt h1m),
            OrderedField.sub_eq_add_neg, neg_neg, right_distrib, OrderedField.one_mul,
            div_mul_cancel _ (ne_of_gt h1m), ← ofNat_two_eq_twoK, ← ofNat_mul, ← ofNat_add]
        exact ofInt_lt_of_lt (K := K) (by decide : (Int.ofNat (2 * 50701) : Int) < Int.ofNat (1000000 + 50701))
      have hsub := sub_pos.mpr hm
      rw [← right_distrib_sub] at hsub
      exact sub_pos.mp (pos_of_mul_pos_left h1m (by rw [OrderedField.mul_comm]; exact hsub))
    have h1mq_pos : 0 < 1 - qL := by
      have hq_neg : 0 < -qL := by simp only [qL, neg_neg]; exact div_pos (ofNat_pos (by omega)) h1m
      rw [OrderedField.sub_eq_add_neg]; exact add_pos OrderedField.zero_lt_one hq_neg
    have hba1 : 1 < b + a := by
      have h := add_lt_add_of_le_of_lt hb1 ha; rw [add_zero] at h; exact h
    have hfac_pos : 0 < (1 - qL) * (b + a) + twoK K * qL := by
      have h1 := mul_lt_mul_of_pos_left hba1 h1mq_pos
      rw [mul_one] at h1
      have h2 := lt_trans hqL_bound h1
      have h3 := sub_pos.mpr h2
      rw [OrderedField.sub_eq_add_neg, mul_neg, neg_neg] at h3
      exact h3
    exact sub_pos.mp (by rw [hdiff]; exact OrderedField.mul_pos (sub_pos.mpr hab) hfac_pos)
  -- Evaluate curve at h1_lo = 142876869/10^8 (< 0) and h1_hi = 142876870/10^8 (> 0):
  have hcurve_eval : ∀ (n : Nat),
      ((1 - qL) * ((ofNat K n / ofNat K 100000000) * (ofNat K n / ofNat K 100000000)) +
       twoK K * qL * (ofNat K n / ofNat K 100000000) - twoK K) *
      (ofNat K 1000000 * (ofNat K 100000000 * ofNat K 100000000)) =
      ofInt K (1050701 * (Int.ofNat n * Int.ofNat n) + 2 * (-50701) * Int.ofNat n * 100000000 -
               2 * (1000000 * (100000000 * 100000000))) := by
    intro n
    have h1mq : (1 - qL) * ofNat K 1000000 = ofInt K 1050701 := by
      simp only [qL, OrderedField.sub_eq_add_neg, neg_neg, right_distrib, OrderedField.one_mul,
                 div_mul_cancel _ (ne_of_gt h1m), ← ofNat_add]; rfl
    have hqsc : qL * ofNat K 1000000 = ofInt K (-50701) := by
      simp only [qL, neg_mul, div_mul_cancel _ (ne_of_gt h1m)]; rfl
    rw [right_distrib_sub, right_distrib]
    have t1 : (1 - qL) * ((ofNat K n / ofNat K 100000000) * (ofNat K n / ofNat K 100000000)) *
        (ofNat K 1000000 * (ofNat K 100000000 * ofNat K 100000000)) =
        ((1 - qL) * ofNat K 1000000) *
          (((ofNat K n / ofNat K 100000000) * ofNat K 100000000) *
           ((ofNat K n / ofNat K 100000000) * ofNat K 100000000)) := by ac_rfl
    have t2 : twoK K * qL * (ofNat K n / ofNat K 100000000) *
        (ofNat K 1000000 * (ofNat K 100000000 * ofNat K 100000000)) =
        twoK K * (qL * ofNat K 1000000) *
          ((ofNat K n / ofNat K 100000000) * ofNat K 100000000) * ofNat K 100000000 := by ac_rfl
    rw [t1, t2, h1mq, hqsc, div_mul_cancel _ (ne_of_gt h100m), ← ofNat_two_eq_twoK]
    simp only [show ∀ k : Nat, ofNat K k = ofInt K (Int.ofNat k) from fun _ => rfl,
               ← ofInt_mul, ← ofInt_add, ← ofInt_sub]; rfl
  have hden_ev : (0 : K) < ofNat K 1000000 * (ofNat K 100000000 * ofNat K 100000000) :=
    OrderedField.mul_pos h1m (OrderedField.mul_pos h100m h100m)
  have hlo_lt0 : (1 - qL) * ((ofNat K 142876869 / ofNat K 100000000) * (ofNat K 142876869 / ofNat K 100000000)) +
      twoK K * qL * (ofNat K 142876869 / ofNat K 100000000) - twoK K < 0 := by
    have hneg : 0 < -(((1 - qL) * ((ofNat K 142876869 / ofNat K 100000000) * (ofNat K 142876869 / ofNat K 100000000)) +
        twoK K * qL * (ofNat K 142876869 / ofNat K 100000000) - twoK K) *
        (ofNat K 1000000 * (ofNat K 100000000 * ofNat K 100000000))) := by
      rw [hcurve_eval 142876869, ← ofInt_neg]; exact ofInt_pos (by decide)
    rw [← neg_mul] at hneg
    have hpos := pos_of_mul_pos_left hden_ev (by rw [OrderedField.mul_comm]; exact hneg)
    exact sub_pos.mp (by rw [zero_sub]; exact hpos)
  have hhi_gt0 : 0 < (1 - qL) * ((ofNat K 142876870 / ofNat K 100000000) * (ofNat K 142876870 / ofNat K 100000000)) +
      twoK K * qL * (ofNat K 142876870 / ofNat K 100000000) - twoK K := by
    apply pos_of_mul_pos_left hden_ev
    rw [OrderedField.mul_comm, hcurve_eval 142876870]
    exact ofInt_pos (by decide)
  have hlo_ge1 : (1 : K) ≤ ofNat K 142876869 / ofNat K 100000000 := by
    have h1 : (1 : K) = ofNat K 100000000 / ofNat K 100000000 := by
      apply mul_right_cancel (ne_of_gt h100m); rw [div_mul_cancel _ (ne_of_gt h100m), OrderedField.one_mul]
    rw [h1, div_le_div_iff h100m h100m, ← ofNat_mul, ← ofNat_mul]
    exact ofInt_le_of_le (K := K) (by decide : (Int.ofNat (100000000 * 100000000) : Int) ≤ Int.ofNat (142876869 * 100000000))
  have hhi_ge1 : (1 : K) ≤ ofNat K 142876870 / ofNat K 100000000 := by
    have h1 : (1 : K) = ofNat K 100000000 / ofNat K 100000000 := by
      apply mul_right_cancel (ne_of_gt h100m); rw [div_mul_cancel _ (ne_of_gt h100m), OrderedField.one_mul]
    rw [h1, div_le_div_iff h100m h100m, ← ofNat_mul, ← ofNat_mul]
    exact ofInt_le_of_le (K := K) (by decide : (Int.ofNat (100000000 * 100000000) : Int) ≤ Int.ofNat (142876870 * 100000000))
  have hh1_lo : ofNat K 142876869 / ofNat K 100000000 ≤ h1 := by
    rcases OrderedField.le_total (ofNat K 142876869 / ofNat K 100000000) h1 with hle | hge
    · exact hle
    · exfalso
      by_cases heq : h1 = ofNat K 142876869 / ofNat K 100000000
      · rw [heq] at hcurve; exact ne_of_lt hlo_lt0 hcurve
      · have hlt : h1 < ofNat K 142876869 / ofNat K 100000000 :=
          (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hge, fun h2 => heq (OrderedField.le_antisymm hge h2)⟩
        have hm := hmono h1 (ofNat K 142876869 / ofNat K 100000000) hh1_pos hlt hlo_ge1
        rw [hcurve] at hm; exact lt_irrefl 0 (lt_trans hm hlo_lt0)
  have hh1_hi : h1 ≤ ofNat K 142876870 / ofNat K 100000000 := by
    rcases OrderedField.le_total h1 (ofNat K 142876870 / ofNat K 100000000) with hle | hge
    · exact hle
    · exfalso
      by_cases heq : h1 = ofNat K 142876870 / ofNat K 100000000
      · rw [heq] at hcurve; exact ne_of_gt hhi_gt0 hcurve
      · have hlt : ofNat K 142876870 / ofNat K 100000000 < h1 :=
          (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hge, fun h2 => heq (OrderedField.le_antisymm h2 hge)⟩
        have hm := hmono (ofNat K 142876870 / ofNat K 100000000) h1
          (div_pos (ofNat_pos (by omega)) h100m) hlt (OrderedField.le_trans hhi_ge1 hge)
        rw [hcurve] at hm; exact lt_irrefl 0 (lt_trans hhi_gt0 hm)
  -- cmid < gdOptSlope qL htest:
  have hgd_gt : cmid < gdOptSlope qL htest := by
    have hnot1 : ¬ htest ≤ 1 := by
      intro hle
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt h1m)
      rw [div_mul_cancel _ (ne_of_gt h1m), OrderedField.one_mul] at hm
      exact not_le_of_lt (ofInt_lt_of_lt (K := K) (by decide : (1000000 : Int) < 1639565)) hm
    unfold gdOptSlope; simp only [hnot1, ↓reduceIte]
    have h1pq : (1 + qL) * ofNat K 1000000 = ofInt K 949299 := by
      simp only [qL, right_distrib, OrderedField.one_mul, neg_mul, div_mul_cancel _ (ne_of_gt h1m)]
      have : (1000000 : Nat) = 949299 + 50701 := rfl
      rw [this, ofNat_add, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]; rfl
    have hqsc : qL * ofNat K 1000000 = ofInt K (-50701) := by
      simp only [qL, neg_mul, div_mul_cancel _ (ne_of_gt h1m)]; rfl
    have hht : htest * ofNat K 1000000 = ofInt K 1639565 := by
      simp only [htest, div_mul_cancel _ (ne_of_gt h1m)]; rfl
    have hden_val : (twoK K - (1 + qL) * htest) * (ofNat K 1000000 * ofNat K 1000000) =
        ofInt K (2 * 1000000 * 1000000 - 949299 * 1639565) := by
      rw [right_distrib_sub]
      have t1 : (1 + qL) * htest * (ofNat K 1000000 * ofNat K 1000000) =
          ((1 + qL) * ofNat K 1000000) * (htest * ofNat K 1000000) := by ac_rfl
      rw [t1, h1pq, hht, ← ofNat_two_eq_twoK]
      simp only [show ∀ k : Nat, ofNat K k = ofInt K (Int.ofNat k) from fun _ => rfl, ← ofInt_mul, ← ofInt_sub]; rfl
    have h1m2 : (0 : K) < ofNat K 1000000 * ofNat K 1000000 := OrderedField.mul_pos h1m h1m
    have hden_pos : 0 < twoK K - (1 + qL) * htest := by
      apply pos_of_mul_pos_left h1m2; rw [OrderedField.mul_comm, hden_val]; exact ofInt_pos (by decide)
    have h10m : (0 : K) < ofNat K 10000000 := ofNat_pos (by omega)
    rw [div_lt_div_iff h10m hden_pos]
    have hnum_val : htest * (ofNat K 4 - twoK K * (1 + qL) * htest + qL * (htest * htest)) *
        (ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000))) =
        ofInt K (1639565 * (4 * 1000000 * 1000000 * 1000000 - 2 * 949299 * 1639565 * 1000000 +
                            (-50701) * (1639565 * 1639565))) := by
      have ha : htest * (ofNat K 4 - twoK K * (1 + qL) * htest + qL * (htest * htest)) *
          (ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000))) =
          (htest * ofNat K 1000000) *
            ((ofNat K 4 - twoK K * (1 + qL) * htest + qL * (htest * htest)) *
              (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000))) := by ac_rfl
      rw [ha, hht, right_distrib, right_distrib_sub]
      have t1 : twoK K * (1 + qL) * htest * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000)) =
          twoK K * ((1 + qL) * ofNat K 1000000) * (htest * ofNat K 1000000) * ofNat K 1000000 := by ac_rfl
      have t2 : qL * (htest * htest) * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000)) =
          (qL * ofNat K 1000000) * ((htest * ofNat K 1000000) * (htest * ofNat K 1000000)) := by ac_rfl
      rw [t1, t2, h1pq, hqsc, hht, ← ofNat_two_eq_twoK]
      simp only [show ∀ k : Nat, ofNat K k = ofInt K (Int.ofNat k) from fun _ => rfl,
                 ← ofInt_mul, ← ofInt_add, ← ofInt_sub]; rfl
    have hS4 : (0 : K) < ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000)) :=
      OrderedField.mul_pos h1m (OrderedField.mul_pos h1m h1m2)
    have hmul :
        (ofNat K 27753415 * (twoK K - (1 + qL) * htest)) *
          (ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000))) <
        (htest * (ofNat K 4 - twoK K * (1 + qL) * htest + qL * (htest * htest)) * ofNat K 10000000) *
          (ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000))) := by
      have hL : (ofNat K 27753415 * (twoK K - (1 + qL) * htest)) *
          (ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000))) =
          ofNat K 27753415 * ((twoK K - (1 + qL) * htest) * (ofNat K 1000000 * ofNat K 1000000)) *
          (ofNat K 1000000 * ofNat K 1000000) := by ac_rfl
      have hR : (htest * (ofNat K 4 - twoK K * (1 + qL) * htest + qL * (htest * htest)) * ofNat K 10000000) *
          (ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000))) =
          (htest * (ofNat K 4 - twoK K * (1 + qL) * htest + qL * (htest * htest)) *
            (ofNat K 1000000 * (ofNat K 1000000 * (ofNat K 1000000 * ofNat K 1000000)))) *
          ofNat K 10000000 := by ac_rfl
      rw [hL, hR, hden_val, hnum_val]
      simp only [show ∀ k : Nat, ofNat K k = ofInt K (Int.ofNat k) from fun _ => rfl, ← ofInt_mul]
      exact ofInt_lt_of_lt (by decide)
    have hsub := sub_pos.mpr hmul
    rw [← right_distrib_sub] at hsub
    exact sub_pos.mp (pos_of_mul_pos_left hS4 (by rw [OrderedField.mul_comm]; exact hsub))
  -- 4 Bernstein positivity certs on [142876869/10^8, 142876870/10^8]:
  have hc3 := bernCover_sound check_qL_c3 hh1_lo hh1_hi
  have hrp := bernCover_sound check_qL_r hh1_lo hh1_hi
  have hsig := bernCover_sound check_qL_sig hh1_lo hh1_hi
  have htau := bernCover_sound check_qL_tau hh1_lo hh1_hi
  exact ⟨⟨hh1_lo, hh1_hi⟩, hgd_gt, ⟨hc3, hrp, hsig, htau⟩⟩


/-! ### Exact Phase-Transition Crossing Polynomial, Resultant Elimination Bridge, Uniqueness & `IVTProperty` `∃!` -/

/-- Exact `3 × 3` Bézout resultant of two cubics in `List Int` (polynomial coefficients in `h1`). -/
def ipolyBezout3 (a3 a2 a1 a0 b3 b2 b1 b0 : List Int) : List Int :=
  let d32 := ipolySub (ipolyMul a3 b2) (ipolyMul a2 b3)
  let d31 := ipolySub (ipolyMul a3 b1) (ipolyMul a1 b3)
  let d30 := ipolySub (ipolyMul a3 b0) (ipolyMul a0 b3)
  let d21 := ipolySub (ipolyMul a2 b1) (ipolyMul a1 b2)
  let d20 := ipolySub (ipolyMul a2 b0) (ipolyMul a0 b2)
  let d10 := ipolySub (ipolyMul a1 b0) (ipolyMul a0 b1)
  let m11 := ipolyAdd d30 d21
  ipolyAdd
    (ipolySub
      (ipolyMul d32 (ipolySub (ipolyMul m11 d10) (ipolyMul d20 d20)))
      (ipolyMul d31 (ipolySub (ipolyMul d31 d10) (ipolyMul d20 d30))))
    (ipolyMul d30 (ipolySub (ipolyMul d31 d20) (ipolyMul m11 d30)))

theorem evalIPoly_ipolyBezout3 {K : Type u} [OrderedField K]
    (a3 a2 a1 a0 b3 b2 b1 b0 : List Int) (x : K) :
    evalIPoly K (ipolyBezout3 a3 a2 a1 a0 b3 b2 b1 b0) x =
      bezout3 (evalIPoly K a3 x) (evalIPoly K a2 x) (evalIPoly K a1 x) (evalIPoly K a0 x)
              (evalIPoly K b3 x) (evalIPoly K b2 x) (evalIPoly K b1 x) (evalIPoly K b0 x) := by
  unfold ipolyBezout3 bezout3 det3
  simp only [evalIPoly_add, evalIPoly_sub, evalIPoly_mul]

/-- Exact integer-scaled rational Horner evaluator: `d^(p.length - 1) * p(n / d)`. -/
def ipolyEvalScaled (p : List Int) (n d : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c * powInt d cs.length + n * ipolyEvalScaled cs n d

theorem evalIPoly_scaled_eq {K : Type u} [OrderedField K] (p : List Int) (n d : Int) (hd : 0 < d) :
    kpow (ofInt K d) (p.length - 1) * evalIPoly K p (ofInt K n / ofInt K d) =
      ofInt K (ipolyEvalScaled p n d) := by
  have hd_ne : ofInt K d ≠ 0 := ne_of_gt (ofInt_pos hd)
  induction p with
  | nil => simp [ipolyEvalScaled, evalIPoly, mul_zero, ofInt_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp [ipolyEvalScaled, evalIPoly, powInt, kpow, mul_zero, add_zero, OrderedField.one_mul]
    | cons c' cs' =>
      change kpow (ofInt K d) (cs'.length + 1) *
          (ofInt K c + (ofInt K n / ofInt K d) * evalIPoly K (c' :: cs') (ofInt K n / ofInt K d)) =
        ofInt K (c * powInt d (cs'.length + 1) + n * ipolyEvalScaled (c' :: cs') n d)
      rw [OrderedField.left_distrib, ofInt_add, ofInt_mul, ofInt_mul, ofInt_powInt,
          OrderedField.mul_comm (kpow (ofInt K d) (cs'.length + 1)) (ofInt K c)]
      have hterm : kpow (ofInt K d) (cs'.length + 1) *
            ((ofInt K n / ofInt K d) * evalIPoly K (c' :: cs') (ofInt K n / ofInt K d)) =
          ofInt K n * (kpow (ofInt K d) ((c' :: cs').length - 1) *
            evalIPoly K (c' :: cs') (ofInt K n / ofInt K d)) := by
        simp only [List.length_cons, Nat.add_sub_cancel, kpow]
        have hre : (ofInt K d * kpow (ofInt K d) cs'.length) *
              ((ofInt K n / ofInt K d) * evalIPoly K (c' :: cs') (ofInt K n / ofInt K d)) =
            (ofInt K d * (ofInt K n / ofInt K d)) *
              (kpow (ofInt K d) cs'.length * evalIPoly K (c' :: cs') (ofInt K n / ofInt K d)) := by ac_rfl
        rw [hre, mul_div_cancel _ hd_ne]
      rw [hterm, ih]

/-- Genus-0 rational parametrization `q(h1) = (h1² - 2) / (h1 * (h1 - 2))`. -/
def genus0Q {K : Type u} [OrderedField K] (h1 : K) : K :=
  (h1 * h1 - twoK K) / (h1 * (h1 - twoK K))

theorem genus0Q_eq_iff {K : Type u} [OrderedField K] {q h1 : K}
    (hh1_ne0 : h1 ≠ 0) (hh1_ne2 : h1 - twoK K ≠ 0) :
    genus0Q h1 = q ↔ (1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K = 0 := by
  have hden_ne : h1 * (h1 - twoK K) ≠ 0 := mul_ne_zero hh1_ne0 hh1_ne2
  unfold genus0Q
  have halg : (h1 * h1 - twoK K) - q * (h1 * (h1 - twoK K)) =
      (1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               OrderedField.one_mul, mul_neg, neg_mul, neg_add, neg_neg]
    have e1 : q * (h1 * twoK K) = twoK K * q * h1 := by ac_rfl
    have e2 : q * (h1 * h1) = q * (h1 * h1) := rfl
    rw [e1]; ac_rfl
  constructor
  · intro heq
    have hm := congrArg (fun t => t * (h1 * (h1 - twoK K))) heq
    rw [div_mul_cancel _ hden_ne] at hm
    rw [← halg, hm, sub_self]
  · intro hzero
    apply mul_right_cancel hden_ne
    rw [div_mul_cancel _ hden_ne]
    rw [← halg] at hzero
    have hadd := congrArg (fun t => t + q * (h1 * (h1 - twoK K))) hzero
    rw [sub_add_cancel, OrderedField.zero_add] at hadd
    exact hadd

/-- `genus0Q` is STRICTLY DECREASING on `(1, 2)` over EVERY `[OrderedField K]`. -/
theorem genus0Q_strictAnti {K : Type u} [OrderedField K] {a b : K}
    (ha1 : 1 < a) (hab : a < b) (hb2 : b < twoK K) :
    genus0Q b < genus0Q a := by
  have ha0 : 0 < a := lt_trans OrderedField.zero_lt_one ha1
  have hb0 : 0 < b := lt_trans ha0 hab
  have ha2_neg : 0 < twoK K - a := sub_pos.mpr (lt_trans hab hb2)
  have hb2_neg : 0 < twoK K - b := sub_pos.mpr hb2
  have hda_ne : a * (a - twoK K) ≠ 0 :=
    mul_ne_zero (ne_of_gt ha0) (fun h => ne_of_gt ha2_neg (by
      have := congrArg (fun t => -t) h
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, neg_zero] at this
      rw [OrderedField.sub_eq_add_neg, OrderedField.add_comm]; exact this))
  have hdb_ne : b * (b - twoK K) ≠ 0 :=
    mul_ne_zero (ne_of_gt hb0) (fun h => ne_of_gt hb2_neg (by
      have := congrArg (fun t => -t) h
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, neg_zero] at this
      rw [OrderedField.sub_eq_add_neg, OrderedField.add_comm]; exact this))
  have hden_pos : 0 < (a * (twoK K - a)) * (b * (twoK K - b)) :=
    OrderedField.mul_pos (OrderedField.mul_pos ha0 ha2_neg) (OrderedField.mul_pos hb0 hb2_neg)
  have hprod_eq : (a * (a - twoK K)) * (b * (b - twoK K)) = (a * (twoK K - a)) * (b * (twoK K - b)) := by
    have ea : a - twoK K = -(twoK K - a) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    have eb : b - twoK K = -(twoK K - b) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [ea, eb, mul_neg, mul_neg, neg_mul_neg]
  have hdiff : (genus0Q a - genus0Q b) * ((a * (a - twoK K)) * (b * (b - twoK K))) =
      twoK K * (b - a) * ((a - 1) * (b - 1) + 1) := by
    unfold genus0Q
    rw [right_distrib_sub]
    have t1 : (a * a - twoK K) / (a * (a - twoK K)) * ((a * (a - twoK K)) * (b * (b - twoK K))) =
        (a * a - twoK K) * (b * (b - twoK K)) := by
      rw [← OrderedField.mul_assoc, div_mul_cancel _ hda_ne]
    have t2 : (b * b - twoK K) / (b * (b - twoK K)) * ((a * (a - twoK K)) * (b * (b - twoK K))) =
        (b * b - twoK K) * (a * (a - twoK K)) := by
      have ha : (b * b - twoK K) / (b * (b - twoK K)) * ((a * (a - twoK K)) * (b * (b - twoK K))) =
          ((b * b - twoK K) / (b * (b - twoK K)) * (b * (b - twoK K))) * (a * (a - twoK K)) := by ac_rfl
      rw [ha, div_mul_cancel _ hdb_ne]
    rw [t1, t2]
    have h2 : twoK K = 1 + 1 := rfl
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               OrderedField.one_mul, mul_one, mul_neg, neg_mul, neg_add, neg_neg]
    have c1 : a * a * (b * b) + -(b * b * (a * a)) = 0 := by
      have e : b * b * (a * a) = a * a * (b * b) := by ac_rfl
      rw [e, OrderedField.add_neg_cancel]
    have c2 : twoK K * (b * twoK K) + -(twoK K * (a * twoK K)) =
        twoK K * b * 1 + twoK K * b * 1 + (-(twoK K * a * 1) + -(twoK K * a * 1)) := by
      have hb2' : twoK K * (b * twoK K) = twoK K * b * 1 + twoK K * b * 1 := by
        have h1 : b * twoK K = b * 1 + b * 1 := by unfold twoK; rw [OrderedField.left_distrib]
        rw [h1, OrderedField.left_distrib, OrderedField.mul_assoc]
      have ha2' : twoK K * (a * twoK K) = twoK K * a * 1 + twoK K * a * 1 := by
        have h1 : a * twoK K = a * 1 + a * 1 := by unfold twoK; rw [OrderedField.left_distrib]
        rw [h1, OrderedField.left_distrib, OrderedField.mul_assoc]
      rw [hb2', ha2', neg_add]
    have c3 : -(twoK K * (b * b)) + twoK K * (a * a) =
        -(twoK K * b * b) + twoK K * a * a := by
      have e1 : twoK K * (b * b) = twoK K * b * b := by ac_rfl
      have e2 : twoK K * (a * a) = twoK K * a * a := by ac_rfl
      rw [e1, e2]
    have e1 : -(a * a * (b * twoK K)) = -(twoK K * a * (a * b)) := by ac_rfl
    have e2 : b * b * (a * twoK K) = twoK K * b * (a * b) := by ac_rfl
    have e3 : twoK K * b * a + -(twoK K * b * a) = 0 := OrderedField.add_neg_cancel _
    have e4 : twoK K * a * b + -(twoK K * a * b) = 0 := OrderedField.add_neg_cancel _
    have e5 : twoK K * b * (a * b) = twoK K * b * (b * a) := by ac_rfl
    have e6 : twoK K * a * (a * b) = twoK K * a * (b * a) := by ac_rfl
    have e7 : twoK K * (a * b) = twoK K * b * a := by ac_rfl
    have hL :
        (a * a * (b * b) + -(twoK K * (b * b)) + (-(a * a * (b * twoK K)) + twoK K * (b * twoK K))) +
        (-(b * b * (a * a)) + twoK K * (a * a) + (b * b * (a * twoK K) + -(twoK K * (a * twoK K)))) =
        (twoK K * b * (a * b) + -(twoK K * a * (a * b)) + (-(twoK K * (b * b)) + twoK K * (a * a)) +
          (twoK K * (b * twoK K) + -(twoK K * (a * twoK K)))) +
        (a * a * (b * b) + -(b * b * (a * a))) := by rw [e1, e2]; ac_rfl
    rw [hL, c1, add_zero, c2, c3]
    have hR :
        (twoK K * b * (a * b) + -(twoK K * a * (a * b)) + (-(twoK K * b * b) + twoK K * a * a) +
          (twoK K * b * 1 + twoK K * b * 1 + (-(twoK K * a * 1) + -(twoK K * a * 1)))) =
        (twoK K * b * (a * b) + -(twoK K * b * a) + -(twoK K * b * b) + twoK K * b + twoK K * b +
          (-(twoK K * a * (a * b)) + twoK K * a * a + twoK K * a * b + -(twoK K * a) + -(twoK K * a))) +
        ((twoK K * b * a + -(twoK K * a * b))) := by
      have hm1 : twoK K * b * 1 = twoK K * b := mul_one _
      have hm2 : twoK K * a * 1 = twoK K * a := mul_one _
      rw [hm1, hm2]
      have hre :
          (twoK K * b * (a * b) + -(twoK K * b * a) + -(twoK K * b * b) + twoK K * b + twoK K * b +
            (-(twoK K * a * (a * b)) + twoK K * a * a + twoK K * a * b + -(twoK K * a) + -(twoK K * a))) +
          (twoK K * b * a + -(twoK K * a * b)) =
          (twoK K * b * (a * b) + -(twoK K * a * (a * b)) + (-(twoK K * b * b) + twoK K * a * a) +
            (twoK K * b + twoK K * b + (-(twoK K * a) + -(twoK K * a)))) +
          ((twoK K * b * a + -(twoK K * b * a)) + (twoK K * a * b + -(twoK K * a * b))) := by ac_rfl
      rw [hre, e3, e4, add_zero, add_zero]
    have hcancel_ab : twoK K * b * a + -(twoK K * a * b) = 0 := by
      have e : twoK K * a * b = twoK K * b * a := by ac_rfl
      rw [e, OrderedField.add_neg_cancel]
    rw [hR, hcancel_ab, add_zero]
    have hRHS :
        twoK K * b * (a * b) + -(twoK K * b * a) + -(twoK K * b * b) + twoK K * b + twoK K * b +
          (-(twoK K * a * (a * b)) + twoK K * a * a + twoK K * a * b + -(twoK K * a) + -(twoK K * a)) =
        (twoK K * b * (a * b) + -(twoK K * a * (a * b)) + (-(twoK K * b * a) + twoK K * a * a) +
          (-(twoK K * b * b) + twoK K * a * b) + (twoK K * b + -(twoK K * a)) +
          (twoK K * b + -(twoK K * a))) := by ac_rfl
    rw [hRHS]; ac_rfl
  have hrhs_pos : 0 < twoK K * (b - a) * ((a - 1) * (b - 1) + 1) :=
    OrderedField.mul_pos (OrderedField.mul_pos twoK_pos (sub_pos.mpr hab))
      (add_pos (OrderedField.mul_pos (sub_pos.mpr ha1) (sub_pos.mpr (lt_trans ha1 hab))) OrderedField.zero_lt_one)
  rw [hprod_eq] at hdiff
  have hsub_pos : 0 < genus0Q a - genus0Q b :=
    pos_of_mul_pos_left hden_pos (by rw [OrderedField.mul_comm, hdiff]; exact hrhs_pos)
  exact sub_pos.mp hsub_pos

-- Exact minimal cubics F_p2(h1, c) and F_gd(q(h1), c) (coefficients in c, each a polynomial in h1):
def phaseFp2_c3 : List Int := [864, -3456, 5040, -2560, -1072, 1888, -832, 128]
def phaseFp2_c2 : List Int := [1296, -5328, 9264, -8688, 4204, -76, -1308, 852, -243, 27]
def phaseFp2_c1 : List Int := [1152, -4224, 7008, -6976, 4528, -1888, 456, -48]
def phaseFp2_c0 : List Int := [256, -1280, 2688, -3072, 2064, -816, 176, -16]

def phaseFgd_c3 : List Int := [16, 48, -8, -104, 0, 88, -16, -24, 8]
def phaseFgd_c2 : List Int := [-16, -160, 256, -64, -28, 16, -56, 52, -13]
def phaseFgd_c1 : List Int := [0, 128, -64, -192, 224, -160, 144, -80, 16]
def phaseFgd_c0 : List Int := [0, 0, -256, 768, -832, 384, -64]

/-- Exact irreducible degree-41 algebraic crossing polynomial `P_cross(h1)` where
    `c_1^(2),*(q(h1)) = c_GD*(q(h1))` forces `P_cross(h1) = 0`. -/
def poly_P_cross : List Int := [14614528, 485490688, 3742400512, -7181074432, -141392171008, 471645757440, 999512850432, -9517111398400, 28774412942336, -61684919330816, 149176381433856, -426867685716992, 1071900173043200, -2066973268361216, 3002518274376960, -3268179744407040, 2581296036262080, -1297977398283648, 120804175492736, 480929424819648, -531043153556960, 333850254918272, -144382079081136, 43950158145760, -8005307840164, -1776063460824, 4328972672768, -4809707672572, 4213896249911, -3037773225562, 1791212909213, -845856807549, 309454776482, -82363800529, 13209111325, 153525246, -800626807, 257051945, -47115000, 5447925, -373248, 11664]

/-- Exact degree-40 formal derivative `P_cross'(h1)`. -/
def poly_dP_cross : List Int := [485490688, 7484801024, -21543223296, -565568684032, 2358228787200, 5997077102592, -66619779788800, 230195303538688, -555164273977344, 1491763814338560, -4695544542886912, 12862802076518400, -26870652488695808, 42035255841277440, -49022696166105600, 41300736580193280, -22065615770822016, 2174475158869248, 9137659071573312, -10620863071139200, 7010855353283712, -3176405739784992, 1010853637352480, -192127388163936, -44401586520600, 112553289491968, -129862107159444, 117989094997508, -88095423541298, 53736387276390, -26221561034019, 9902552847424, -2718005417457, 449109785050, 5373383610, -28822565052, 9510921965, -1790370000, 212469075, -14929920, 478224]

/-- Exact shifted integer polynomial `Q(t) = S * P_cross((1000 + t) / 700)` certifying strict monotonicity. -/
def phase_Q_shift_S : Int := 27854775203976997437618778734105004375000000000000000000000000000000000000000000000000000000000000000000000000000000
def phase_Q_shift : List Int := [-8505544023269725322608640000000000000000000000000000000000000000000000000000000000000000000000000000000000, 60008407891222411994778828800000000000000000000000000000000000000000000000000000000000000000000000000000000, 11612002281235256437022785536000000000000000000000000000000000000000000000000000000000000000000000000000000, 780876572020226661672643461120000000000000000000000000000000000000000000000000000000000000000000000000000, 29379298669075572392619363558400000000000000000000000000000000000000000000000000000000000000000000000000, 658631594884098984789246656000000000000000000000000000000000000000000000000000000000000000000000000000, 5584029574842506157710468879360000000000000000000000000000000000000000000000000000000000000000000000, -133247833728191343325649839744000000000000000000000000000000000000000000000000000000000000000000000, -3640264625385491968719711743168000000000000000000000000000000000000000000000000000000000000000000, -12130080622746645228839642325760000000000000000000000000000000000000000000000000000000000000000, 511631932739727918947332727500800000000000000000000000000000000000000000000000000000000000000, 5199180492154211600214507928512000000000000000000000000000000000000000000000000000000000000, -7323734242715543367336226644800000000000000000000000000000000000000000000000000000000000, -191243651354459124668883365817600000000000000000000000000000000000000000000000000000000, 1111867202857526027482481204080000000000000000000000000000000000000000000000000000000, 4643424536605619429801542222400000000000000000000000000000000000000000000000000000, -14715939263623095119057359270000000000000000000000000000000000000000000000000000, -176087559473925325114239259688000000000000000000000000000000000000000000000000, -595112486971279168158414657920000000000000000000000000000000000000000000000, -709897568677363876743954782800000000000000000000000000000000000000000000, 1595752295979624287333121850000000000000000000000000000000000000000000, 8196358027841064484544877320000000000000000000000000000000000000000, 14017399280446108035470874700000000000000000000000000000000000000, 5325310460532235968066170000000000000000000000000000000000000, -24299828094746532799661217500000000000000000000000000000000, -60425886458396327724648650000000000000000000000000000000, -86942008390188261284671000000000000000000000000000000, -108494263035667668692042500000000000000000000000000, -131557706148125404210643750000000000000000000000, -141261978650675313172625000000000000000000000, -122125599705536954781875000000000000000000, -83169665728349763881250000000000000000, -44942204405082031000000000000000000, -18146067450472018125000000000000, -3190305339272656250000000000, 2628721916500875000000000, 2988098193375625000000, 1596153890281250000, 530889609375000, 111438703125, 13559400, 729]

/-- Exact 1-leaf rational Bernstein positivity certificate for `P_cross'(h1) > 0` on `[10/7, 143/100]`. -/
def phase_dP_leaves : List BernLeaf := [
  { A := 1000, B := 1001, L := 700,
    S := 50621141043113167655358202146404684840920258725000000000000000000000000000000000000000000000000000000000000000000000000000000,
    bs := [76338288145307569192629328712192281804800000000000000000000000000000000000000000000000000000000000000000000000000000000, 77076884958020682180474624527345601400012800000000000000000000000000000000000000000000000000000000000000000000000000000, 77819302439232632665087569189852200405041152000000000000000000000000000000000000000000000000000000000000000000000000000, 78565555720192605672386855845299929090596485120000000000000000000000000000000000000000000000000000000000000000000000000, 79315659977989743018941898148044731682563220480000000000000000000000000000000000000000000000000000000000000000000000000, 80069630435617916921482999639611337785774164689920000000000000000000000000000000000000000000000000000000000000000000000, 80827482362040194476847135772542006839179080753126400000000000000000000000000000000000000000000000000000000000000000000, 81589231072252991025237904779563745259864971947567769600000000000000000000000000000000000000000000000000000000000000000, 82354891927349910407872345113281382772930249801060832256000000000000000000000000000000000000000000000000000000000000000, 83124480334585270128305261487255694810663759327120086297600000000000000000000000000000000000000000000000000000000000000, 83898011747437309424963534464663751402597252476042274314224000000000000000000000000000000000000000000000000000000000000, 84675501665671078260688695846773404947626436006359119924856160000000000000000000000000000000000000000000000000000000000, 85456965635401005233375919542278930283073392445413914660333242240000000000000000000000000000000000000000000000000000000, 86242419249153142410111590832732561795215575089856142847921767724000000000000000000000000000000000000000000000000000000, 87031878145927085085549861621405120556527344888272976271516036664400000000000000000000000000000000000000000000000000000, 87825358011257564463631160944840849556440469319586869420350734355380000000000000000000000000000000000000000000000000000, 88622874577275711260132594268884915291608472519896540237425971153606552960000000000000000000000000000000000000000000000, 89424443622769988221951617363072071790927671027606500691956072111144777484800000000000000000000000000000000000000000000, 90230080973246789557460396275698175781039266878769743645563077052607111249096000000000000000000000000000000000000000000, 91039802500990705270728949490535719996898795284552832174559985767733141086554000000000000000000000000000000000000000000, 91853624125124448390900597055487291196887865431027324309895763786426030672064616000000000000000000000000000000000000000, 92671561811668443086513499600036527636922266928169801722256268933879224748378004546000000000000000000000000000000000000, 93493631573600071653097242914197633537930972377956788659270058605947574430428959842200000000000000000000000000000000000, 94319849470912578360933596303780120173166870153041352522378109413253186409694154800882600000000000000000000000000000000, 95150231610673628148455830366582825535322332353490725618750757320353967069396555205765500000000000000000000000000000000, 95984794147083518145371407196882972600183031495396364969960471948759262399533352198036770250000000000000000000000000000, 96823553281533040008228538309886813024004532979492526059791280262133397068230972626880868997875000000000000000000000000, 97666525262660991049808127715034200673077185814969212993589795785279507952969771069325601266060625000000000000000000000, 98513726386411332142409064430818042058222109131186055853307515884939995248277522229918897780152837500000000000000000000, 99365172996089990373806785139413024539944755966272037184010160091576984229614376816780601655290649531250000000000000000, 100220881482421304433402578383396724431177020598842200294904604717063934104702289237571418785845185073437500000000000000, 101080868283604110704844331406314704412411977534357137668631362262883840958977196571465540045668326838912500000000000000, 101945149885367468040188414071015772450583489283270971303368338246486508637216155289226370862001815564655500000000000000, 102813742821026019189487235831361382234018882477709951436778000919254001746708758407978831049804468824801343750000000000, 103686663671534986858527785999933310993889381775449835050980963762760926309156110480914089337869714947510509875000000000, 104563929065544802366313259001079972052387449094775089204477676166716562673624839914677386458704268785659782863750000000, 105445555679455364872772759317396771262575344440342524089688668770280265345337810068080670192278270440894047962037500000, 106331560237469929146103159758337778255969096891103475808796482451729561186527552428225308259774166130355930929309375000, 107221959511648619838092535768855755846173899796504762880404440431216791871420814762500699693345855224397112886746478125, 108116770321961570234746301956939144651806904063676248583786248139018933194522963047860732570805613486383799420495594275, 109016009536341683448535318990735970024446159237285144779082109415159607410686009296899997359421512438971136627147062544] }]

theorem check_phase_bezout_factorization :
    ipolyEq
      (ipolyBezout3 phaseFp2_c3 phaseFp2_c2 phaseFp2_c1 phaseFp2_c0
                    phaseFgd_c3 phaseFgd_c2 phaseFgd_c1 phaseFgd_c0)
      (ipolyScale (-2048)
        (ipolyMul (ipolyPow [-1, 1] 2)
          (ipolyMul (ipolyPow [-2, 1] 4)
            (ipolyMul [-2, 0, 1] poly_P_cross)))) = true := by decide +kernel

theorem check_phase_dP_eq : ipolyEq poly_dP_cross (ipolyDeriv poly_P_cross) = true := by decide +kernel

theorem check_phase_dP_bern :
    bernCoverOk poly_dP_cross 1000 700 1001 700 phase_dP_leaves = true := by decide +kernel

theorem check_phase_strict_mono :
    polyStrictMonoUnitOk poly_P_cross phase_Q_shift 1000 700 phase_Q_shift_S = true := by decide +kernel

/-- Minimal cubic `F_p2(h1, c)` for the optimal period-2 genus-0 slope `c_1^(2),*(q(h1))`. -/
def evalPhaseFp2 {K : Type u} [OrderedField K] (h1 c : K) : K :=
  evalIPoly K phaseFp2_c3 h1 * (c * (c * c)) + evalIPoly K phaseFp2_c2 h1 * (c * c) +
  evalIPoly K phaseFp2_c1 h1 * c + evalIPoly K phaseFp2_c0 h1

/-- Minimal cubic `F_gd(q(h1), c)` (cleared denominators) for optimal constant GD slope `c_GD*(q(h1))`. -/
def evalPhaseFgd {K : Type u} [OrderedField K] (h1 c : K) : K :=
  evalIPoly K phaseFgd_c3 h1 * (c * (c * c)) + evalIPoly K phaseFgd_c2 h1 * (c * c) +
  evalIPoly K phaseFgd_c1 h1 * c + evalIPoly K phaseFgd_c0 h1

/-- **Algebraic Crossing Bridge Theorem**:
    For ANY `h1 ∈ [10/7, 143/100]` and ANY common slope `c` satisfying both minimal cubics
    `F_p2(h1, c) = 0` and `F_gd(q(h1), c) = 0`, necessarily `P_cross(h1) = 0`! -/
theorem phase_crossing_algebraic_bridge {K : Type u} [OrderedField K] {h1 c : K}
    (hlo : ofInt K 1000 / ofInt K 700 ≤ h1) (hhi : h1 ≤ ofInt K 1001 / ofInt K 700)
    (hFp2 : evalPhaseFp2 h1 c = 0) (hFgd : evalPhaseFgd h1 c = 0) :
    evalIPoly K poly_P_cross h1 = 0 := by
  have hbez : bezout3 (evalIPoly K phaseFp2_c3 h1) (evalIPoly K phaseFp2_c2 h1)
                      (evalIPoly K phaseFp2_c1 h1) (evalIPoly K phaseFp2_c0 h1)
                      (evalIPoly K phaseFgd_c3 h1) (evalIPoly K phaseFgd_c2 h1)
                      (evalIPoly K phaseFgd_c1 h1) (evalIPoly K phaseFgd_c0 h1) = 0 :=
    bezout3_eq_zero_of_common_root hFp2 hFgd
  have hfac := evalIPoly_eq_of_ipolyEq (K := K) check_phase_bezout_factorization h1
  rw [evalIPoly_ipolyBezout3, hbez] at hfac
  simp only [evalIPoly_scale, evalIPoly_mul, evalIPoly_pow] at hfac
  have h700 : (0 : K) < ofInt K 700 := ofInt_pos (by decide)
  have h1lt : (1 : K) < h1 := by
    have h1 : (1 : K) < ofInt K 1000 / ofInt K 700 := by
      have hm : (1 : K) * ofInt K 700 < ofInt K 1000 / ofInt K 700 * ofInt K 700 := by
        rw [OrderedField.one_mul, div_mul_cancel _ (ne_of_gt h700)]
        exact ofInt_lt_of_lt (by decide)
      have hs := sub_pos.mpr hm; rw [← right_distrib_sub] at hs
      exact sub_pos.mp (pos_of_mul_pos_left h700 (by rw [OrderedField.mul_comm]; exact hs))
    exact lt_of_lt_of_le h1 hlo
  have hlt2 : h1 < twoK K := by
    have h2 : ofInt K 1001 / ofInt K 700 < twoK K := by
      have hm : ofInt K 1001 / ofInt K 700 * ofInt K 700 < twoK K * ofInt K 700 := by
        rw [div_mul_cancel _ (ne_of_gt h700), ← ofNat_two_eq_twoK]
        show ofInt K 1001 < ofInt K 2 * ofInt K 700
        rw [← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
      have hs := sub_pos.mpr hm; rw [← right_distrib_sub] at hs
      exact sub_pos.mp (pos_of_mul_pos_left h700 (by rw [OrderedField.mul_comm]; exact hs))
    exact lt_of_le_of_lt hhi h2
  have hsq2 : twoK K < h1 * h1 := by
    have h0 : (0 : K) < ofInt K 1000 / ofInt K 700 := div_pos (ofInt_pos (by decide)) h700
    have hle_sq : (ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) ≤ h1 * h1 :=
      OrderedField.le_trans
        (mul_le_mul_of_nonneg_right hlo (le_of_lt h0))
        (mul_le_mul_of_nonneg_left hlo (OrderedField.le_trans (le_of_lt h0) hlo))
    have h2lt : twoK K < (ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) := by
      have hd := OrderedField.mul_pos h700 h700
      have hm : twoK K * (ofInt K 700 * ofInt K 700) <
          (ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) * (ofInt K 700 * ofInt K 700) := by
        have hR : (ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) * (ofInt K 700 * ofInt K 700) =
            ((ofInt K 1000 / ofInt K 700) * ofInt K 700) * ((ofInt K 1000 / ofInt K 700) * ofInt K 700) := by ac_rfl
        rw [hR, div_mul_cancel _ (ne_of_gt h700), ← ofNat_two_eq_twoK]
        show ofInt K 2 * (ofInt K 700 * ofInt K 700) < ofInt K 1000 * ofInt K 1000
        rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
      have hs := sub_pos.mpr hm; rw [← right_distrib_sub] at hs
      exact sub_pos.mp (pos_of_mul_pos_left hd (by rw [OrderedField.mul_comm]; exact hs))
    exact lt_of_lt_of_le h2lt hle_sq
  have hf1_ne : evalIPoly K [-1, 1] h1 ≠ 0 := by
    have heq : evalIPoly K [-1, 1] h1 = h1 - 1 := by
      show ofInt K (-1) + h1 * (ofInt K 1 + h1 * 0) = h1 - 1
      rw [mul_zero, add_zero, ofInt_one, mul_one, ofInt_neg, ofInt_one, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg]
    rw [heq]; exact ne_of_gt (sub_pos.mpr h1lt)
  have hf2_ne : evalIPoly K [-2, 1] h1 ≠ 0 := by
    have heq : evalIPoly K [-2, 1] h1 = -(twoK K - h1) := by
      show ofInt K (-2) + h1 * (ofInt K 1 + h1 * 0) = -(twoK K - h1)
      rw [mul_zero, add_zero, ofInt_one, mul_one, ofInt_neg, show ofInt K 2 = twoK K from ofNat_two_eq_twoK]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm]
    rw [heq]; intro h; have h2 := congrArg (fun t => -t) h; rw [neg_neg, neg_zero] at h2
    exact ne_of_gt (sub_pos.mpr hlt2) h2
  have hf3_ne : evalIPoly K [-2, 0, 1] h1 ≠ 0 := by
    have heq : evalIPoly K [-2, 0, 1] h1 = h1 * h1 - twoK K := by
      show ofInt K (-2) + h1 * (ofInt K 0 + h1 * (ofInt K 1 + h1 * 0)) = h1 * h1 - twoK K
      rw [mul_zero, add_zero, ofInt_one, mul_one, ofInt_zero, OrderedField.zero_add,
          ofInt_neg, show ofInt K 2 = twoK K from ofNat_two_eq_twoK, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg]
    rw [heq]; exact ne_of_gt (sub_pos.mpr hsq2)
  have h2048_ne : ofInt K (-2048) ≠ 0 := by
    intro h; have h2 := congrArg (fun t => -t) h; rw [← ofInt_neg, neg_zero] at h2
    exact ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < 2048)) h2
  have hpow_ne : ∀ (a : K) (n : Nat), a ≠ 0 → kpow a n ≠ 0 := by
    intro a n ha; induction n with
    | zero => exact ne_of_gt OrderedField.zero_lt_one
    | succ m ih => rw [kpow_succ]; exact mul_ne_zero ha ih
  have hpre_ne : ofInt K (-2048) * (kpow (evalIPoly K [-1, 1] h1) 2 *
      (kpow (evalIPoly K [-2, 1] h1) 4 * evalIPoly K [-2, 0, 1] h1)) ≠ 0 :=
    mul_ne_zero h2048_ne (mul_ne_zero (hpow_ne _ 2 hf1_ne) (mul_ne_zero (hpow_ne _ 4 hf2_ne) hf3_ne))
  have hre : ofInt K (-2048) * (kpow (evalIPoly K [-1, 1] h1) 2 *
      (kpow (evalIPoly K [-2, 1] h1) 4 * (evalIPoly K [-2, 0, 1] h1 * evalIPoly K poly_P_cross h1))) =
      (ofInt K (-2048) * (kpow (evalIPoly K [-1, 1] h1) 2 *
        (kpow (evalIPoly K [-2, 1] h1) 4 * evalIPoly K [-2, 0, 1] h1))) * evalIPoly K poly_P_cross h1 := by ac_rfl
  rw [hre] at hfac
  have h0 := hfac.symm
  rw [← mul_zero (ofInt K (-2048) * (kpow (evalIPoly K [-1, 1] h1) 2 *
      (kpow (evalIPoly K [-2, 1] h1) 4 * evalIPoly K [-2, 0, 1] h1)))] at h0
  rw [OrderedField.mul_comm _ (evalIPoly K poly_P_cross h1), OrderedField.mul_comm _ 0] at h0
  exact mul_right_cancel hpre_ne h0

/-- Exact 1-leaf Bernstein derivative positivity `P_cross'(h1) > 0` on `[10/7, 143/100]`. -/
theorem phase_dP_cross_pos {K : Type u} [OrderedField K] {h1 : K}
    (hlo : ofInt K 1000 / ofInt K 700 ≤ h1) (hhi : h1 ≤ ofInt K 1001 / ofInt K 700) :
    0 < evalIPoly K poly_dP_cross h1 :=
  bernCover_sound check_phase_dP_bern hlo hhi

/-- **Strict Monotonicity of `P_cross` on `[10/7, 143/100]` over EVERY `[OrderedField K]`**:
    purely algebraic proof (zero MVT / zero calculus!) proving uniqueness of the crossing root. -/
theorem phase_P_cross_strictMono {K : Type u} [OrderedField K] {x y : K}
    (hx : ofInt K 1000 / ofInt K 700 ≤ x) (hxy : x < y) (hy : y ≤ ofInt K 1001 / ofInt K 700) :
    evalIPoly K poly_P_cross x < evalIPoly K poly_P_cross y :=
  evalIPoly_strictMono_unit check_phase_strict_mono hx hxy hy

/-- Exact rational endpoint signs of `P_cross` on the inner bracket `[14287685/10^7, 14287686/10^7] ⊂ [10/7, 143/100]`
    whose genus-0 images lie strictly inside `(q_L, q_R) = (-50701/1000000, -507/10000)`. -/
theorem phase_P_cross_inner_endpoints {K : Type u} [OrderedField K] :
    let h_lo : K := ofInt K 14287685 / ofInt K 10000000
    let h_hi : K := ofInt K 14287686 / ofInt K 10000000
    let qL : K := -(ofNat K 50701 / ofNat K 1000000)
    let qR : K := -(ofNat K 507 / ofNat K 10000)
    (ofInt K 1000 / ofInt K 700 ≤ h_lo ∧ h_lo < h_hi ∧ h_hi ≤ ofInt K 1001 / ofInt K 700) ∧
    (qL < genus0Q h_hi ∧ genus0Q h_hi < genus0Q h_lo ∧ genus0Q h_lo < qR) ∧
    (evalIPoly K poly_P_cross h_lo < 0 ∧ 0 < evalIPoly K poly_P_cross h_hi) := by
  intro h_lo h_hi qL qR
  have h700 : (0 : K) < ofInt K 700 := ofInt_pos (by decide)
  have h10m : (0 : K) < ofInt K 10000000 := ofInt_pos (by decide)
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h_in1 : ofInt K 1000 / ofInt K 700 ≤ h_lo := by
    rw [div_le_div_iff h700 h10m, ← ofInt_mul, ← ofInt_mul]
    exact ofInt_le_of_le (by decide)
  have h_in2 : h_lo < h_hi := by
    rw [div_lt_div_iff h10m h10m, ← ofInt_mul, ← ofInt_mul]
    exact ofInt_lt_of_lt (by decide)
  have h_in3 : h_hi ≤ ofInt K 1001 / ofInt K 700 := by
    rw [div_le_div_iff h10m h700, ← ofInt_mul, ← ofInt_mul]
    exact ofInt_le_of_le (by decide)
  have hlo_gt1 : (1 : K) < h_lo := by
    have h1 : (1 : K) = ofInt K 10000000 / ofInt K 10000000 := by
      apply mul_right_cancel (ne_of_gt h10m); rw [div_mul_cancel _ (ne_of_gt h10m), OrderedField.one_mul]
    rw [h1, div_lt_div_iff h10m h10m, ← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
  have hhi_lt2 : h_hi < twoK K := by
    have h2 : twoK K = ofInt K 20000000 / ofInt K 10000000 := by
      apply mul_right_cancel (ne_of_gt h10m); rw [div_mul_cancel _ (ne_of_gt h10m), ← ofNat_two_eq_twoK]
      show ofInt K 2 * ofInt K 10000000 = ofInt K 20000000; rw [← ofInt_mul]; rfl
    rw [h2, div_lt_div_iff h10m h10m, ← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
  have hq_anti : genus0Q h_hi < genus0Q h_lo := genus0Q_strictAnti hlo_gt1 h_in2 hhi_lt2
  -- Helper for genus0Q (n / 10^7) when denominator is nonzero:
  have hq_eval : ∀ (n : Int), ofInt K (n * (n - 2 * 10000000)) ≠ 0 →
      genus0Q (ofInt K n / ofInt K 10000000) =
        ofInt K (n * n - 2 * 10000000 * 10000000) / ofInt K (n * (n - 2 * 10000000)) := by
    intro n hdz
    unfold genus0Q
    have hd2 : ofInt K 10000000 * ofInt K 10000000 ≠ (0 : K) := ne_of_gt (OrderedField.mul_pos h10m h10m)
    have hnum : (ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000) - twoK K) *
        (ofInt K 10000000 * ofInt K 10000000) = ofInt K (n * n - 2 * 10000000 * 10000000) := by
      rw [right_distrib_sub]
      have t1 : (ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000)) *
          (ofInt K 10000000 * ofInt K 10000000) =
          ((ofInt K n / ofInt K 10000000) * ofInt K 10000000) *
          ((ofInt K n / ofInt K 10000000) * ofInt K 10000000) := by ac_rfl
      rw [t1, div_mul_cancel _ (ne_of_gt h10m), ← ofNat_two_eq_twoK]
      show ofInt K n * ofInt K n - ofInt K 2 * (ofInt K 10000000 * ofInt K 10000000) = _
      rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul, ← ofInt_sub]; rfl
    have hden : (ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000 - twoK K)) *
        (ofInt K 10000000 * ofInt K 10000000) = ofInt K (n * (n - 2 * 10000000)) := by
      have t1 : (ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000 - twoK K)) *
          (ofInt K 10000000 * ofInt K 10000000) =
          ((ofInt K n / ofInt K 10000000) * ofInt K 10000000) *
          ((ofInt K n / ofInt K 10000000 - twoK K) * ofInt K 10000000) := by ac_rfl
      rw [t1, right_distrib_sub, div_mul_cancel _ (ne_of_gt h10m), ← ofNat_two_eq_twoK]
      show ofInt K n * (ofInt K n - ofInt K 2 * ofInt K 10000000) = _
      rw [← ofInt_mul, ← ofInt_sub, ← ofInt_mul]
    have hdz2 : ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000 - twoK K) ≠ 0 := by
      intro h; apply hdz; rw [← hden, h, zero_mul]
    rw [div_eq_div_iff hdz2 hdz]
    apply mul_right_cancel hd2
    have hL : (ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000) - twoK K) *
        ofInt K (n * (n - 2 * 10000000)) * (ofInt K 10000000 * ofInt K 10000000) =
        ((ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000) - twoK K) *
          (ofInt K 10000000 * ofInt K 10000000)) * ofInt K (n * (n - 2 * 10000000)) := by ac_rfl
    have hR : ofInt K (n * n - 2 * 10000000 * 10000000) *
        (ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000 - twoK K)) *
        (ofInt K 10000000 * ofInt K 10000000) =
        ofInt K (n * n - 2 * 10000000 * 10000000) *
        ((ofInt K n / ofInt K 10000000 * (ofInt K n / ofInt K 10000000 - twoK K)) *
          (ofInt K 10000000 * ofInt K 10000000)) := by ac_rfl
    rw [hL, hR, hnum, hden]
  have hqL_lt : qL < genus0Q h_hi := by
    have hd1 : ofInt K (14287686 * (14287686 - 2 * 10000000)) ≠ (0 : K) := by
      intro h; have h2 := congrArg (fun t => -t) h; rw [← ofInt_neg, neg_zero] at h2
      exact ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < -(14287686 * (14287686 - 2 * 10000000)))) h2
    rw [hq_eval 14287686 hd1]
    have hflip : ofInt K (14287686 * 14287686 - 2 * 10000000 * 10000000) /
        ofInt K (14287686 * (14287686 - 2 * 10000000)) =
        ofInt K (-(14287686 * 14287686 - 2 * 10000000 * 10000000)) /
        ofInt K (-(14287686 * (14287686 - 2 * 10000000))) := by
      have hd2 : ofInt K (-(14287686 * (14287686 - 2 * 10000000))) ≠ (0 : K) :=
        ne_of_gt (ofInt_pos (by decide))
      rw [div_eq_div_iff hd1 hd2, ofInt_neg, ofInt_neg, mul_neg, neg_mul]
    rw [hflip]
    have hqL_eq : qL = ofInt K (-50701) / ofInt K 1000000 := by
      simp only [qL, ofInt_neg, neg_div (ne_of_gt h1m)]; rfl
    rw [hqL_eq, div_lt_div_iff (ofInt_pos (by decide)) (ofInt_pos (by decide)), ← ofInt_mul, ← ofInt_mul]
    exact ofInt_lt_of_lt (by decide)
  have hqR_gt : genus0Q h_lo < qR := by
    have hd1 : ofInt K (14287685 * (14287685 - 2 * 10000000)) ≠ (0 : K) := by
      intro h; have h2 := congrArg (fun t => -t) h; rw [← ofInt_neg, neg_zero] at h2
      exact ne_of_gt (ofInt_pos (K := K) (by decide : (0 : Int) < -(14287685 * (14287685 - 2 * 10000000)))) h2
    rw [hq_eval 14287685 hd1]
    have hflip : ofInt K (14287685 * 14287685 - 2 * 10000000 * 10000000) /
        ofInt K (14287685 * (14287685 - 2 * 10000000)) =
        ofInt K (-(14287685 * 14287685 - 2 * 10000000 * 10000000)) /
        ofInt K (-(14287685 * (14287685 - 2 * 10000000))) := by
      have hd2 : ofInt K (-(14287685 * (14287685 - 2 * 10000000))) ≠ (0 : K) :=
        ne_of_gt (ofInt_pos (by decide))
      rw [div_eq_div_iff hd1 hd2, ofInt_neg, ofInt_neg, mul_neg, neg_mul]
    rw [hflip]
    have hqR_eq : qR = ofInt K (-507) / ofInt K 10000 := by
      simp only [qR, ofInt_neg, neg_div (ne_of_gt h10k)]; rfl
    rw [hqR_eq, div_lt_div_iff (ofInt_pos (by decide)) (ofInt_pos (by decide)), ← ofInt_mul, ← ofInt_mul]
    exact ofInt_lt_of_lt (by decide)
  -- Endpoint signs via evalIPoly_scaled_eq + pure-kernel `decide +kernel`:
  have hP_lo_neg : evalIPoly K poly_P_cross h_lo < 0 := by
    have hsc := evalIPoly_scaled_eq (K := K) poly_P_cross 14287685 10000000 (by decide)
    have hneg : 0 < -(ofInt K (ipolyEvalScaled poly_P_cross 14287685 10000000)) := by
      rw [← ofInt_neg]; exact ofInt_pos (by decide +kernel)
    rw [← hsc, ← mul_neg] at hneg
    have hp := pos_of_mul_pos_left (kpow_pos h10m (poly_P_cross.length - 1)) hneg
    exact sub_pos.mp (by rw [zero_sub]; exact hp)
  have hP_hi_pos : 0 < evalIPoly K poly_P_cross h_hi := by
    have hsc := evalIPoly_scaled_eq (K := K) poly_P_cross 14287686 10000000 (by decide)
    have hpos : 0 < ofInt K (ipolyEvalScaled poly_P_cross 14287686 10000000) := ofInt_pos (by decide +kernel)
    rw [← hsc] at hpos
    exact pos_of_mul_pos_left (kpow_pos h10m (poly_P_cross.length - 1)) hpos
  exact ⟨⟨h_in1, h_in2, h_in3⟩, ⟨hqL_lt, hq_anti, hqR_gt⟩, ⟨hP_lo_neg, hP_hi_pos⟩⟩

/-- Every positive genus-0 point `(q, h1)` with `q ∈ [q_L, q_R]` satisfies `h1 ∈ (10/7, 143/100)`. -/
theorem genus0_h1_in_mono_interval {K : Type u} [OrderedField K] {q h1 : K}
    (hqL : -(ofNat K 50701 / ofNat K 1000000) ≤ q)
    (hqR : q ≤ -(ofNat K 507 / ofNat K 10000))
    (hh1_pos : 0 < h1)
    (hcurve : (1 - q) * (h1 * h1) + twoK K * q * h1 - twoK K = 0) :
    ofInt K 1000 / ofInt K 700 ≤ h1 ∧ h1 ≤ ofInt K 1001 / ofInt K 700 := by
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h700 : (0 : K) < ofInt K 700 := ofInt_pos (by decide)
  have hq_neg : q < 0 := by
    have hR0 : -(ofNat K 507 / ofNat K 10000) < 0 :=
      sub_pos.mp (by rw [zero_sub, neg_neg]; exact div_pos (ofNat_pos (by omega)) h10k)
    exact lt_of_le_of_lt hqR hR0
  have h1mq_pos : 0 < 1 - q := by
    rw [OrderedField.sub_eq_add_neg]
    have hnq : 0 < -q := by
      have h := sub_pos.mpr hq_neg; rw [zero_sub] at h; exact h
    exact add_pos OrderedField.zero_lt_one hnq
  -- Strict monotonicity of f_q(x) = (1-q)x^2 + 2qx - 2 for x ≥ 1 (since 2(1-q) + 2q = 2 > 0!):
  have hf_mono : ∀ a b : K, 0 < a → a < b → 1 ≤ b →
      (1 - q) * (a * a) + twoK K * q * a - twoK K <
      (1 - q) * (b * b) + twoK K * q * b - twoK K := by
    intro a b ha hab hb1
    have hdiff : ((1 - q) * (b * b) + twoK K * q * b - twoK K) -
        ((1 - q) * (a * a) + twoK K * q * a - twoK K) =
        (b - a) * ((1 - q) * (b + a) + twoK K * q) := by
      let c : K := 1 - q
      change (c * (b * b) + twoK K * q * b - twoK K) - (c * (a * a) + twoK K * q * a - twoK K) =
          (b - a) * (c * (b + a) + twoK K * q)
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, neg_mul, neg_add, neg_neg]
      have c1 : -(twoK K) + twoK K = 0 := neg_add_cancel _
      have c2 : c * (b * a) + -(c * (b * a)) = 0 := OrderedField.add_neg_cancel _
      have m1 : b * (c * b) = c * (b * b) := by ac_rfl
      have m2 : b * (c * a) = c * (b * a) := by ac_rfl
      have m3 : a * (c * b) = c * (b * a) := by ac_rfl
      have m4 : a * (c * a) = c * (a * a) := by ac_rfl
      have m5 : b * (twoK K * q) = twoK K * q * b := by ac_rfl
      have m6 : a * (twoK K * q) = twoK K * q * a := by ac_rfl
      rw [m1, m2, m3, m4, m5, m6]
      have hL : c * (b * b) + twoK K * q * b + -(twoK K) + (-(c * (a * a)) + -(twoK K * q * a) + twoK K) =
          (c * (b * b) + -(c * (a * a)) + twoK K * q * b + -(twoK K * q * a)) + (-(twoK K) + twoK K) := by ac_rfl
      have hR : c * (b * b) + -(c * (b * a)) + (c * (b * a) + -(c * (a * a))) +
          (twoK K * q * b + -(twoK K * q * a)) =
          (c * (b * b) + -(c * (a * a)) + twoK K * q * b + -(twoK K * q * a)) +
          (c * (b * a) + -(c * (b * a))) := by ac_rfl
      rw [hL, hR, c1, c2, add_zero]
    have hq_ge : -(1 / twoK K) < q := by
      have h1 : -(1 / twoK K) < -(ofNat K 50701 / ofNat K 1000000) := by
        have hp : ofNat K 50701 / ofNat K 1000000 < 1 / twoK K := by
          rw [div_lt_div_iff h1m twoK_pos, OrderedField.one_mul, ← ofNat_two_eq_twoK, ← ofNat_mul]
          exact ofInt_lt_of_lt (K := K) (by decide : (Int.ofNat (50701 * 2) : Int) < Int.ofNat 1000000)
        have hsub := sub_pos.mpr hp
        exact sub_pos.mp (by simp only [OrderedField.sub_eq_add_neg, neg_neg, OrderedField.add_comm] at hsub ⊢; exact hsub)
      exact lt_of_lt_of_le h1 hqL
    have hba1 : 1 < b + a := by have h := add_lt_add_of_le_of_lt hb1 ha; rw [add_zero] at h; exact h
    have hfac_pos : 0 < (1 - q) * (b + a) + twoK K * q := by
      have h1 := mul_lt_mul_of_pos_left hba1 h1mq_pos; rw [mul_one] at h1
      have h2 : 0 < (1 - q) + twoK K * q := by
        have heq : (1 - q) + twoK K * q = 1 + q := by
          unfold twoK; simp only [OrderedField.sub_eq_add_neg, right_distrib, OrderedField.one_mul]
          have hc : -q + q = 0 := neg_add_cancel _
          have hre : 1 + -q + (q + q) = 1 + q + (-q + q) := by ac_rfl
          rw [hre, hc, add_zero]
        rw [heq]
        have h3 : -(1 : K) < q := lt_trans (by
          have hp : (1 / twoK K : K) < 1 := by
            have h1' : (1 : K) = twoK K / twoK K := by
              apply mul_right_cancel (ne_of_gt twoK_pos); rw [div_mul_cancel _ (ne_of_gt twoK_pos), OrderedField.one_mul]
            conv => rhs; rw [h1']
            rw [div_lt_div_iff twoK_pos twoK_pos, OrderedField.one_mul]
            have hlt12 : (1 : K) < twoK K := by
              unfold twoK
              have h := add_lt_add_of_le_of_lt (OrderedField.le_refl (1 : K)) OrderedField.zero_lt_one
              rw [add_zero] at h; exact h
            have hm := mul_lt_mul_of_pos_right hlt12 twoK_pos
            rw [OrderedField.one_mul] at hm; exact hm
          have hs := sub_pos.mpr hp
          exact sub_pos.mp (by simp only [OrderedField.sub_eq_add_neg, neg_neg, OrderedField.add_comm] at hs ⊢; exact hs)) hq_ge
        have h4 := sub_pos.mpr h3; rw [OrderedField.sub_eq_add_neg, neg_neg, OrderedField.add_comm] at h4; exact h4
      exact lt_trans h2 (add_lt_add_of_lt_of_le h1 (OrderedField.le_refl _))
    exact sub_pos.mp (by rw [hdiff]; exact OrderedField.mul_pos (sub_pos.mpr hab) hfac_pos)
  -- At x_lo = 1000/700 = 10/7: (1-q)x^2 + 2qx - 2 = (x^2 - 2) - q*x*(x - 2) = 2/49 + q*(40/49) < 0 since q ≤ -507/10000 < -1/20!
  have hxlo_lt0 : (1 - q) * ((ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700)) +
      twoK K * q * (ofInt K 1000 / ofInt K 700) - twoK K < 0 := by
    have hsplit : (1 - q) * ((ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700)) +
        twoK K * q * (ofInt K 1000 / ofInt K 700) - twoK K =
        ((ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) - twoK K) +
        q * ((ofInt K 1000 / ofInt K 700) * (twoK K - ofInt K 1000 / ofInt K 700)) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 OrderedField.one_mul, mul_neg, neg_mul]; ac_rfl
    rw [hsplit]
    have hfac_pos : (0 : K) < (ofInt K 1000 / ofInt K 700) * (twoK K - ofInt K 1000 / ofInt K 700) := by
      apply OrderedField.mul_pos (div_pos (ofInt_pos (by decide)) h700)
      apply sub_pos.mpr
      have h2 : twoK K = ofInt K 1400 / ofInt K 700 := by
        apply mul_right_cancel (ne_of_gt h700); rw [div_mul_cancel _ (ne_of_gt h700), ← ofNat_two_eq_twoK]
        show ofInt K 2 * ofInt K 700 = ofInt K 1400; rw [← ofInt_mul]; rfl
      rw [h2, div_lt_div_iff h700 h700, ← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
    have hle := OrderedField.add_le_add_left (mul_le_mul_of_nonneg_right hqR (le_of_lt hfac_pos))
      ((ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) - twoK K)
    apply lt_of_le_of_lt hle
    have hscale : (0 : K) < ofInt K 700 * ofInt K 700 * ofInt K 10000 :=
      OrderedField.mul_pos (OrderedField.mul_pos h700 h700) (ofInt_pos (by decide))
    have hneg : 0 < -((((ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) - twoK K) +
        -(ofNat K 507 / ofNat K 10000) *
          ((ofInt K 1000 / ofInt K 700) * (twoK K - ofInt K 1000 / ofInt K 700))) *
        (ofInt K 700 * ofInt K 700 * ofInt K 10000)) := by
      rw [right_distrib, right_distrib_sub]
      have t1 : (ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) *
          (ofInt K 700 * ofInt K 700 * ofInt K 10000) = ofInt K (1000 * 1000 * 10000) := by
        have ha : (ofInt K 1000 / ofInt K 700) * (ofInt K 1000 / ofInt K 700) *
            (ofInt K 700 * ofInt K 700 * ofInt K 10000) =
            ((ofInt K 1000 / ofInt K 700) * ofInt K 700) * ((ofInt K 1000 / ofInt K 700) * ofInt K 700) *
            ofInt K 10000 := by ac_rfl
        rw [ha, div_mul_cancel _ (ne_of_gt h700), ← ofInt_mul, ← ofInt_mul]
      have t2 : twoK K * (ofInt K 700 * ofInt K 700 * ofInt K 10000) = ofInt K (2 * (700 * 700 * 10000)) := by
        rw [← ofNat_two_eq_twoK]
        show ofInt K 2 * (ofInt K 700 * ofInt K 700 * ofInt K 10000) = _
        rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]
      have t3 : -(ofNat K 507 / ofNat K 10000) *
          ((ofInt K 1000 / ofInt K 700) * (twoK K - ofInt K 1000 / ofInt K 700)) *
          (ofInt K 700 * ofInt K 700 * ofInt K 10000) = ofInt K ((-507) * (1000 * (2 * 700 - 1000))) := by
        have ha : -(ofNat K 507 / ofNat K 10000) *
            ((ofInt K 1000 / ofInt K 700) * (twoK K - ofInt K 1000 / ofInt K 700)) *
            (ofInt K 700 * ofInt K 700 * ofInt K 10000) =
            (-(ofNat K 507 / ofNat K 10000) * ofNat K 10000) *
            (((ofInt K 1000 / ofInt K 700) * ofInt K 700) *
             ((twoK K - ofInt K 1000 / ofInt K 700) * ofInt K 700)) := by
          show _ = (-(ofNat K 507 / ofNat K 10000) * ofInt K 10000) * _; ac_rfl
        rw [ha, neg_mul, div_mul_cancel _ (ne_of_gt h10k), div_mul_cancel _ (ne_of_gt h700),
            right_distrib_sub, div_mul_cancel _ (ne_of_gt h700), ← ofNat_two_eq_twoK]
        show -(ofInt K 507) * (ofInt K 1000 * (ofInt K 2 * ofInt K 700 - ofInt K 1000)) = _
        rw [← ofInt_neg, ← ofInt_mul, ← ofInt_sub, ← ofInt_mul, ← ofInt_mul]
      rw [t1, t2, t3, ← ofInt_sub, ← ofInt_add, ← ofInt_neg]
      exact ofInt_pos (by decide)
    rw [← neg_mul] at hneg
    have hp := pos_of_mul_pos_left hscale (by rw [OrderedField.mul_comm]; exact hneg)
    exact sub_pos.mp (by rw [zero_sub]; exact hp)
  -- At x_hi = 1001/700: (1-q)x^2 + 2qx - 2 > 0 since q ≥ -50701/1000000 > q(1001/700)!
  have hxhi_gt0 : 0 < (1 - q) * ((ofInt K 1001 / ofInt K 700) * (ofInt K 1001 / ofInt K 700)) +
      twoK K * q * (ofInt K 1001 / ofInt K 700) - twoK K := by
    have hsplit : (1 - q) * ((ofInt K 1001 / ofInt K 700) * (ofInt K 1001 / ofInt K 700)) +
        twoK K * q * (ofInt K 1001 / ofInt K 700) - twoK K =
        ((ofInt K 1001 / ofInt K 700) * (ofInt K 1001 / ofInt K 700) - twoK K) +
        q * ((ofInt K 1001 / ofInt K 700) * (twoK K - ofInt K 1001 / ofInt K 700)) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 OrderedField.one_mul, mul_neg, neg_mul]; ac_rfl
    rw [hsplit]
    have hfac_pos : (0 : K) < (ofInt K 1001 / ofInt K 700) * (twoK K - ofInt K 1001 / ofInt K 700) := by
      apply OrderedField.mul_pos (div_pos (ofInt_pos (by decide)) h700)
      apply sub_pos.mpr
      have h2 : twoK K = ofInt K 1400 / ofInt K 700 := by
        apply mul_right_cancel (ne_of_gt h700); rw [div_mul_cancel _ (ne_of_gt h700), ← ofNat_two_eq_twoK]
        show ofInt K 2 * ofInt K 700 = ofInt K 1400; rw [← ofInt_mul]; rfl
      rw [h2, div_lt_div_iff h700 h700, ← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
    have hge := OrderedField.add_le_add_left (mul_le_mul_of_nonneg_right hqL (le_of_lt hfac_pos))
      ((ofInt K 1001 / ofInt K 700) * (ofInt K 1001 / ofInt K 700) - twoK K)
    apply lt_of_lt_of_le _ hge
    have hscale : (0 : K) < ofInt K 700 * ofInt K 700 * ofInt K 1000000 :=
      OrderedField.mul_pos (OrderedField.mul_pos h700 h700) (ofInt_pos (by decide))
    apply pos_of_mul_pos_left hscale
    rw [OrderedField.mul_comm, right_distrib, right_distrib_sub]
    have t1 : (ofInt K 1001 / ofInt K 700) * (ofInt K 1001 / ofInt K 700) *
        (ofInt K 700 * ofInt K 700 * ofInt K 1000000) = ofInt K (1001 * 1001 * 1000000) := by
      have ha : (ofInt K 1001 / ofInt K 700) * (ofInt K 1001 / ofInt K 700) *
          (ofInt K 700 * ofInt K 700 * ofInt K 1000000) =
          ((ofInt K 1001 / ofInt K 700) * ofInt K 700) * ((ofInt K 1001 / ofInt K 700) * ofInt K 700) *
          ofInt K 1000000 := by ac_rfl
      rw [ha, div_mul_cancel _ (ne_of_gt h700), ← ofInt_mul, ← ofInt_mul]
    have t2 : twoK K * (ofInt K 700 * ofInt K 700 * ofInt K 1000000) = ofInt K (2 * (700 * 700 * 1000000)) := by
      rw [← ofNat_two_eq_twoK]
      show ofInt K 2 * (ofInt K 700 * ofInt K 700 * ofInt K 1000000) = _
      rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul]
    have t3 : -(ofNat K 50701 / ofNat K 1000000) *
        ((ofInt K 1001 / ofInt K 700) * (twoK K - ofInt K 1001 / ofInt K 700)) *
        (ofInt K 700 * ofInt K 700 * ofInt K 1000000) = ofInt K ((-50701) * (1001 * (2 * 700 - 1001))) := by
      have ha : -(ofNat K 50701 / ofNat K 1000000) *
          ((ofInt K 1001 / ofInt K 700) * (twoK K - ofInt K 1001 / ofInt K 700)) *
          (ofInt K 700 * ofInt K 700 * ofInt K 1000000) =
          (-(ofNat K 50701 / ofNat K 1000000) * ofNat K 1000000) *
          (((ofInt K 1001 / ofInt K 700) * ofInt K 700) *
           ((twoK K - ofInt K 1001 / ofInt K 700) * ofInt K 700)) := by
        show _ = (-(ofNat K 50701 / ofNat K 1000000) * ofInt K 1000000) * _; ac_rfl
      rw [ha, neg_mul, div_mul_cancel _ (ne_of_gt h1m), div_mul_cancel _ (ne_of_gt h700),
          right_distrib_sub, div_mul_cancel _ (ne_of_gt h700), ← ofNat_two_eq_twoK]
      show -(ofInt K 50701) * (ofInt K 1001 * (ofInt K 2 * ofInt K 700 - ofInt K 1001)) = _
      rw [← ofInt_neg, ← ofInt_mul, ← ofInt_sub, ← ofInt_mul, ← ofInt_mul]
    rw [t1, t2, t3, ← ofInt_sub, ← ofInt_add]
    exact ofInt_pos (by decide)
  have hlo_ge1 : (1 : K) ≤ ofInt K 1000 / ofInt K 700 := by
    have h1 : (1 : K) = ofInt K 700 / ofInt K 700 := by
      apply mul_right_cancel (ne_of_gt h700); rw [div_mul_cancel _ (ne_of_gt h700), OrderedField.one_mul]
    rw [h1, div_le_div_iff h700 h700, ← ofInt_mul, ← ofInt_mul]; exact ofInt_le_of_le (by decide)
  have hhi_ge1 : (1 : K) ≤ ofInt K 1001 / ofInt K 700 := by
    have h1 : (1 : K) = ofInt K 700 / ofInt K 700 := by
      apply mul_right_cancel (ne_of_gt h700); rw [div_mul_cancel _ (ne_of_gt h700), OrderedField.one_mul]
    rw [h1, div_le_div_iff h700 h700, ← ofInt_mul, ← ofInt_mul]; exact ofInt_le_of_le (by decide)
  constructor
  · rcases OrderedField.le_total (ofInt K 1000 / ofInt K 700) h1 with hle | hge
    · exact hle
    · exfalso
      by_cases heq : h1 = ofInt K 1000 / ofInt K 700
      · rw [heq] at hcurve; exact ne_of_lt hxlo_lt0 hcurve
      · have hlt : h1 < ofInt K 1000 / ofInt K 700 :=
          (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hge, fun h2 => heq (OrderedField.le_antisymm hge h2)⟩
        have hm := hf_mono h1 (ofInt K 1000 / ofInt K 700) hh1_pos hlt hlo_ge1
        rw [hcurve] at hm; exact lt_irrefl 0 (lt_trans hm hxlo_lt0)
  · rcases OrderedField.le_total h1 (ofInt K 1001 / ofInt K 700) with hle | hge
    · exact hle
    · exfalso
      by_cases heq : h1 = ofInt K 1001 / ofInt K 700
      · rw [heq] at hcurve; exact ne_of_gt hxhi_gt0 hcurve
      · have hlt : ofInt K 1001 / ofInt K 700 < h1 :=
          (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hge, fun h2 => heq (OrderedField.le_antisymm h2 hge)⟩
        have hm := hf_mono (ofInt K 1001 / ofInt K 700) h1
          (div_pos (ofInt_pos (by decide)) h700) hlt (OrderedField.le_trans hhi_ge1 hge)
        rw [hcurve] at hm; exact lt_irrefl 0 (lt_trans hxhi_gt0 hm)

/-- **Uniqueness of the Phase-Transition Crossing Root over EVERY `[OrderedField K]` (ZERO IVT needed!)**:
    At most ONE `h1 ∈ [10/7, 143/100]` satisfies `P_cross(h1) = 0`, and hence at most ONE
    `q ∈ [q_L, q_R]` is a crossing root! -/
theorem phase_transition_crossing_unique {K : Type u} [OrderedField K]
    {h1 h1' : K}
    (h1_lo : ofInt K 1000 / ofInt K 700 ≤ h1) (h1_hi : h1 ≤ ofInt K 1001 / ofInt K 700)
    (h1'_lo : ofInt K 1000 / ofInt K 700 ≤ h1') (h1'_hi : h1' ≤ ofInt K 1001 / ofInt K 700)
    (hz1 : evalIPoly K poly_P_cross h1 = 0) (hz2 : evalIPoly K poly_P_cross h1' = 0) :
    h1 = h1' := by
  rcases OrderedField.le_total h1 h1' with hle | hge
  · by_cases heq : h1 = h1'
    · exact heq
    · exfalso
      have hlt : h1 < h1' := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hle, fun h2 => heq (OrderedField.le_antisymm hle h2)⟩
      have hm := phase_P_cross_strictMono h1_lo hlt h1'_hi
      rw [hz1, hz2] at hm; exact lt_irrefl 0 hm
  · by_cases heq : h1' = h1
    · exact heq.symm
    · exfalso
      have hlt : h1' < h1 := (OrderedField.lt_iff_le_not_le _ _).mpr ⟨hge, fun h2 => heq (OrderedField.le_antisymm hge h2)⟩
      have hm := phase_P_cross_strictMono h1'_lo hlt h1_hi
      rw [hz1, hz2] at hm; exact lt_irrefl 0 hm

/-- **Exact Existence & Uniqueness (`∃!`) of the Phase-Transition Crossing Root `q_crit^(2) ∈ (-0.050701, -0.050700)`**:
    Under the explicit pure-kernel `IVTProperty K` hypothesis (zero custom Lean `axiom` keywords!),
    proves there exists a UNIQUE crossing point `q_crit^(2) ∈ [q_L, q_R]` (strictly in `(q_L, q_R)`)
    whose genus-0 branch point `h1` satisfies `P_cross(h1) = 0`, together with certified Bernstein
    positivity `P_cross'(h1) > 0` and strict monotonicity across the entire interval `[10/7, 143/100]`. -/
theorem phase_transition_crossing_exists_unique {K : Type u} [OrderedField K]
    (hivt : IVTProperty K) :
    let qL : K := -(ofNat K 50701 / ofNat K 1000000)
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
        q' = q_crit) := by
  intro qL qR
  obtain ⟨⟨h_in1, h_in2, h_in3⟩, ⟨hqL_lt, _, hqR_gt⟩, ⟨hP_lo, hP_hi⟩⟩ := phase_P_cross_inner_endpoints (K := K)
  obtain ⟨r, hr_lo, hr_hi, hr_zero⟩ := hivt.poly_ivt poly_P_cross
    (ofInt K 14287685 / ofInt K 10000000) (ofInt K 14287686 / ofInt K 10000000)
    (le_of_lt h_in2) hP_lo hP_hi
  have hr_m_lo : ofInt K 1000 / ofInt K 700 ≤ r := OrderedField.le_trans h_in1 (le_of_lt hr_lo)
  have hr_m_hi : r ≤ ofInt K 1001 / ofInt K 700 := OrderedField.le_trans (le_of_lt hr_hi) h_in3
  have h10m : (0 : K) < ofInt K 10000000 := ofInt_pos (by decide)
  have hlo_gt1 : (1 : K) < ofInt K 14287685 / ofInt K 10000000 := by
    have h1 : (1 : K) = ofInt K 10000000 / ofInt K 10000000 := by
      apply mul_right_cancel (ne_of_gt h10m); rw [div_mul_cancel _ (ne_of_gt h10m), OrderedField.one_mul]
    rw [h1, div_lt_div_iff h10m h10m, ← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
  have hhi_lt2 : ofInt K 14287686 / ofInt K 10000000 < twoK K := by
    have h2 : twoK K = ofInt K 20000000 / ofInt K 10000000 := by
      apply mul_right_cancel (ne_of_gt h10m); rw [div_mul_cancel _ (ne_of_gt h10m), ← ofNat_two_eq_twoK]
      show ofInt K 2 * ofInt K 10000000 = ofInt K 20000000; rw [← ofInt_mul]; rfl
    rw [h2, div_lt_div_iff h10m h10m, ← ofInt_mul, ← ofInt_mul]; exact ofInt_lt_of_lt (by decide)
  have hr_gt1 : 1 < r := lt_trans hlo_gt1 hr_lo
  have hr_pos : 0 < r := lt_trans OrderedField.zero_lt_one hr_gt1
  have hr_lt2 : r < twoK K := lt_trans hr_hi hhi_lt2
  have hqr_gt_qL : qL < genus0Q r := lt_trans hqL_lt (genus0Q_strictAnti hr_gt1 hr_hi hhi_lt2)
  have hqr_lt_qR : genus0Q r < qR := lt_trans (genus0Q_strictAnti hlo_gt1 hr_lo hr_lt2) hqR_gt
  have hr_ne2 : r - twoK K ≠ 0 := by
    intro h; have h2 := congrArg (fun t => -t) h
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, neg_zero] at h2
    rw [OrderedField.add_comm, ← OrderedField.sub_eq_add_neg] at h2
    exact ne_of_gt (sub_pos.mpr hr_lt2) h2
  have hcurve_r : (1 - genus0Q r) * (r * r) + twoK K * genus0Q r * r - twoK K = 0 :=
    (genus0Q_eq_iff (ne_of_gt hr_pos) hr_ne2).mp rfl
  refine ⟨genus0Q r, ⟨hqr_gt_qL, hqr_lt_qR⟩,
    ⟨r, hr_pos, hcurve_r, hr_zero, phase_dP_cross_pos hr_m_lo hr_m_hi⟩, ?_⟩
  intro q' hq'_lo hq'_hi ⟨h1', hh1'_pos, hcurve', hzero'⟩
  obtain ⟨hm_lo, hm_hi⟩ := genus0_h1_in_mono_interval hq'_lo hq'_hi hh1'_pos hcurve'
  have hh1'_eq : h1' = r := phase_transition_crossing_unique hm_lo hm_hi hr_m_lo hr_m_hi hzero' hr_zero
  subst hh1'_eq
  exact ((genus0Q_eq_iff (ne_of_gt hr_pos) hr_ne2).mpr hcurve').symm

end ExactLimitsAndSeparation

end NonconvexCyclicPEP
