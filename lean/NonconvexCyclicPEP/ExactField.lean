/-!
# Pure-Kernel Ordered Field, Inner Product Space, Exact Rational & Polynomial Engine

100% pure-kernel Lean 4.37.0 (zero Mathlib, zero external dependencies).
Provides:
1. Abstract `OrderedField K` and `InnerSpace K E` typeclasses covering every real
   inner product space (including `ℝ^d` and infinite-dimensional Hilbert spaces).
2. Exact rational numbers `QRat` and the order-preserving field homomorphism `QRat.toField : QRat → K`.
3. Pure-`Int` univariate polynomial arithmetic, exact scaled rational Bernstein positivity
   reflection (`bernLeaf_sound`, `bernCover_sound`), and order-2 vanishing-margin
   asymptotic blow-up reflection (`regime1Ord2_sound`, `hybrid_ord2_sound`).
4. First-principles vector Sylvester criteria (`sylvester2_nonneg`, `sylvester3_nonneg`,
   `sylvester4_nonneg`) and exact factored `Wᵀ D W` quadratic-form positivity
   (`factored_quadMat_nonneg`).
-/

namespace NonconvexCyclicPEP

/-! ## Section 1: Abstract Ordered Field & Inner Product Space -/

class OrderedField (K : Type u) extends Zero K, One K, Add K, Sub K, Neg K, Mul K, Div K, LE K, LT K where
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  div_eq_mul_inv : ∀ a b : K, b ≠ 0 → (a / b) * b = a
  zero_lt_one : (0 : K) < 1
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_nonneg : ∀ {a b : K}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  mul_pos : ∀ {a b : K}, 0 < a → 0 < b → 0 < a * b

class InnerSpace (K : outParam (Type u)) (E : Type v) [OrderedField K]
    extends Zero E, Add E, Sub E, Neg E where
  smul : K → E → E
  ip : E → E → K
  ip_comm : ∀ x y : E, ip x y = ip y x
  ip_add_left : ∀ x y z : E, ip (x + y) z = ip x z + ip y z
  ip_smul_left : ∀ (a : K) (x y : E), ip (smul a x) y = a * ip x y
  ip_zero_left : ∀ y : E, ip 0 y = 0
  ip_neg_left : ∀ x y : E, ip (-x) y = -(ip x y)
  sub_eq : ∀ x y : E, x - y = x + (-y)
  ip_self_nonneg : ∀ x : E, 0 ≤ ip x x

section FieldProps

variable {K : Type u} [OrderedField K]

instance : Std.Associative (α := K) (· + ·) := ⟨OrderedField.add_assoc⟩
instance : Std.Commutative (α := K) (· + ·) := ⟨OrderedField.add_comm⟩
instance : Std.Associative (α := K) (· * ·) := ⟨OrderedField.mul_assoc⟩
instance : Std.Commutative (α := K) (· * ·) := ⟨OrderedField.mul_comm⟩

theorem add_zero (a : K) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem neg_add_cancel (a : K) : (-a) + a = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_neg_cancel]

theorem mul_one (a : K) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg (fun t => (-c) + t) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, neg_add_cancel,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← OrderedField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  have h1 : (-a) + (a + b) = (-a) + 0 := congrArg (fun t => (-a) + t) h
  rw [← OrderedField.add_assoc, neg_add_cancel, OrderedField.zero_add, add_zero] at h1
  exact h1.symm

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (-a) (-b),
      OrderedField.add_comm b (-a), OrderedField.add_assoc (-a) b (-b),
      OrderedField.add_neg_cancel, add_zero, OrderedField.add_neg_cancel]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← OrderedField.left_distrib, OrderedField.add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a - a = 0 := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_neg_cancel]

theorem sub_zero (a : K) : a - 0 = a := by
  rw [OrderedField.sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.zero_add]

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero]

theorem left_distrib_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, ← OrderedField.sub_eq_add_neg]

theorem right_distrib_sub (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [OrderedField.mul_comm, left_distrib_sub, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ b ≤ a :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl (a : K) : ¬ a < a := fun h => not_le_of_lt h (OrderedField.le_refl a)

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := fun heq => by
  subst heq; exact lt_irrefl a h

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := fun heq => by
  subst heq; exact lt_irrefl a h

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.le_trans h1 (le_of_lt h2), fun hca => ?_⟩
  exact not_le_of_lt h2 (OrderedField.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.le_trans (le_of_lt h1) h2, fun hca => ?_⟩
  exact not_le_of_lt h1 (OrderedField.le_trans h2 hca)

theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left h c

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right h1 c) (OrderedField.add_le_add_left h2 b)

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.add_le_add_left (le_of_lt h) c, fun hle => ?_⟩
  have h1 := OrderedField.add_le_add_left hle (-c)
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, neg_add_cancel,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (OrderedField.add_le_add_left h2 b)

theorem add_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem add_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add_of_lt_of_le ha (le_of_lt hb)
  rw [add_zero] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := add_lt_add_of_lt_of_le ha hb
  rw [add_zero] at h
  exact h

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add_of_le_of_lt ha hb
  rw [add_zero] at h
  exact h

theorem sub_nonneg {a b : K} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [OrderedField.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [OrderedField.add_neg_cancel, ← OrderedField.sub_eq_add_neg] at h1
    exact h1

theorem sub_pos {a b : K} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [OrderedField.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rw [OrderedField.add_neg_cancel, ← OrderedField.sub_eq_add_neg] at h1
    exact h1

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (OrderedField.add_le_add_left h (-a)) (-b)
  rw [neg_add_cancel, OrderedField.zero_add, OrderedField.add_assoc,
      OrderedField.add_neg_cancel, add_zero] at h1
  exact h1

theorem neg_nonneg {a : K} (h : a ≤ 0) : 0 ≤ -a := by
  have := neg_le_neg h; rw [neg_zero] at this; exact this

theorem neg_pos {a : K} (h : a < 0) : 0 < -a := by
  have := sub_pos.mpr h; rw [zero_sub] at this; exact this

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := OrderedField.mul_nonneg hc (sub_nonneg.mpr h)
  rw [left_distrib_sub] at h1
  exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := OrderedField.mul_pos hc (sub_pos.mpr h)
  rw [left_distrib_sub] at h1
  exact sub_pos.mp h1

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases OrderedField.le_total 0 a with h | h
  · exact OrderedField.mul_nonneg h h
  · have hn : 0 ≤ -a := neg_nonneg h
    have h2 := OrderedField.mul_nonneg hn hn
    rw [neg_mul_neg] at h2
    exact h2

theorem div_mul_cancel (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a :=
  OrderedField.div_eq_mul_inv a b hb

theorem mul_div_cancel (a : K) {b : K} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [OrderedField.mul_comm, div_mul_cancel a hb]

theorem mul_right_cancel {a b c : K} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h5 : (a * c) * (1 / c) = (b * c) * (1 / c) := congrArg (fun t => t * (1 / c)) h
  rw [OrderedField.mul_assoc, OrderedField.mul_comm c (1 / c), div_mul_cancel 1 hc, mul_one,
      OrderedField.mul_assoc, OrderedField.mul_comm c (1 / c), div_mul_cancel 1 hc, mul_one] at h5
  exact h5

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rcases OrderedField.le_total (a / b) 0 with hle | hge
  · exfalso
    have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hb)
    rw [div_mul_cancel a (ne_of_gt hb), zero_mul] at h1
    exact not_le_of_lt ha h1
  · rw [OrderedField.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hb)
    rw [div_mul_cancel a (ne_of_gt hb), zero_mul] at h1
    exact not_le_of_lt ha h1

theorem div_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rcases OrderedField.le_total 0 (a / b) with h | h
  · exact h
  · have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rw [div_mul_cancel a (ne_of_gt hb), zero_mul] at h1
    have ha0 : a = 0 := OrderedField.le_antisymm h1 ha
    have h2 : (a / b) * b = 0 * b := by rw [div_mul_cancel a (ne_of_gt hb), zero_mul, ha0]
    have h3 := mul_right_cancel (ne_of_gt hb) h2
    rw [h3]; exact OrderedField.le_refl 0

theorem nonneg_of_mul_nonneg_left {a b : K} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  have h1 := div_nonneg hab ha
  have h2 : (a * b) / a = b := by
    apply mul_right_cancel (ne_of_gt ha)
    rw [div_mul_cancel (a * b) (ne_of_gt ha), OrderedField.mul_comm]
  rw [h2] at h1
  exact h1

theorem pos_of_mul_pos_left {a b : K} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  have h1 := div_pos hab ha
  have h2 : (a * b) / a = b := by
    apply mul_right_cancel (ne_of_gt ha)
    rw [div_mul_cancel (a * b) (ne_of_gt ha), OrderedField.mul_comm]
  rw [h2] at h1
  exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h1 : (a * b) * (1 / b) = 0 * (1 / b) := congrArg (fun t => t * (1 / b)) h
  rw [OrderedField.mul_assoc, OrderedField.mul_comm b (1 / b), div_mul_cancel 1 hb, mul_one, zero_mul] at h1
  exact ha h1

theorem div_add_div {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd := mul_ne_zero hb hd
  apply mul_right_cancel hbd
  rw [div_mul_cancel _ hbd, right_distrib]
  have t1 : (a / b) * (b * d) = a * d := by rw [← OrderedField.mul_assoc, div_mul_cancel a hb]
  have t2 : (c / d) * (b * d) = c * b := by
    rw [OrderedField.mul_comm b d, ← OrderedField.mul_assoc, div_mul_cancel c hd]
  rw [t1, t2]

theorem div_mul_div {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd := mul_ne_zero hb hd
  apply mul_right_cancel hbd
  rw [div_mul_cancel _ hbd]
  have h : (a / b) * (c / d) * (b * d) = ((a / b) * b) * ((c / d) * d) := by ac_rfl
  rw [h, div_mul_cancel a hb, div_mul_cancel c hd]

theorem neg_div {a b : K} (hb : b ≠ 0) : -(a / b) = (-a) / b := by
  apply mul_right_cancel hb
  rw [neg_mul, div_mul_cancel a hb, div_mul_cancel (-a) hb]

theorem div_eq_div_iff {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 : (a / b) * (b * d) = (c / d) * (b * d) := congrArg (fun t => t * (b * d)) h
    rw [← OrderedField.mul_assoc, div_mul_cancel a hb,
        OrderedField.mul_comm b d, ← OrderedField.mul_assoc, div_mul_cancel c hd] at h1
    exact h1
  · intro h
    have hbd := mul_ne_zero hb hd
    apply mul_right_cancel hbd
    rw [← OrderedField.mul_assoc, div_mul_cancel a hb,
        OrderedField.mul_comm b d, ← OrderedField.mul_assoc, div_mul_cancel c hd]
    exact h

theorem div_le_div_iff {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have hbd : 0 < b * d := OrderedField.mul_pos hb hd
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hbd)
    rw [← OrderedField.mul_assoc, div_mul_cancel a (ne_of_gt hb),
        OrderedField.mul_comm b d, ← OrderedField.mul_assoc, div_mul_cancel c (ne_of_gt hd)] at h1
    exact h1
  · intro h
    have h1 : 0 ≤ (c * b - a * d) / (b * d) := div_nonneg (sub_nonneg.mpr h) hbd
    have h2 : c / d - a / b = (c * b - a * d) / (b * d) := by
      rw [OrderedField.sub_eq_add_neg, neg_div (ne_of_gt hb),
          div_add_div (ne_of_gt hd) (ne_of_gt hb),
          OrderedField.mul_comm d b, neg_mul, ← OrderedField.sub_eq_add_neg]
    rw [← h2] at h1
    exact sub_nonneg.mp h1

theorem div_lt_div_iff {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hbd : 0 < b * d := OrderedField.mul_pos hb hd
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hbd
    rw [← OrderedField.mul_assoc, div_mul_cancel a (ne_of_gt hb),
        OrderedField.mul_comm b d, ← OrderedField.mul_assoc, div_mul_cancel c (ne_of_gt hd)] at h1
    exact h1
  · intro h
    have h1 : 0 < (c * b - a * d) / (b * d) := div_pos (sub_pos.mpr h) hbd
    have h2 : c / d - a / b = (c * b - a * d) / (b * d) := by
      rw [OrderedField.sub_eq_add_neg, neg_div (ne_of_gt hb),
          div_add_div (ne_of_gt hd) (ne_of_gt hb),
          OrderedField.mul_comm d b, neg_mul, ← OrderedField.sub_eq_add_neg]
    rw [← h2] at h1
    exact sub_pos.mp h1

/-! ### Natural, Integer, and Rational Embeddings into `K` -/

def ofNat (K : Type u) [OrderedField K] : Nat → K
  | 0 => 0
  | n + 1 => ofNat K n + 1

def ofInt (K : Type u) [OrderedField K] : Int → K
  | Int.ofNat n => ofNat K n
  | Int.negSucc n => -(ofNat K (n + 1))

theorem ofNat_add (m n : Nat) : ofNat K (m + n) = ofNat K m + ofNat K n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    change ofNat K ((m + k) + 1) = ofNat K m + (ofNat K k + 1)
    simp only [ofNat, ih, OrderedField.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat K (m * n) = ofNat K m * ofNat K n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, OrderedField.left_distrib, mul_one]

theorem ofNat_nonneg (n : Nat) : (0 : K) ≤ ofNat K n := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih => exact add_nonneg ih (le_of_lt OrderedField.zero_lt_one)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNat K n := by
  cases n with
  | zero => cases hn
  | succ k => exact add_pos_of_nonneg_of_pos (ofNat_nonneg k) OrderedField.zero_lt_one

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat K n ≠ 0 :=
  ne_of_gt (ofNat_pos hn)

theorem ofInt_zero : ofInt K 0 = 0 := rfl

theorem ofInt_one : ofInt K 1 = 1 := by
  show (0 : K) + 1 = 1
  exact OrderedField.zero_add 1

theorem ofInt_neg (a : Int) : ofInt K (-a) = -(ofInt K a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [ofInt, ofNat, neg_zero]
    | succ k => rfl
  | negSucc k =>
    change ofNat K (k + 1) = -(-(ofNat K (k + 1)))
    exact (neg_neg _).symm

private theorem ofInt_subNatNat (m n : Nat) :
    ofInt K (Int.subNatNat m n) = ofNat K m - ofNat K n := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hle : n ≤ m := Nat.le_of_sub_eq_zero h
    have heq : m = (m - n) + n := (Nat.sub_add_cancel hle).symm
    change ofNat K (m - n) = ofNat K m - ofNat K n
    conv => rhs; rw [heq]
    rw [ofNat_add, add_sub_cancel]
  | succ k =>
    have hlt : m < n := by omega
    have heq : n = m + (k + 1) := by omega
    change -(ofNat K (k + 1)) = ofNat K m - ofNat K n
    conv => rhs; rw [heq, ofNat_add, OrderedField.sub_eq_add_neg, neg_add,
                     ← OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.zero_add]

theorem ofInt_add (a b : Int) : ofInt K (a + b) = ofInt K a + ofInt K b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      show ofInt K (Int.subNatNat m (n + 1)) = ofNat K m + -(ofNat K (n + 1))
      rw [ofInt_subNatNat, OrderedField.sub_eq_add_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      show ofInt K (Int.subNatNat n (m + 1)) = -(ofNat K (m + 1)) + ofNat K n
      rw [ofInt_subNatNat, OrderedField.sub_eq_add_neg, OrderedField.add_comm]
    | negSucc n =>
      show -(ofNat K ((m + n + 1) + 1)) = -(ofNat K (m + 1)) + -(ofNat K (n + 1))
      have hnat : (m + n + 1) + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, ofNat_add, neg_add]

theorem ofInt_sub (a b : Int) : ofInt K (a - b) = ofInt K a - ofInt K b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, OrderedField.sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt K (a * b) = ofInt K a * ofInt K b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1)))
        cases h0 : m * (n + 1) with
        | zero => rfl
        | succ _ => rfl
      rw [h, ofInt_neg, ofInt, ofNat_mul, ofInt, ofInt, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n))
        cases h0 : (m + 1) * n with
        | zero => rfl
        | succ _ => rfl
      rw [h, ofInt_neg, ofInt, ofNat_mul, ofInt, ofInt, neg_mul]
    | negSucc n =>
      show ofNat K ((m + 1) * (n + 1)) = -(ofNat K (m + 1)) * -(ofNat K (n + 1))
      rw [neg_mul_neg, ofNat_mul]

theorem ofInt_pos {a : Int} (ha : 0 < a) : (0 : K) < ofInt K a := by
  cases a with
  | ofNat n =>
    have hn : 0 < n := Int.ofNat_lt.mp ha
    exact ofNat_pos hn
  | negSucc n => exact absurd ha (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)))

theorem ofInt_nonneg {a : Int} (ha : 0 ≤ a) : (0 : K) ≤ ofInt K a := by
  cases a with
  | ofNat n => exact ofNat_nonneg n
  | negSucc n =>
    exfalso
    have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    omega

theorem ofInt_lt_of_lt {a b : Int} (h : a < b) : ofInt K a < ofInt K b := by
  have h1 : 0 < b - a := by omega
  have h2 := ofInt_pos (K := K) h1
  rw [ofInt_sub] at h2
  exact sub_pos.mp h2

theorem ofInt_le_of_le {a b : Int} (h : a ≤ b) : ofInt K a ≤ ofInt K b := by
  have h1 : 0 ≤ b - a := by omega
  have h2 := ofInt_nonneg (K := K) h1
  rw [ofInt_sub] at h2
  exact sub_nonneg.mp h2

theorem ofInt_abs_bound (c : Int) :
    -(ofInt K (Int.ofNat c.natAbs)) ≤ ofInt K c ∧ ofInt K c ≤ ofInt K (Int.ofNat c.natAbs) := by
  cases c with
  | ofNat n =>
    simp only [Int.natAbs]
    constructor
    · rw [← ofInt_neg]
      have h : -(Int.ofNat n) ≤ Int.ofNat n := by
        have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
        omega
      exact ofInt_le_of_le h
    · exact OrderedField.le_refl _
  | negSucc n =>
    simp only [Int.natAbs]
    constructor
    · rw [← ofInt_neg]
      have h : -(Int.ofNat (n + 1)) = Int.negSucc n := rfl
      rw [h]
      exact OrderedField.le_refl _
    · have h : Int.negSucc n ≤ Int.ofNat (n + 1) := by
        have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
        have h2 : (0 : Int) ≤ Int.ofNat (n + 1) := Int.natCast_nonneg (n + 1)
        omega
      exact ofInt_le_of_le h

/-! ### Power Function on `K` -/

def kpow (x : K) : Nat → K
  | 0 => 1
  | n + 1 => x * kpow x n

theorem kpow_zero (x : K) : kpow x 0 = 1 := rfl
theorem kpow_succ (x : K) (n : Nat) : kpow x (n + 1) = x * kpow x n := rfl

theorem kpow_add (x : K) (m n : Nat) : kpow x (m + n) = kpow x m * kpow x n := by
  induction m with
  | zero => rw [Nat.zero_add, kpow_zero, OrderedField.one_mul]
  | succ k ih => rw [Nat.succ_add, kpow_succ, ih, kpow_succ, OrderedField.mul_assoc]

theorem kpow_mul (x y : K) (n : Nat) : kpow (x * y) n = kpow x n * kpow y n := by
  induction n with
  | zero => rw [kpow_zero, kpow_zero, kpow_zero, mul_one]
  | succ k ih =>
    rw [kpow_succ, ih, kpow_succ, kpow_succ]
    ac_rfl

theorem kpow_nonneg {x : K} (hx : 0 ≤ x) (n : Nat) : 0 ≤ kpow x n := by
  induction n with
  | zero => exact le_of_lt OrderedField.zero_lt_one
  | succ k ih => exact OrderedField.mul_nonneg hx ih

theorem kpow_pos {x : K} (hx : 0 < x) (n : Nat) : 0 < kpow x n := by
  induction n with
  | zero => exact OrderedField.zero_lt_one
  | succ k ih => exact OrderedField.mul_pos hx ih

theorem kpow_le_kpow {x y : K} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    kpow x n ≤ kpow y n := by
  induction n with
  | zero => exact OrderedField.le_refl 1
  | succ k ih =>
    have hy : 0 ≤ y := OrderedField.le_trans hx hxy
    exact OrderedField.le_trans
      (mul_le_mul_of_nonneg_right hxy (kpow_nonneg hx k))
      (mul_le_mul_of_nonneg_left ih hy)

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * powInt x n

theorem ofInt_powInt (x : Int) (n : Nat) : ofInt K (powInt x n) = kpow (ofInt K x) n := by
  induction n with
  | zero => exact ofInt_one
  | succ k ih => simp only [powInt, kpow, ofInt_mul, ih]

end FieldProps

/-! ## Section 2: Exact Rational Numbers `QRat` and Embedding into `K` -/

structure QRat where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

namespace QRat

def zero : QRat := ⟨0, 1⟩
def one : QRat := ⟨1, 1⟩
def ofInt (z : Int) : QRat := ⟨z, 1⟩

def norm (q : QRat) : QRat :=
  if q.den == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g ≤ 1 then q else ⟨q.num / Int.ofNat g, q.den / g⟩

def add (a b : QRat) : QRat :=
  norm ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩

def sub (a b : QRat) : QRat :=
  norm ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩

def neg (a : QRat) : QRat := ⟨-a.num, a.den⟩

def mul (a b : QRat) : QRat :=
  norm ⟨a.num * b.num, a.den * b.den⟩

def beq (a b : QRat) : Bool :=
  (a.den > 0) && (b.den > 0) && (a.num * Int.ofNat b.den == b.num * Int.ofNat a.den)

def ble (a b : QRat) : Bool :=
  (a.den > 0) && (b.den > 0) && decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def blt (a b : QRat) : Bool :=
  (a.den > 0) && (b.den > 0) && decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def toField (K : Type u) [OrderedField K] (q : QRat) : K :=
  NonconvexCyclicPEP.ofInt K q.num / ofNat K q.den

theorem norm_den_pos (q : QRat) (hq : 0 < q.den) : 0 < (norm q).den := by
  unfold norm
  have hne : (q.den == 0) = false := by
    cases h : q.den with | zero => omega | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let g := Nat.gcd q.num.natAbs q.den
  by_cases hg : g ≤ 1
  · simp [g, hg, hq]
  · simp only [g, hg, ↓reduceIte]
    have hg_dvd_den : g ∣ q.den := Nat.gcd_dvd_right _ _
    have hmul : q.den / g * g = q.den := Nat.div_mul_cancel hg_dvd_den
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hmul; omega)

theorem toField_norm {K : Type u} [OrderedField K] (q : QRat) (hq : 0 < q.den) :
    toField K (norm q) = toField K q := by
  unfold norm
  have hne : (q.den == 0) = false := by
    cases h : q.den with | zero => omega | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let g := Nat.gcd q.num.natAbs q.den
  by_cases hg : g ≤ 1
  · simp [g, hg]
  · simp only [g, hg, ↓reduceIte]
    have hg_dvd_den : g ∣ q.den := Nat.gcd_dvd_right _ _
    have hg_dvd_num : g ∣ q.num.natAbs := Nat.gcd_dvd_left _ _
    have hden_div_pos : 0 < q.den / g := by
      have hmul : q.den / g * g = q.den := Nat.div_mul_cancel hg_dvd_den
      exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hmul; omega)
    unfold toField
    rw [div_eq_div_iff (ofNat_ne_zero hden_div_pos) (ofNat_ne_zero hq)]
    have hden_eq : q.den = (q.den / g) * g := (Nat.div_mul_cancel hg_dvd_den).symm
    have hnum_eq : q.num = (q.num / Int.ofNat g) * Int.ofNat g := by
      have hdvd : Int.ofNat g ∣ q.num := Int.ofNat_dvd_left.mpr hg_dvd_num
      exact (Int.ediv_mul_cancel hdvd).symm
    have hcross : (q.num / Int.ofNat g) * Int.ofNat q.den = q.num * Int.ofNat (q.den / g) := by
      conv => lhs; rw [hden_eq]
      conv => rhs; rw [hnum_eq]
      have hmul_nat : Int.ofNat (q.den / g * g) = Int.ofNat (q.den / g) * Int.ofNat g := rfl
      rw [hmul_nat, Int.mul_assoc, Int.mul_comm (Int.ofNat (q.den / g)) (Int.ofNat g),
          ← Int.mul_assoc]
    have hK := congrArg (NonconvexCyclicPEP.ofInt K) hcross
    rw [ofInt_mul, ofInt_mul] at hK
    exact hK

theorem toField_add {K : Type u} [OrderedField K] {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    toField K (add a b) = toField K a + toField K b := by
  unfold add
  rw [toField_norm _ (Nat.mul_pos ha hb)]
  unfold toField
  rw [div_add_div (ofNat_ne_zero ha) (ofNat_ne_zero hb),
      ofInt_add, ofInt_mul, ofInt_mul, ofNat_mul]
  rfl

theorem toField_sub {K : Type u} [OrderedField K] {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    toField K (sub a b) = toField K a - toField K b := by
  unfold sub
  rw [toField_norm _ (Nat.mul_pos ha hb)]
  unfold toField
  rw [OrderedField.sub_eq_add_neg, neg_div (ofNat_ne_zero hb),
      div_add_div (ofNat_ne_zero ha) (ofNat_ne_zero hb),
      ofInt_sub, ofInt_mul, ofInt_mul, ofNat_mul,
      OrderedField.sub_eq_add_neg, neg_mul]
  rfl

theorem toField_mul {K : Type u} [OrderedField K] {a b : QRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    toField K (mul a b) = toField K a * toField K b := by
  unfold mul
  rw [toField_norm _ (Nat.mul_pos ha hb)]
  unfold toField
  rw [div_mul_div (ofNat_ne_zero ha) (ofNat_ne_zero hb), ofInt_mul, ofNat_mul]

theorem toField_neg {K : Type u} [OrderedField K] {a : QRat} (ha : 0 < a.den) :
    toField K (neg a) = -(toField K a) := by
  unfold neg toField
  rw [ofInt_neg, neg_div (ofNat_ne_zero ha)]

theorem toField_eq_of_beq {K : Type u} [OrderedField K] {a b : QRat} (h : beq a b = true) :
    toField K a = toField K b := by
  unfold beq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, hcross⟩ := h
  unfold toField
  rw [div_eq_div_iff (ofNat_ne_zero ha) (ofNat_ne_zero hb)]
  have hK := congrArg (NonconvexCyclicPEP.ofInt K) hcross
  simp only [ofInt_mul] at hK
  exact hK

theorem toField_le_of_ble {K : Type u} [OrderedField K] {a b : QRat} (h : ble a b = true) :
    toField K a ≤ toField K b := by
  unfold ble at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hcross⟩ := h
  unfold toField
  rw [div_le_div_iff (ofNat_pos ha) (ofNat_pos hb)]
  have hK := ofInt_le_of_le (K := K) hcross
  simp only [ofInt_mul] at hK
  exact hK

theorem toField_lt_of_blt {K : Type u} [OrderedField K] {a b : QRat} (h : blt a b = true) :
    toField K a < toField K b := by
  unfold blt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hcross⟩ := h
  unfold toField
  rw [div_lt_div_iff (ofNat_pos ha) (ofNat_pos hb)]
  have hK := ofInt_lt_of_lt (K := K) hcross
  simp only [ofInt_mul] at hK
  exact hK

theorem toField_ofInt {K : Type u} [OrderedField K] (z : Int) :
    toField K (ofInt z) = NonconvexCyclicPEP.ofInt K z := by
  unfold ofInt toField
  have h1 : ofNat K 1 = 1 := OrderedField.zero_add 1
  rw [h1]
  have := div_mul_cancel (NonconvexCyclicPEP.ofInt K z) (ne_of_gt OrderedField.zero_lt_one)
  rw [mul_one] at this
  exact this

end QRat

/-! ## Section 3: Pure-`Int` Polynomials, Bernstein Positivity & Vanishing-Margin Blow-Up -/

def evalIPoly (K : Type u) [OrderedField K] : List Int → K → K
  | [], _ => 0
  | c :: cs, x => ofInt K c + x * evalIPoly K cs x

def ipolyTrim : List Int → List Int
  | [] => []
  | c :: cs =>
    let r := ipolyTrim cs
    if r.isEmpty && c == 0 then [] else c :: r

def ipolyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: ipolyAdd xs ys

def ipolyNeg (p : List Int) : List Int := p.map (fun c => -c)
def ipolySub (p q : List Int) : List Int := ipolyAdd p (ipolyNeg q)
def ipolyScale (c : Int) (p : List Int) : List Int := p.map (fun a => c * a)

def ipolyMul : List Int → List Int → List Int
  | [], _ => []
  | c :: cs, q => ipolyAdd (ipolyScale c q) (0 :: ipolyMul cs q)

def ipolyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => ipolyMul p (ipolyPow p n)

def ipolyEq (p q : List Int) : Bool := ipolyTrim p == ipolyTrim q

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def nextPascalRow : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: nextPascalRow (y :: rest)

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => 1 :: nextPascalRow (pascalRow n)

private theorem nextPascalRow_getD :
    ∀ (l : List Nat) (k : Nat),
      l ≠ [] → (nextPascalRow l).getD k 0 = l.getD k 0 + l.getD (k + 1) 0 := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro k _
      cases k with
      | zero => simp [nextPascalRow]
      | succ m => simp [nextPascalRow]
    | cons y rest =>
      intro k _
      cases k with
      | zero => simp [nextPascalRow]
      | succ m =>
        simp only [nextPascalRow, List.getD_cons_succ]
        exact ih m (by simp)

private theorem pascalRow_ne_nil (n : Nat) : pascalRow n ≠ [] := by
  cases n <;> simp [pascalRow]

theorem pascalRow_getD_eq_binom (n k : Nat) : (pascalRow n).getD k 0 = binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [pascalRow, List.getD_cons_succ]
      rw [nextPascalRow_getD _ _ (pascalRow_ne_nil m), ih j, ih (j + 1)]
      rfl

section IPolySound

variable {K : Type u} [OrderedField K]

theorem evalIPoly_nil (x : K) : evalIPoly K [] x = 0 := rfl

theorem evalIPoly_cons (c : Int) (cs : List Int) (x : K) :
    evalIPoly K (c :: cs) x = ofInt K c + x * evalIPoly K cs x := rfl

theorem evalIPoly_trim (p : List Int) (x : K) :
    evalIPoly K (ipolyTrim p) x = evalIPoly K p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    unfold ipolyTrim
    cases h : ipolyTrim cs with
    | nil =>
      rw [h] at ih
      simp only [List.isEmpty]
      by_cases hc : c == 0
      · simp only [hc, Bool.and_self, ↓reduceIte]
        have hc0 : c = 0 := beq_iff_eq.mp hc
        subst hc0
        rw [evalIPoly_nil, evalIPoly_cons, ← ih, evalIPoly_nil, mul_zero, ofInt_zero, add_zero]
      · simp only [hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [evalIPoly_cons, evalIPoly_cons, ← ih, evalIPoly_nil]
    | cons d ds =>
      rw [h] at ih
      simp only [List.isEmpty, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [evalIPoly_cons, ih, evalIPoly_cons]

theorem evalIPoly_eq_of_ipolyEq {p q : List Int} (h : ipolyEq p q = true) (x : K) :
    evalIPoly K p x = evalIPoly K q x := by
  unfold ipolyEq at h
  have h1 : ipolyTrim p = ipolyTrim q := beq_iff_eq.mp h
  rw [← evalIPoly_trim p x, ← evalIPoly_trim q x, h1]

theorem evalIPoly_add (p q : List Int) (x : K) :
    evalIPoly K (ipolyAdd p q) x = evalIPoly K p x + evalIPoly K q x := by
  induction p generalizing q with
  | nil => simp [ipolyAdd, evalIPoly, OrderedField.zero_add]
  | cons c cs ih =>
    cases q with
    | nil => simp [ipolyAdd, evalIPoly, add_zero]
    | cons d ds =>
      simp only [ipolyAdd, evalIPoly, ofInt_add, ih, OrderedField.left_distrib]
      ac_rfl

theorem evalIPoly_neg (p : List Int) (x : K) :
    evalIPoly K (ipolyNeg p) x = -(evalIPoly K p x) := by
  induction p with
  | nil => simp [ipolyNeg, evalIPoly, neg_zero]
  | cons c cs ih =>
    change evalIPoly K ((-c) :: ipolyNeg cs) x = -(ofInt K c + x * evalIPoly K cs x)
    rw [evalIPoly_cons, ih, ofInt_neg, mul_neg, neg_add]

theorem evalIPoly_sub (p q : List Int) (x : K) :
    evalIPoly K (ipolySub p q) x = evalIPoly K p x - evalIPoly K q x := by
  rw [ipolySub, evalIPoly_add, evalIPoly_neg, OrderedField.sub_eq_add_neg]

theorem evalIPoly_scale (c : Int) (p : List Int) (x : K) :
    evalIPoly K (ipolyScale c p) x = ofInt K c * evalIPoly K p x := by
  induction p with
  | nil => simp [ipolyScale, evalIPoly, mul_zero]
  | cons a as ih =>
    change evalIPoly K ((c * a) :: ipolyScale c as) x = ofInt K c * (ofInt K a + x * evalIPoly K as x)
    rw [evalIPoly_cons, ih, ofInt_mul, OrderedField.left_distrib]
    have hm : x * (ofInt K c * evalIPoly K as x) = ofInt K c * (x * evalIPoly K as x) := by ac_rfl
    rw [hm]

theorem evalIPoly_mul (p q : List Int) (x : K) :
    evalIPoly K (ipolyMul p q) x = evalIPoly K p x * evalIPoly K q x := by
  induction p with
  | nil => simp [ipolyMul, evalIPoly, zero_mul]
  | cons c cs ih =>
    simp only [ipolyMul, evalIPoly_add, evalIPoly_scale, evalIPoly, ofInt_zero,
               OrderedField.zero_add, ih, right_distrib, OrderedField.mul_assoc]

theorem evalIPoly_pow (p : List Int) (n : Nat) (x : K) :
    evalIPoly K (ipolyPow p n) x = kpow (evalIPoly K p x) n := by
  induction n with
  | zero => simp [ipolyPow, evalIPoly, kpow, ofInt_one, mul_zero, add_zero]
  | succ k ih => simp [ipolyPow, evalIPoly_mul, ih, kpow]

/-! ### Exact Scaled Bernstein Expansion & Binomial Theorem Soundness -/

def bernPolyAux (pt pu : List Int) (row : List Nat) (d : Nat) : List Int → Nat → List Int
  | [], _ => []
  | b :: bs, j =>
    let term := ipolyScale (b * Int.ofNat (row.getD j 0)) (ipolyMul (ipolyPow pt j) (ipolyPow pu (d - j)))
    ipolyAdd term (bernPolyAux pt pu row d bs (j + 1))

def bernPoly (A B L : Int) (bs : List Int) : List Int :=
  match bs with
  | [] => []
  | _ => bernPolyAux [-A, L] [B, -L] (pascalRow (bs.length - 1)) (bs.length - 1) bs 0

def bernSum (t u : K) (d : Nat) : List Int → Nat → K
  | [], _ => 0
  | b :: bs, j =>
    ofInt K (b * Int.ofNat (binom d j)) * (kpow t j * kpow u (d - j)) + bernSum t u d bs (j + 1)

theorem evalIPoly_bernPolyAux (pt pu : List Int) (d : Nat) (bs : List Int) (j : Nat) (x : K) :
    evalIPoly K (bernPolyAux pt pu (pascalRow d) d bs j) x =
      bernSum (evalIPoly K pt x) (evalIPoly K pu x) d bs j := by
  induction bs generalizing j with
  | nil => rfl
  | cons b rest ih =>
    simp only [bernPolyAux, bernSum, evalIPoly_add, evalIPoly_scale, evalIPoly_mul,
               evalIPoly_pow, pascalRow_getD_eq_binom, ih]

private def binomTerm (t u : K) (d j : Nat) : K :=
  ofNat K (binom d j) * (kpow t j * kpow u (d - j))

private def binomSum (t u : K) (d : Nat) : Nat → K
  | 0 => binomTerm t u d 0
  | j + 1 => binomSum t u d j + binomTerm t u d (j + 1)

private theorem binom_gt_zero {a b : Nat} (h : a < b) : binom a b = 0 := by
  induction a generalizing b with
  | zero => cases b with | zero => omega | succ _ => rfl
  | succ r ih =>
    cases b with
    | zero => omega
    | succ s => simp [binom, ih (b := s) (by omega), ih (b := s + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [binom, ih, binom_gt_zero (by omega : k < k + 1)]

private theorem binomSum_split (t u : K) (n : Nat) :
    ∀ k, k ≤ n →
      binomSum t u (n + 1) k =
        u * binomSum t u n k +
        (match k with
         | 0 => 0
         | m + 1 => t * binomSum t u n m) := by
  intro k hk
  induction k with
  | zero =>
    simp only [binomSum, binomTerm, binom, kpow_zero, OrderedField.one_mul, Nat.sub_zero,
               kpow_succ, add_zero]
    ac_rfl
  | succ m ih =>
    have hm : m ≤ n := by omega
    rw [binomSum, ih hm]
    simp only [binomTerm]
    have hsub1 : n + 1 - (m + 1) = n - m := by omega
    rw [hsub1, binom, ofNat_add, right_distrib]
    have hterm1 : ofNat K (binom n m) * (kpow t (m + 1) * kpow u (n - m)) =
        t * binomTerm t u n m := by
      unfold binomTerm; rw [kpow_succ]; ac_rfl
    have hterm2 : ofNat K (binom n (m + 1)) * (kpow t (m + 1) * kpow u (n - m)) =
        u * binomTerm t u n (m + 1) := by
      unfold binomTerm
      by_cases hmn : m + 1 ≤ n
      · have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
        have hku : kpow u (n - m) = u * kpow u (n - (m + 1)) := by rw [hsub2, kpow_succ]
        rw [hku]; ac_rfl
      · rw [binom_gt_zero (by omega : n < m + 1), ofNat, zero_mul, zero_mul, mul_zero]
    rw [hterm1, hterm2]
    cases m with
    | zero =>
      dsimp only
      have h0 : binomSum t u n (0 + 1) = binomTerm t u n 0 + binomTerm t u n (0 + 1) := rfl
      rw [add_zero, h0, OrderedField.left_distrib]; ac_rfl
    | succ r =>
      dsimp only
      have hs1 : binomSum t u n (r + 2) = binomSum t u n (r + 1) + binomTerm t u n (r + 2) := rfl
      have hs2 : binomSum t u n (r + 1) = binomSum t u n r + binomTerm t u n (r + 1) := rfl
      rw [hs1, hs2, OrderedField.left_distrib, OrderedField.left_distrib,
          OrderedField.left_distrib, OrderedField.left_distrib]; ac_rfl

theorem kpow_add_eq_binomSum (t u : K) (d : Nat) :
    kpow (t + u) d = binomSum t u d d := by
  induction d with
  | zero => simp [kpow, binomSum, binomTerm, binom, ofNat, OrderedField.zero_add, mul_one]
  | succ n ih =>
    rw [kpow_succ, ih, right_distrib, binomSum, binomSum_split t u n n (Nat.le_refl n)]
    have hlast : binomTerm t u (n + 1) (n + 1) = t * binomTerm t u n n := by
      unfold binomTerm
      rw [binom_self, binom_self, Nat.sub_self, Nat.sub_self, kpow_zero, mul_one, mul_one, kpow_succ]
      ac_rfl
    rw [hlast]
    cases n with
    | zero => rw [add_zero, binomSum, OrderedField.add_comm]
    | succ m => rw [OrderedField.add_assoc, ← OrderedField.left_distrib, ← binomSum, OrderedField.add_comm]

private theorem bernSum_ge_ones (t u : K) (ht : 0 ≤ t) (hu : 0 ≤ u) (d : Nat) :
    ∀ (bs : List Int) (j : Nat),
      j + bs.length = d + 1 →
      bs.all (fun b => b > 0) = true →
      bernSum t u d (List.replicate bs.length 1) j ≤ bernSum t u d bs j := by
  intro bs
  induction bs with
  | nil => intro j _ _; exact OrderedField.le_refl 0
  | cons b rest ih =>
    intro j hlen hall
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨hb, hrest⟩ := hall
    simp only [List.length_cons, List.replicate_succ, bernSum]
    have h1 : (1 : Int) ≤ b := by omega
    have hcoef : (1 * Int.ofNat (binom d j)) ≤ (b * Int.ofNat (binom d j)) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
    have hterm := mul_le_mul_of_nonneg_right (ofInt_le_of_le (K := K) hcoef)
      (OrderedField.mul_nonneg (kpow_nonneg ht j) (kpow_nonneg hu (d - j)))
    have hih := ih (j + 1) (by simp at hlen; omega) hrest
    exact add_le_add hterm hih

private theorem binomSum_add_bernOnes (t u : K) (d : Nat) :
    ∀ m j, j + m = d →
      binomSum t u d d = binomSum t u d j + bernSum t u d (List.replicate m 1) (j + 1) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have hjd : j = d := by omega
    subst hjd
    simp [bernSum, add_zero]
  | succ r ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    rw [h1]
    simp only [List.replicate_succ, bernSum, Int.one_mul, ofInt, binomSum, binomTerm]
    rw [OrderedField.add_assoc]

theorem bernSum_ones_eq_kpow (t u : K) (d : Nat) :
    bernSum t u d (List.replicate (d + 1) 1) 0 = kpow (t + u) d := by
  rw [kpow_add_eq_binomSum]
  have h := binomSum_add_bernOnes t u d d 0 (by omega)
  rw [h, List.replicate_succ, bernSum, Int.one_mul, ofInt, binomSum, binomTerm]

def bernLeafOk (p : List Int) (A B L S : Int) (bs : List Int) : Bool :=
  decide (L > 0) && decide (A < B) && decide (S > 0) &&
  !bs.isEmpty && bs.all (fun b => b > 0) &&
  ipolyEq (ipolyScale S p) (bernPoly A B L bs)

theorem bernLeaf_sound {p : List Int} {A B L S : Int} {bs : List Int}
    (hok : bernLeafOk p A B L S bs = true)
    {x : K} (hlo : ofInt K A / ofInt K L ≤ x) (hhi : x ≤ ofInt K B / ofInt K L) :
    0 < evalIPoly K p x := by
  unfold bernLeafOk at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
             decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hL, hAB⟩, hS⟩, hne⟩, hall⟩, heq⟩ := hok
  have hLK : (0 : K) < ofInt K L := ofInt_pos hL
  have hSK : (0 : K) < ofInt K S := ofInt_pos hS
  have hLx_ge : ofInt K A ≤ ofInt K L * x := by
    have h1 := mul_le_mul_of_nonneg_left hlo (le_of_lt hLK)
    rw [mul_div_cancel (ofInt K A) (ne_of_gt hLK)] at h1
    exact h1
  have hLx_le : ofInt K L * x ≤ ofInt K B := by
    have h1 := mul_le_mul_of_nonneg_left hhi (le_of_lt hLK)
    rw [mul_div_cancel (ofInt K B) (ne_of_gt hLK)] at h1
    exact h1
  let t : K := evalIPoly K [-A, L] x
  let u : K := evalIPoly K [B, -L] x
  have ht_eq : t = ofInt K L * x - ofInt K A := by
    show ofInt K (-A) + x * (ofInt K L + x * 0) = ofInt K L * x - ofInt K A
    rw [mul_zero, add_zero, ofInt_neg, OrderedField.mul_comm x, OrderedField.add_comm,
        ← OrderedField.sub_eq_add_neg]
  have hu_eq : u = ofInt K B - ofInt K L * x := by
    show ofInt K B + x * (ofInt K (-L) + x * 0) = ofInt K B - ofInt K L * x
    rw [mul_zero, add_zero, ofInt_neg, mul_neg, OrderedField.mul_comm x,
        ← OrderedField.sub_eq_add_neg]
  have ht0 : 0 ≤ t := by rw [ht_eq]; exact sub_nonneg.mpr hLx_ge
  have hu0 : 0 ≤ u := by rw [hu_eq]; exact sub_nonneg.mpr hLx_le
  have htu : t + u = ofInt K (B - A) := by
    rw [ht_eq, hu_eq, ofInt_sub, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg]
    have hcancel : (ofInt K L * x + -(ofInt K A)) + (ofInt K B + -(ofInt K L * x)) =
        (ofInt K L * x + -(ofInt K L * x)) + (ofInt K B + -(ofInt K A)) := by ac_rfl
    rw [hcancel, OrderedField.add_neg_cancel, OrderedField.zero_add]
  have htu_pos : 0 < t + u := by rw [htu]; exact ofInt_pos (by omega)
  have hval := evalIPoly_eq_of_ipolyEq (K := K) heq x
  rw [evalIPoly_scale] at hval
  cases hbs : bs with
  | nil => exact absurd hbs hne
  | cons b0 brest =>
    subst hbs
    simp only [bernPoly, evalIPoly_bernPolyAux] at hval
    let d := (b0 :: brest).length - 1
    have hge := bernSum_ge_ones t u ht0 hu0 d (b0 :: brest) 0 (by simp [d]) hall
    have hlen : (b0 :: brest).length = d + 1 := by simp [d]
    rw [hlen, bernSum_ones_eq_kpow] at hge
    have hprod_pos : 0 < ofInt K S * evalIPoly K p x := by
      rw [hval]
      exact lt_of_lt_of_le (kpow_pos htu_pos d) hge
    exact pos_of_mul_pos_left hSK hprod_pos

structure BernLeaf where
  A : Int
  B : Int
  L : Int
  S : Int
  bs : List Int

def bernCoverOk (p : List Int) (loNum loDen hiNum hiDen : Int) (leaves : List BernLeaf) : Bool :=
  decide (loDen > 0) && decide (hiDen > 0) &&
  match leaves with
  | [] => false
  | first :: _ =>
    decide (first.A * loDen == loNum * first.L) &&
    let rec go : List BernLeaf → Bool
      | [] => false
      | [last] =>
        bernLeafOk p last.A last.B last.L last.S last.bs &&
        decide (last.B * hiDen == hiNum * last.L)
      | a :: b :: rest =>
        bernLeafOk p a.A a.B a.L a.S a.bs &&
        decide (a.B * b.L == b.A * a.L) &&
        go (b :: rest)
    go leaves

private theorem bernCover_go_sound {p : List Int} {hiNum hiDen : Int} (hhiDen : 0 < hiDen) :
    ∀ (leaves : List BernLeaf),
      bernCoverOk.go p hiNum hiDen leaves = true →
      ∀ (first : BernLeaf) (rest : List BernLeaf), leaves = first :: rest →
      ∀ {x : K},
        ofInt K first.A / ofInt K first.L ≤ x →
        x ≤ ofInt K hiNum / ofInt K hiDen →
        0 < evalIPoly K p x := by
  intro leaves
  induction leaves with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hok first rest' heq
    cases heq
    cases rest with
    | nil =>
      simp only [bernCoverOk.go, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨hleaf, hlast⟩ := hok
      intro x hlo hhi
      have hL : 0 < a.L := by
        unfold bernLeafOk at hleaf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
        exact hleaf.1.1.1.1.1
      have hB_eq : ofInt K a.B / ofInt K a.L = ofInt K hiNum / ofInt K hiDen := by
        rw [div_eq_div_iff (ne_of_gt (ofInt_pos hL)) (ne_of_gt (ofInt_pos hhiDen))]
        have hK := congrArg (ofInt K) hlast
        simp only [ofInt_mul] at hK
        exact hK
      rw [← hB_eq] at hhi
      exact bernLeaf_sound hleaf hlo hhi
    | cons b tail =>
      simp only [bernCoverOk.go, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨hleaf, hab⟩, hrest⟩ := hok
      intro x hlo hhi
      have hLa : 0 < a.L := by
        unfold bernLeafOk at hleaf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
        exact hleaf.1.1.1.1.1
      have hLb : 0 < b.L := by
        cases tail with
        | nil =>
          simp only [bernCoverOk.go, Bool.and_eq_true, decide_eq_true_eq] at hrest
          have hl := hrest.1
          unfold bernLeafOk at hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
          exact hl.1.1.1.1.1
        | cons _ _ =>
          simp only [bernCoverOk.go, Bool.and_eq_true, decide_eq_true_eq] at hrest
          have hl := hrest.1.1
          unfold bernLeafOk at hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
          exact hl.1.1.1.1.1
      have hmid_eq : ofInt K a.B / ofInt K a.L = ofInt K b.A / ofInt K b.L := by
        rw [div_eq_div_iff (ne_of_gt (ofInt_pos hLa)) (ne_of_gt (ofInt_pos hLb))]
        have hK := congrArg (ofInt K) hab
        simp only [ofInt_mul] at hK
        exact hK
      rcases OrderedField.le_total x (ofInt K a.B / ofInt K a.L) with hle | hge
      · exact bernLeaf_sound hleaf hlo hle
      · rw [hmid_eq] at hge
        exact ih hrest b tail rfl hge hhi

theorem bernCover_sound {p : List Int} {loNum loDen hiNum hiDen : Int} {leaves : List BernLeaf}
    (hok : bernCoverOk p loNum loDen hiNum hiDen leaves = true)
    {x : K} (hlo : ofInt K loNum / ofInt K loDen ≤ x)
    (hhi : x ≤ ofInt K hiNum / ofInt K hiDen) :
    0 < evalIPoly K p x := by
  unfold bernCoverOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hloDen, hhiDen⟩, hmatch⟩ := hok
  cases leaves with
  | nil => cases hmatch
  | cons first rest =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch
    obtain ⟨hfirst, hgo⟩ := hmatch
    have hL : 0 < first.L := by
      cases rest with
      | nil =>
        simp only [bernCoverOk.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
        have hl := hgo.1
        unfold bernLeafOk at hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
        exact hl.1.1.1.1.1
      | cons _ _ =>
        simp only [bernCoverOk.go, Bool.and_eq_true, decide_eq_true_eq] at hgo
        have hl := hgo.1.1
        unfold bernLeafOk at hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
        exact hl.1.1.1.1.1
    have hA_eq : ofInt K first.A / ofInt K first.L = ofInt K loNum / ofInt K loDen := by
      rw [div_eq_div_iff (ne_of_gt (ofInt_pos hL)) (ne_of_gt (ofInt_pos hloDen))]
      have hK := congrArg (ofInt K) hfirst
      simp only [ofInt_mul] at hK
      exact hK
    rw [← hA_eq] at hlo
    exact bernCover_go_sound hhiDen (first :: rest) hgo first rest rfl hlo hhi

/-! ### Regime 1 Order-2 Vanishing-Margin Asymptotic Blow-Up Soundness -/

def tailAbsWeightedSum (cs : List Int) (rn rd : Int) (deg : Nat) : Int :=
  let rec go : List Int → Nat → Int
    | [], _ => 0
    | c :: rest, j => Int.ofNat c.natAbs * powInt rn j * powInt rd (deg - j) + go rest (j + 1)
  go cs 1

def regime1Ord2Ok (p : List Int) (rn rd : Int) : Bool :=
  match p with
  | a :: b :: c0 :: tail =>
    (a == 0) && (b == 0) &&
    decide (rn > 0) && decide (rd > 0) && decide (c0 > 0) &&
    decide (c0 * powInt rd tail.length > tailAbsWeightedSum tail rn rd tail.length)
  | _ => false

private theorem tailAbs_go_bound (rn rd : Int) (hrd : 0 < rd) (deg : Nat)
    {x : K} (hx0 : 0 ≤ x) (hxr : x ≤ ofInt K rn / ofInt K rd) :
    ∀ (cs : List Int) (j : Nat), j + cs.length ≤ deg + 1 →
      -(ofInt K (tailAbsWeightedSum.go rn rd deg cs j)) ≤
        kpow (ofInt K rd) deg * (kpow x j * evalIPoly K cs x) := by
  intro cs
  induction cs with
  | nil =>
    intro j _
    simp only [tailAbsWeightedSum.go, evalIPoly, mul_zero, ofInt_zero, neg_zero]
    exact OrderedField.le_refl 0
  | cons c rest ih =>
    intro j hlen
    simp only [tailAbsWeightedSum.go, evalIPoly, ofInt_add, neg_add, OrderedField.left_distrib]
    have hdeg : j ≤ deg := by simp at hlen; omega
    have hrx : ofInt K rd * x ≤ ofInt K rn := by
      have h1 := mul_le_mul_of_nonneg_left hxr (le_of_lt (ofInt_pos hrd))
      rw [mul_div_cancel (ofInt K rn) (ne_of_gt (ofInt_pos hrd))] at h1
      exact h1
    have hpow_le : kpow (ofInt K rd * x) j ≤ kpow (ofInt K rn) j :=
      kpow_le_kpow (OrderedField.mul_nonneg (le_of_lt (ofInt_pos hrd)) hx0) hrx j
    have hdeg_split : deg = j + (deg - j) := by omega
    have hscale_eq : kpow (ofInt K rd) deg * kpow x j =
        kpow (ofInt K rd * x) j * kpow (ofInt K rd) (deg - j) := by
      conv => lhs; rw [hdeg_split]
      rw [kpow_add, kpow_mul]; ac_rfl
    have hterm_le : kpow (ofInt K rd) deg * kpow x j ≤
        kpow (ofInt K rn) j * kpow (ofInt K rd) (deg - j) := by
      rw [hscale_eq]
      exact mul_le_mul_of_nonneg_right hpow_le (kpow_nonneg (le_of_lt (ofInt_pos hrd)) (deg - j))
    have hc_abs : -(ofInt K (Int.ofNat c.natAbs)) ≤ ofInt K c := (ofInt_abs_bound c).1
    have hterm_bound :
        -(ofInt K (Int.ofNat c.natAbs * powInt rn j * powInt rd (deg - j))) ≤
          kpow (ofInt K rd) deg * (kpow x j * ofInt K c) := by
      rw [ofInt_mul, ofInt_mul, ofInt_powInt, ofInt_powInt,
          OrderedField.mul_assoc (ofInt K (Int.ofNat c.natAbs))]
      have h1 : ofInt K (Int.ofNat c.natAbs) * (kpow (ofInt K rd) deg * kpow x j) ≤
          ofInt K (Int.ofNat c.natAbs) * (kpow (ofInt K rn) j * kpow (ofInt K rd) (deg - j)) :=
        mul_le_mul_of_nonneg_left hterm_le (ofInt_nonneg (Int.natCast_nonneg _))
      have h2 := neg_le_neg h1
      have h3 : -(ofInt K (Int.ofNat c.natAbs) * (kpow (ofInt K rd) deg * kpow x j)) ≤
          ofInt K c * (kpow (ofInt K rd) deg * kpow x j) := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right hc_abs
          (OrderedField.mul_nonneg (kpow_nonneg (le_of_lt (ofInt_pos hrd)) deg) (kpow_nonneg hx0 j))
      have h4 := OrderedField.le_trans h2 h3
      have hcomm : ofInt K c * (kpow (ofInt K rd) deg * kpow x j) =
          kpow (ofInt K rd) deg * (kpow x j * ofInt K c) := by ac_rfl
      rw [hcomm] at h4
      exact h4
    have hih := ih (j + 1) (by simp at hlen; omega)
    have hshift : kpow (ofInt K rd) deg * (kpow x j * (x * evalIPoly K rest x)) =
        kpow (ofInt K rd) deg * (kpow x (j + 1) * evalIPoly K rest x) := by
      rw [kpow_succ]; ac_rfl
    rw [hshift]
    exact add_le_add hterm_bound hih

theorem regime1Ord2_sound {p : List Int} {rn rd : Int}
    (hok : regime1Ord2Ok p rn rd = true)
    {x : K} (hx0 : 0 < x) (hxr : x ≤ ofInt K rn / ofInt K rd) :
    0 < evalIPoly K p x := by
  unfold regime1Ord2Ok at hok
  cases p with
  | nil => simp at hok
  | cons a rest1 =>
    cases rest1 with
    | nil => simp at hok
    | cons b rest2 =>
      cases rest2 with
      | nil => simp at hok
      | cons c0 tail =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨ha, hb⟩, _⟩, hrd⟩, _⟩, hdom⟩ := hok
        subst ha; subst hb
        have htail := tailAbs_go_bound rn rd hrd tail.length (le_of_lt hx0) hxr tail 1 (by omega)
        have hpow_pos : 0 < kpow (ofInt K rd) tail.length := kpow_pos (ofInt_pos hrd) tail.length
        have hdomK : ofInt K (tailAbsWeightedSum tail rn rd tail.length) <
            ofInt K c0 * kpow (ofInt K rd) tail.length := by
          have h1 := ofInt_lt_of_lt (K := K) hdom
          rw [ofInt_mul, ofInt_powInt] at h1
          exact h1
        have h1 : kpow (ofInt K rd) tail.length * (kpow x 1 * evalIPoly K tail x) =
            kpow (ofInt K rd) tail.length * (x * evalIPoly K tail x) := by
          rw [kpow_succ, kpow_zero, mul_one]
        rw [h1] at htail
        have hsum_pos : 0 < kpow (ofInt K rd) tail.length * (ofInt K c0 + x * evalIPoly K tail x) := by
          rw [OrderedField.left_distrib, OrderedField.mul_comm (kpow (ofInt K rd) tail.length) (ofInt K c0)]
          have hsub : 0 < ofInt K c0 * kpow (ofInt K rd) tail.length -
              ofInt K (tailAbsWeightedSum tail rn rd tail.length) := sub_pos.mpr hdomK
          rw [OrderedField.sub_eq_add_neg] at hsub
          exact lt_of_lt_of_le hsub (OrderedField.add_le_add_left htail _)
        have hg_pos : 0 < evalIPoly K (c0 :: tail) x :=
          pos_of_mul_pos_left hpow_pos hsum_pos
        simp only [evalIPoly, ofInt_zero, OrderedField.zero_add]
        exact OrderedField.mul_pos hx0 (OrderedField.mul_pos hx0 hg_pos)

theorem hybrid_ord2_sound {p : List Int} {rn rd hiNum hiDen : Int} {leaves : List BernLeaf}
    (hreg1 : regime1Ord2Ok p rn rd = true)
    (hreg2 : leaves.isEmpty = false → bernCoverOk p rn rd hiNum hiDen leaves = true)
    (hempty : leaves.isEmpty = true → hiNum * rd ≤ rn * hiDen)
    (hrd : 0 < rd) (hhiDen : 0 < hiDen)
    {x : K} (hx0 : 0 < x) (hxhi : x ≤ ofInt K hiNum / ofInt K hiDen) :
    0 < evalIPoly K p x := by
  cases hl : leaves.isEmpty with
  | true =>
    have hle := hempty hl
    have hfrac : ofInt K hiNum / ofInt K hiDen ≤ ofInt K rn / ofInt K rd := by
      rw [div_le_div_iff (ofInt_pos hhiDen) (ofInt_pos hrd)]
      have hK := ofInt_le_of_le (K := K) hle
      simp only [ofInt_mul] at hK
      exact hK
    exact regime1Ord2_sound hreg1 hx0 (OrderedField.le_trans hxhi hfrac)
  | false =>
    rcases OrderedField.le_total x (ofInt K rn / ofInt K rd) with hle | hge
    · exact regime1Ord2_sound hreg1 hx0 hle
    · exact bernCover_sound (hreg2 hl) hge hxhi

/-! ### Pure-Algebraic Polynomial Composition, Unit-Interval Strict Monotonicity & Explicit `IVTProperty` -/

/-- Exact integer polynomial composition `q(r(x))` via Horner's rule. -/
def ipolyComp (q r : List Int) : List Int :=
  match q with
  | [] => []
  | c :: cs => ipolyAdd [c] (ipolyMul r (ipolyComp cs r))

theorem evalIPoly_comp (q r : List Int) (x : K) :
    evalIPoly K (ipolyComp q r) x = evalIPoly K q (evalIPoly K r x) := by
  induction q with
  | nil => rfl
  | cons c cs ih =>
    simp only [ipolyComp, evalIPoly_add, evalIPoly_mul, ih, evalIPoly, mul_zero, add_zero]

/-- Formal derivative of an integer polynomial in ascending coefficient order. -/
def ipolyDeriv (p : List Int) : List Int :=
  let rec go : List Int → Nat → List Int
    | [], _ => []
    | c :: cs, k => (Int.ofNat k * c) :: go cs (k + 1)
  match p with
  | [] => []
  | _ :: cs => go cs 1

/-- Geometric difference sum `∑_{j=0}^{k-1} w^j z^{k-1-j}` satisfying `w^k - z^k = (w - z) * geomSum w z k`. -/
def geomSum (w z : K) : Nat → K
  | 0 => 0
  | k + 1 => w * geomSum w z k + kpow z k

theorem kpow_sub_eq_mul_geomSum (w z : K) (k : Nat) :
    kpow w k - kpow z k = (w - z) * geomSum w z k := by
  induction k with
  | zero => simp only [kpow, geomSum, sub_self, mul_zero]
  | succ m ih =>
    simp only [kpow, geomSum]
    have hsplit : w * kpow w m - z * kpow z m =
        w * (kpow w m - kpow z m) + (w - z) * kpow z m := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_neg, neg_mul]
      have hc : -(w * kpow z m) + w * kpow z m = 0 := neg_add_cancel _
      have hre : w * kpow w m + -(w * kpow z m) + (w * kpow z m + -(z * kpow z m)) =
          (w * kpow w m + -(z * kpow z m)) + (-(w * kpow z m) + w * kpow z m) := by ac_rfl
      rw [hre, hc, add_zero]
    rw [hsplit, ih, OrderedField.left_distrib]
    have hm : w * ((w - z) * geomSum w z m) = (w - z) * (w * geomSum w z m) := by ac_rfl
    rw [hm]

theorem geomSum_nonneg {w z : K} (hw : 0 ≤ w) (hz : 0 ≤ z) (k : Nat) :
    0 ≤ geomSum w z k := by
  induction k with
  | zero => exact OrderedField.le_refl 0
  | succ m ih =>
    exact add_nonneg (OrderedField.mul_nonneg hw ih) (kpow_nonneg hz m)

theorem geomSum_le_ofNat {w z : K} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (k : Nat) :
    geomSum w z k ≤ ofNat K k := by
  induction k with
  | zero => exact OrderedField.le_refl 0
  | succ m ih =>
    simp only [geomSum, ofNat]
    have h1 : w * geomSum w z m ≤ ofNat K m := by
      have hm := OrderedField.le_trans
        (mul_le_mul_of_nonneg_left ih hw0)
        (mul_le_mul_of_nonneg_right hw1 (ofNat_nonneg m))
      rw [OrderedField.one_mul] at hm; exact hm
    have h2 : kpow z m ≤ 1 := by
      have hk := kpow_le_kpow hz0 hz1 m
      have h1pow : ∀ n : Nat, kpow (1 : K) n = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ r ihr => rw [kpow_succ, OrderedField.one_mul, ihr]
      rw [h1pow m] at hk; exact hk
    exact add_le_add h1 h2

/-- Weighted tail sum `∑_{k ≥ 2} k * |c_k|` for shifted-unit-interval strict monotonicity. -/
def tailDerivUnitSum (tail : List Int) : Int :=
  let rec go : List Int → Nat → Int
    | [], _ => 0
    | c :: rest, k => Int.ofNat k * Int.ofNat c.natAbs + go rest (k + 1)
  go tail 2

/-- Pure-`Bool` strict monotonicity check on `[A/L, (A+1)/L]`:
    verifies `L > 0`, `S > 0`, `S * p(x) = q(L*x - A)`, and `q[1] > ∑_{k ≥ 2} k * |q[k]|`. -/
def polyStrictMonoUnitOk (p q : List Int) (A L S : Int) : Bool :=
  decide (L > 0) && decide (S > 0) &&
  ipolyEq (ipolyScale S p) (ipolyComp q [-A, L]) &&
  match q with
  | _ :: c1 :: tail => decide (c1 > tailDerivUnitSum tail)
  | _ => false

private theorem tailDerivUnit_go_bound {w z : K}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∀ (cs : List Int) (k : Nat),
      ∃ q : K,
        kpow w k * evalIPoly K cs w - kpow z k * evalIPoly K cs z = (w - z) * q ∧
        -(ofInt K (tailDerivUnitSum.go cs k)) ≤ q := by
  intro cs
  induction cs with
  | nil =>
    intro k
    refine ⟨0, ?_, ?_⟩
    · simp only [evalIPoly, mul_zero, sub_self]
    · simp only [tailDerivUnitSum.go, ofInt_zero, neg_zero]; exact OrderedField.le_refl 0
  | cons c rest ih =>
    intro k
    obtain ⟨q_rest, hq_eq, hq_lb⟩ := ih (k + 1)
    refine ⟨ofInt K c * geomSum w z k + q_rest, ?_, ?_⟩
    · simp only [evalIPoly, OrderedField.left_distrib]
      have hsplit :
          (kpow w k * ofInt K c + kpow w k * (w * evalIPoly K rest w)) -
          (kpow z k * ofInt K c + kpow z k * (z * evalIPoly K rest z)) =
          ofInt K c * (kpow w k - kpow z k) +
          (kpow w (k + 1) * evalIPoly K rest w - kpow z (k + 1) * evalIPoly K rest z) := by
        simp only [kpow, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, neg_add, mul_neg]
        have t1 : kpow w k * ofInt K c = ofInt K c * kpow w k := OrderedField.mul_comm _ _
        have t2 : kpow z k * ofInt K c = ofInt K c * kpow z k := OrderedField.mul_comm _ _
        have t3 : kpow w k * (w * evalIPoly K rest w) = w * kpow w k * evalIPoly K rest w := by ac_rfl
        have t4 : kpow z k * (z * evalIPoly K rest z) = z * kpow z k * evalIPoly K rest z := by ac_rfl
        rw [t1, t2, t3, t4]; ac_rfl
      rw [hsplit, kpow_sub_eq_mul_geomSum, hq_eq]
      have hm : ofInt K c * ((w - z) * geomSum w z k) = (w - z) * (ofInt K c * geomSum w z k) := by ac_rfl
      rw [hm]
    · simp only [tailDerivUnitSum.go, ofInt_add, neg_add]
      apply add_le_add _ hq_lb
      have hgs_nn : 0 ≤ geomSum w z k := geomSum_nonneg hw0 hz0 k
      have hgs_le : geomSum w z k ≤ ofNat K k := geomSum_le_ofNat hw0 hw1 hz0 hz1 k
      have habs := (ofInt_abs_bound (K := K) c).1
      have h1 : -(ofInt K (Int.ofNat c.natAbs)) * geomSum w z k ≤ ofInt K c * geomSum w z k :=
        mul_le_mul_of_nonneg_right habs hgs_nn
      have h2 : ofInt K (Int.ofNat c.natAbs) * geomSum w z k ≤
          ofInt K (Int.ofNat c.natAbs) * ofNat K k :=
        mul_le_mul_of_nonneg_left hgs_le (ofInt_nonneg (Int.natCast_nonneg _))
      have h3 := neg_le_neg h2
      rw [← neg_mul, ← neg_mul] at h3
      have h4 := OrderedField.le_trans h3 h1
      have heq : -(ofInt K (Int.ofNat k * Int.ofNat c.natAbs)) =
          -(ofInt K (Int.ofNat c.natAbs)) * ofNat K k := by
        rw [ofInt_mul, neg_mul, OrderedField.mul_comm]; rfl
      rw [heq]
      exact h4

/-- **Pure-Kernel Algebraic Strict Monotonicity Soundness (ALL `[OrderedField K]`, ZERO MVT!)**:
    If `polyStrictMonoUnitOk p q A L S = true`, then `evalIPoly K p` is STRICTLY INCREASING on
    `[A/L, (A+1)/L]` over EVERY ordered field `K`. -/
theorem evalIPoly_strictMono_unit {p q : List Int} {A L S : Int}
    (hok : polyStrictMonoUnitOk p q A L S = true)
    {x y : K}
    (hx : ofInt K A / ofInt K L ≤ x) (hxy : x < y) (hy : y ≤ ofInt K (A + 1) / ofInt K L) :
    evalIPoly K p x < evalIPoly K p y := by
  unfold polyStrictMonoUnitOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hL, hS⟩, hcomp⟩, hq⟩ := hok
  cases q with
  | nil => simp at hq
  | cons c0 rest1 =>
    cases rest1 with
    | nil => simp at hq
    | cons c1 tail =>
      simp only [decide_eq_true_eq] at hq
      have hLK : (0 : K) < ofInt K L := ofInt_pos hL
      have hSK : (0 : K) < ofInt K S := ofInt_pos hS
      let z : K := evalIPoly K [-A, L] x
      let w : K := evalIPoly K [-A, L] y
      have hz_eq : z = ofInt K L * x - ofInt K A := by
        show ofInt K (-A) + x * (ofInt K L + x * 0) = ofInt K L * x - ofInt K A
        rw [mul_zero, add_zero, ofInt_neg, OrderedField.mul_comm x, OrderedField.add_comm,
            ← OrderedField.sub_eq_add_neg]
      have hw_eq : w = ofInt K L * y - ofInt K A := by
        show ofInt K (-A) + y * (ofInt K L + y * 0) = ofInt K L * y - ofInt K A
        rw [mul_zero, add_zero, ofInt_neg, OrderedField.mul_comm y, OrderedField.add_comm,
            ← OrderedField.sub_eq_add_neg]
      have hz0 : 0 ≤ z := by
        rw [hz_eq]; apply sub_nonneg.mpr
        have h1 := mul_le_mul_of_nonneg_left hx (le_of_lt hLK)
        rw [mul_div_cancel _ (ne_of_gt hLK)] at h1; exact h1
      have hw1 : w ≤ 1 := by
        rw [hw_eq]
        have h1 := mul_le_mul_of_nonneg_left hy (le_of_lt hLK)
        rw [mul_div_cancel _ (ne_of_gt hLK), ofInt_add, ofInt_one] at h1
        have h2 := add_le_add_right h1 (-(ofInt K A))
        rw [OrderedField.add_comm (ofInt K A) 1, OrderedField.add_assoc,
            OrderedField.add_neg_cancel, add_zero, ← OrderedField.sub_eq_add_neg] at h2
        exact h2
      have hzw : z < w := by
        rw [hz_eq, hw_eq]
        have h1 := mul_lt_mul_of_pos_left hxy hLK
        have h2 := sub_pos.mpr h1
        have heq : (ofInt K L * y - ofInt K A) - (ofInt K L * x - ofInt K A) =
            ofInt K L * y - ofInt K L * x := by
          simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
          have hc : -(ofInt K A) + ofInt K A = 0 := neg_add_cancel _
          have hre : ofInt K L * y + -(ofInt K A) + (-(ofInt K L * x) + ofInt K A) =
              (ofInt K L * y + -(ofInt K L * x)) + (-(ofInt K A) + ofInt K A) := by ac_rfl
          rw [hre, hc, add_zero]
        exact sub_pos.mp (by rw [heq]; exact h2)
      have hw0 : 0 ≤ w := OrderedField.le_trans hz0 (le_of_lt hzw)
      have hz1 : z ≤ 1 := OrderedField.le_trans (le_of_lt hzw) hw1
      obtain ⟨q_tail, hq_tail_eq, hq_tail_lb⟩ := tailDerivUnit_go_bound hw0 hw1 hz0 hz1 tail 2
      have hdiff_q : evalIPoly K (c0 :: c1 :: tail) w - evalIPoly K (c0 :: c1 :: tail) z =
          (w - z) * (ofInt K c1 + q_tail) := by
        simp only [evalIPoly, OrderedField.left_distrib]
        have hre : (ofInt K c0 + (w * ofInt K c1 + w * (w * evalIPoly K tail w))) -
            (ofInt K c0 + (z * ofInt K c1 + z * (z * evalIPoly K tail z))) =
            (w - z) * ofInt K c1 +
            (kpow w 2 * evalIPoly K tail w - kpow z 2 * evalIPoly K tail z) := by
          simp only [kpow, mul_one, OrderedField.sub_eq_add_neg, right_distrib, neg_add, neg_mul]
          have hc : ofInt K c0 + -(ofInt K c0) = 0 := OrderedField.add_neg_cancel _
          have h1 : w * (w * evalIPoly K tail w) = w * w * evalIPoly K tail w := by ac_rfl
          have h2 : z * (z * evalIPoly K tail z) = z * z * evalIPoly K tail z := by ac_rfl
          rw [h1, h2]
          have h3 : ofInt K c0 + (w * ofInt K c1 + w * w * evalIPoly K tail w) +
              (-(ofInt K c0) + (-(z * ofInt K c1) + -(z * z * evalIPoly K tail z))) =
              (w * ofInt K c1 + -(z * ofInt K c1) +
                (w * w * evalIPoly K tail w + -(z * z * evalIPoly K tail z))) +
              (ofInt K c0 + -(ofInt K c0)) := by ac_rfl
          rw [h3, hc, add_zero]
        rw [hre, hq_tail_eq]
      have hfac_pos : 0 < ofInt K c1 + q_tail := by
        have hdom := sub_pos.mpr (ofInt_lt_of_lt (K := K) hq)
        rw [OrderedField.sub_eq_add_neg] at hdom
        exact lt_of_lt_of_le hdom (OrderedField.add_le_add_left hq_tail_lb (ofInt K c1))
      have hq_lt : evalIPoly K (c0 :: c1 :: tail) z < evalIPoly K (c0 :: c1 :: tail) w :=
        sub_pos.mp (by rw [hdiff_q]; exact OrderedField.mul_pos (sub_pos.mpr hzw) hfac_pos)
      have hpx := evalIPoly_eq_of_ipolyEq (K := K) hcomp x
      have hpy := evalIPoly_eq_of_ipolyEq (K := K) hcomp y
      rw [evalIPoly_scale, evalIPoly_comp] at hpx hpy
      have hsp_lt : ofInt K S * evalIPoly K p x < ofInt K S * evalIPoly K p y := by
        rw [hpx, hpy]; exact hq_lt
      have hsub := sub_pos.mpr hsp_lt
      rw [← left_distrib_sub] at hsub
      exact sub_pos.mp (pos_of_mul_pos_left hSK hsub)

/-- Explicit Intermediate Value Theorem property for integer polynomials over `[OrderedField K]`
    (pure-kernel structure hypothesis — zero custom Lean `axiom` keywords!). -/
structure IVTProperty (K : Type u) [OrderedField K] : Prop where
  poly_ivt : ∀ (p : List Int) (a b : K), a ≤ b →
    evalIPoly K p a < 0 → 0 < evalIPoly K p b →
    ∃ r : K, a < r ∧ r < b ∧ evalIPoly K p r = 0

end IPolySound

/-! ## Section 4: Inner Product Space Helpers, Sylvester Criteria & Factored `Wᵀ D W` PSD -/

section InnerSpaceProps

variable {K : Type u} {E : Type v} [OrderedField K] [InnerSpace K E]

def nsq (x : E) : K := InnerSpace.ip x x

theorem ip_add_right (x y z : E) :
    InnerSpace.ip x (y + z) = InnerSpace.ip x y + InnerSpace.ip x z := by
  rw [InnerSpace.ip_comm x (y + z), InnerSpace.ip_add_left,
      InnerSpace.ip_comm y x, InnerSpace.ip_comm z x]

theorem ip_smul_right (a : K) (x y : E) :
    InnerSpace.ip x (InnerSpace.smul a y) = a * InnerSpace.ip x y := by
  rw [InnerSpace.ip_comm x _, InnerSpace.ip_smul_left, InnerSpace.ip_comm]

theorem ip_neg_right (x y : E) :
    InnerSpace.ip x (-y) = -(InnerSpace.ip x y) := by
  rw [InnerSpace.ip_comm x (-y), InnerSpace.ip_neg_left, InnerSpace.ip_comm]

theorem ip_sub_left (x y z : E) :
    InnerSpace.ip (x - y) z = InnerSpace.ip x z - InnerSpace.ip y z := by
  rw [InnerSpace.sub_eq, InnerSpace.ip_add_left, InnerSpace.ip_neg_left, OrderedField.sub_eq_add_neg]

theorem ip_sub_right (x y z : E) :
    InnerSpace.ip x (y - z) = InnerSpace.ip x y - InnerSpace.ip x z := by
  rw [InnerSpace.sub_eq, ip_add_right, ip_neg_right, OrderedField.sub_eq_add_neg]

theorem nsq_nonneg (x : E) : 0 ≤ nsq x := InnerSpace.ip_self_nonneg x

def twoK (K : Type u) [OrderedField K] : K := 1 + 1

theorem nsq_add (x y : E) :
    nsq (x + y) = nsq x + twoK K * InnerSpace.ip x y + nsq y := by
  unfold nsq twoK
  rw [InnerSpace.ip_add_left, ip_add_right, ip_add_right, InnerSpace.ip_comm y x,
      right_distrib, OrderedField.one_mul]
  ac_rfl

theorem nsq_smul (a : K) (x : E) :
    nsq (InnerSpace.smul a x) = (a * a) * nsq x := by
  unfold nsq
  rw [InnerSpace.ip_smul_left, ip_smul_right, OrderedField.mul_assoc]

theorem nsq_sub (x y : E) :
    nsq (x - y) = nsq x - twoK K * InnerSpace.ip x y + nsq y := by
  rw [InnerSpace.sub_eq, nsq_add, ip_neg_right, mul_neg]
  have hneg : nsq (-y) = nsq y := by
    unfold nsq
    rw [InnerSpace.ip_neg_left, ip_neg_right, neg_neg]
  rw [hneg, OrderedField.sub_eq_add_neg]

def quad3 (p00 p01 p02 p11 p12 p22 : K) (z0 z1 z2 : E) : K :=
  p00 * nsq z0 + twoK K * p01 * InnerSpace.ip z0 z1 + twoK K * p02 * InnerSpace.ip z0 z2 +
  p11 * nsq z1 + twoK K * p12 * InnerSpace.ip z1 z2 + p22 * nsq z2

def quad4 (s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : K) (z0 z1 z2 z3 : E) : K :=
  s00 * nsq z0 + twoK K * s01 * InnerSpace.ip z0 z1 + twoK K * s02 * InnerSpace.ip z0 z2 +
  twoK K * s03 * InnerSpace.ip z0 z3 + s11 * nsq z1 + twoK K * s12 * InnerSpace.ip z1 z2 +
  twoK K * s13 * InnerSpace.ip z1 z3 + s22 * nsq z2 + twoK K * s23 * InnerSpace.ip z2 z3 +
  s33 * nsq z3

/-- Exact `2 × 2` vector Sylvester PSD lemma. -/
theorem sylvester2_nonneg {a b c : K} (ha : 0 < a) (hd2 : 0 ≤ a * c - b * b) (z0 z1 : E) :
    0 ≤ a * nsq z0 + twoK K * b * InnerSpace.ip z0 z1 + c * nsq z1 := by
  let Q := a * nsq z0 + twoK K * b * InnerSpace.ip z0 z1 + c * nsq z1
  have hid : a * Q = nsq (InnerSpace.smul a z0 + InnerSpace.smul b z1) + (a * c - b * b) * nsq z1 := by
    rw [nsq_add, nsq_smul, nsq_smul, InnerSpace.ip_smul_left, ip_smul_right]
    simp only [Q, OrderedField.left_distrib, OrderedField.sub_eq_add_neg]
    rw [right_distrib, neg_mul]
    have h1 : a * (twoK K * b * InnerSpace.ip z0 z1) =
        twoK K * (a * (b * InnerSpace.ip z0 z1)) := by ac_rfl
    have h2 : a * (a * nsq z0) = (a * a) * nsq z0 := by ac_rfl
    have h3 : a * (c * nsq z1) = (a * c) * nsq z1 := by ac_rfl
    rw [h1, h2, h3]
    have hcancel : (a * a) * nsq z0 + twoK K * (a * (b * InnerSpace.ip z0 z1)) + (b * b) * nsq z1 +
        ((a * c) * nsq z1 + -((b * b) * nsq z1)) =
        (a * a) * nsq z0 + twoK K * (a * (b * InnerSpace.ip z0 z1)) + (a * c) * nsq z1 +
        ((b * b) * nsq z1 + -((b * b) * nsq z1)) := by ac_rfl
    rw [hcancel, OrderedField.add_neg_cancel, add_zero]
  exact nonneg_of_mul_nonneg_left ha (by rw [hid]; exact add_nonneg (nsq_nonneg _) (OrderedField.mul_nonneg hd2 (nsq_nonneg z1)))

/-- Exact `3 × 3` determinant of symmetric matrix. -/
def det3 (p00 p01 p02 p11 p12 p22 : K) : K :=
  p00 * (p11 * p22 - p12 * p12) - p01 * (p01 * p22 - p12 * p02) + p02 * (p01 * p12 - p11 * p02)

/-- If a symmetric `3 × 3` matrix has `(u, v, 1)` in its kernel, its determinant is `0`. -/
theorem det3_eq_zero_of_kernel {m00 m01 m02 m11 m12 m22 u v : K}
    (hr0 : m00 * u + m01 * v + m02 = 0)
    (hr1 : m01 * u + m11 * v + m12 = 0)
    (hr2 : m02 * u + m12 * v + m22 = 0) :
    det3 m00 m01 m02 m11 m12 m22 = 0 := by
  have h02 : m02 = -(m00 * u + m01 * v) := by
    have h := congrArg (fun t => t + -(m00 * u + m01 * v)) hr0
    simp only [OrderedField.zero_add] at h
    have hre : m00 * u + m01 * v + m02 + -(m00 * u + m01 * v) =
        m02 + ((m00 * u + m01 * v) + -(m00 * u + m01 * v)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, add_zero] at h; exact h
  have h12 : m12 = -(m01 * u + m11 * v) := by
    have h := congrArg (fun t => t + -(m01 * u + m11 * v)) hr1
    simp only [OrderedField.zero_add] at h
    have hre : m01 * u + m11 * v + m12 + -(m01 * u + m11 * v) =
        m12 + ((m01 * u + m11 * v) + -(m01 * u + m11 * v)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, add_zero] at h; exact h
  have h22 : m22 = -(m02 * u + m12 * v) := by
    have h := congrArg (fun t => t + -(m02 * u + m12 * v)) hr2
    simp only [OrderedField.zero_add] at h
    have hre : m02 * u + m12 * v + m22 + -(m02 * u + m12 * v) =
        m22 + ((m02 * u + m12 * v) + -(m02 * u + m12 * v)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, add_zero] at h; exact h
  have hlin : m00 * (m11 * m22 - m12 * m12) - m01 * (m01 * m22 - m12 * m02) + m02 * (m01 * m12 - m11 * m02) =
      (m00 * m11 - m01 * m01) * (m22 + m02 * u + m12 * v) -
      (m00 * m12 - m01 * m02) * (m12 + m01 * u + m11 * v) +
      (m01 * m12 - m11 * m02) * (m02 + m00 * u + m01 * v) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               mul_neg, neg_mul, neg_add, neg_neg]
    have t1 : m00 * m11 * (m02 * u) + -(m00 * m12 * (m01 * u)) + m01 * m12 * (m00 * u) +
              -(m01 * m01 * (m02 * u)) + m01 * m02 * (m01 * u) + -(m11 * m02 * (m00 * u)) = 0 := by
      have c1 : m00 * m11 * (m02 * u) + -(m11 * m02 * (m00 * u)) = 0 := by
        have e : m11 * m02 * (m00 * u) = m00 * m11 * (m02 * u) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have c2 : -(m00 * m12 * (m01 * u)) + m01 * m12 * (m00 * u) = 0 := by
        have e : m01 * m12 * (m00 * u) = m00 * m12 * (m01 * u) := by ac_rfl
        rw [e, neg_add_cancel]
      have c3 : -(m01 * m01 * (m02 * u)) + m01 * m02 * (m01 * u) = 0 := by
        have e : m01 * m02 * (m01 * u) = m01 * m01 * (m02 * u) := by ac_rfl
        rw [e, neg_add_cancel]
      have hre : m00 * m11 * (m02 * u) + -(m00 * m12 * (m01 * u)) + m01 * m12 * (m00 * u) +
          -(m01 * m01 * (m02 * u)) + m01 * m02 * (m01 * u) + -(m11 * m02 * (m00 * u)) =
          (m00 * m11 * (m02 * u) + -(m11 * m02 * (m00 * u))) +
          (-(m00 * m12 * (m01 * u)) + m01 * m12 * (m00 * u)) +
          (-(m01 * m01 * (m02 * u)) + m01 * m02 * (m01 * u)) := by ac_rfl
      rw [hre, c1, c2, c3, add_zero, add_zero]
    have t2 : m00 * m11 * (m12 * v) + -(m00 * m12 * (m11 * v)) + m01 * m12 * (m01 * v) +
              -(m01 * m01 * (m12 * v)) + m01 * m02 * (m11 * v) + -(m11 * m02 * (m01 * v)) = 0 := by
      have c1 : m00 * m11 * (m12 * v) + -(m00 * m12 * (m11 * v)) = 0 := by
        have e : m00 * m12 * (m11 * v) = m00 * m11 * (m12 * v) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have c2 : m01 * m12 * (m01 * v) + -(m01 * m01 * (m12 * v)) = 0 := by
        have e : m01 * m12 * (m01 * v) = m01 * m01 * (m12 * v) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have c3 : m01 * m02 * (m11 * v) + -(m11 * m02 * (m01 * v)) = 0 := by
        have e : m11 * m02 * (m01 * v) = m01 * m02 * (m11 * v) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have hre : m00 * m11 * (m12 * v) + -(m00 * m12 * (m11 * v)) + m01 * m12 * (m01 * v) +
          -(m01 * m01 * (m12 * v)) + m01 * m02 * (m11 * v) + -(m11 * m02 * (m01 * v)) =
          (m00 * m11 * (m12 * v) + -(m00 * m12 * (m11 * v))) +
          (m01 * m12 * (m01 * v) + -(m01 * m01 * (m12 * v))) +
          (m01 * m02 * (m11 * v) + -(m11 * m02 * (m01 * v))) := by ac_rfl
      rw [hre, c1, c2, c3, add_zero, add_zero]
    have hmain :
        (m00 * m11 * m22 + -(m01 * m01 * m22) + (m00 * m11 * (m02 * u) + -(m01 * m01 * (m02 * u))) +
          (m00 * m11 * (m12 * v) + -(m01 * m01 * (m12 * v)))) +
        (-(m00 * m12 * m12) + m01 * m02 * m12 + (-(m00 * m12 * (m01 * u)) + m01 * m02 * (m01 * u)) +
          (-(m00 * m12 * (m11 * v)) + m01 * m02 * (m11 * v))) +
        (m01 * m12 * m02 + -(m11 * m02 * m02) + (m01 * m12 * (m00 * u) + -(m11 * m02 * (m00 * u))) +
          (m01 * m12 * (m01 * v) + -(m11 * m02 * (m01 * v)))) =
        (m00 * (m11 * m22) + -(m00 * (m12 * m12)) + (-(m01 * (m01 * m22)) + m01 * (m12 * m02)) +
          (m02 * (m01 * m12) + -(m02 * (m11 * m02)))) +
        (m00 * m11 * (m02 * u) + -(m00 * m12 * (m01 * u)) + m01 * m12 * (m00 * u) +
          -(m01 * m01 * (m02 * u)) + m01 * m02 * (m01 * u) + -(m11 * m02 * (m00 * u))) +
        (m00 * m11 * (m12 * v) + -(m00 * m12 * (m11 * v)) + m01 * m12 * (m01 * v) +
          -(m01 * m01 * (m12 * v)) + m01 * m02 * (m11 * v) + -(m11 * m02 * (m01 * v))) := by
      have e1 : m00 * m11 * m22 = m00 * (m11 * m22) := by ac_rfl
      have e2 : m00 * m12 * m12 = m00 * (m12 * m12) := by ac_rfl
      have e3 : m01 * m01 * m22 = m01 * (m01 * m22) := by ac_rfl
      have e4 : m01 * m02 * m12 = m01 * (m12 * m02) := by ac_rfl
      have e5 : m01 * m12 * m02 = m02 * (m01 * m12) := by ac_rfl
      have e6 : m11 * m02 * m02 = m02 * (m11 * m02) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6]; ac_rfl
    rw [hmain, t1, t2, add_zero, add_zero]
  unfold det3; rw [hlin]
  have z0 : m02 + m00 * u + m01 * v = 0 := by
    have e : m02 + m00 * u + m01 * v = m00 * u + m01 * v + m02 := by ac_rfl
    rw [e, hr0]
  have z1 : m12 + m01 * u + m11 * v = 0 := by
    have e : m12 + m01 * u + m11 * v = m01 * u + m11 * v + m12 := by ac_rfl
    rw [e, hr1]
  have z2 : m22 + m02 * u + m12 * v = 0 := by
    have e : m22 + m02 * u + m12 * v = m02 * u + m12 * v + m22 := by ac_rfl
    rw [e, hr2]
  rw [z0, z1, z2, mul_zero, mul_zero, mul_zero, sub_self, add_zero]

/-- Exact `3 × 3` Bézout resultant of two cubics `a3 c^3 + a2 c^2 + a1 c + a0` and
    `b3 c^3 + b2 c^2 + b1 c + b0` (equals `-Res_c(A, B)` identically). -/
def bezout3 (a3 a2 a1 a0 b3 b2 b1 b0 : K) : K :=
  let d32 := a3 * b2 - a2 * b3
  let d31 := a3 * b1 - a1 * b3
  let d30 := a3 * b0 - a0 * b3
  let d21 := a2 * b1 - a1 * b2
  let d20 := a2 * b0 - a0 * b2
  let d10 := a1 * b0 - a0 * b1
  det3 d32 d31 d30 (d30 + d21) d20 d10

/-- Any common root `c` of two cubics over `[OrderedField K]` forces their Bézout resultant to vanish! -/
theorem bezout3_eq_zero_of_common_root {a3 a2 a1 a0 b3 b2 b1 b0 c : K}
    (hA : a3 * (c * (c * c)) + a2 * (c * c) + a1 * c + a0 = 0)
    (hB : b3 * (c * (c * c)) + b2 * (c * c) + b1 * c + b0 = 0) :
    bezout3 a3 a2 a1 a0 b3 b2 b1 b0 = 0 := by
  unfold bezout3
  let d32 := a3 * b2 - a2 * b3
  let d31 := a3 * b1 - a1 * b3
  let d30 := a3 * b0 - a0 * b3
  let d21 := a2 * b1 - a1 * b2
  let d20 := a2 * b0 - a0 * b2
  let d10 := a1 * b0 - a0 * b1
  have hr0 : d32 * (c * c) + d31 * c + d30 = 0 := by
    have heq : d32 * (c * c) + d31 * c + d30 =
        a3 * (b3 * (c * (c * c)) + b2 * (c * c) + b1 * c + b0) -
        b3 * (a3 * (c * (c * c)) + a2 * (c * c) + a1 * c + a0) := by
      simp only [d32, d31, d30, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 neg_mul, neg_add]
      have hc : a3 * (b3 * (c * (c * c))) + -(b3 * (a3 * (c * (c * c)))) = 0 := by
        have e : b3 * (a3 * (c * (c * c))) = a3 * (b3 * (c * (c * c))) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have e1 : a3 * b2 * (c * c) = a3 * (b2 * (c * c)) := by ac_rfl
      have e2 : a2 * b3 * (c * c) = b3 * (a2 * (c * c)) := by ac_rfl
      have e3 : a3 * b1 * c = a3 * (b1 * c) := by ac_rfl
      have e4 : a1 * b3 * c = b3 * (a1 * c) := by ac_rfl
      have e5 : a0 * b3 = b3 * a0 := OrderedField.mul_comm _ _
      rw [e1, e2, e3, e4, e5]
      have hre : a3 * (b3 * (c * (c * c))) + a3 * (b2 * (c * c)) + a3 * (b1 * c) + a3 * b0 +
          (-(b3 * (a3 * (c * (c * c)))) + -(b3 * (a2 * (c * c))) + -(b3 * (a1 * c)) + -(b3 * a0)) =
          (a3 * (b2 * (c * c)) + -(b3 * (a2 * (c * c))) + (a3 * (b1 * c) + -(b3 * (a1 * c))) +
            (a3 * b0 + -(b3 * a0))) + (a3 * (b3 * (c * (c * c))) + -(b3 * (a3 * (c * (c * c))))) := by ac_rfl
      rw [hre, hc, add_zero]
    rw [heq, hA, hB, mul_zero, mul_zero, sub_self]
  have hr1 : d31 * (c * c) + (d30 + d21) * c + d20 = 0 := by
    have heq : d31 * (c * c) + (d30 + d21) * c + d20 =
        (a3 * c + a2) * (b3 * (c * (c * c)) + b2 * (c * c) + b1 * c + b0) -
        (b3 * c + b2) * (a3 * (c * (c * c)) + a2 * (c * c) + a1 * c + a0) := by
      simp only [d31, d30, d21, d20, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                 neg_mul, neg_add]
      have c1 : a3 * c * (b3 * (c * (c * c))) + -(b3 * c * (a3 * (c * (c * c)))) = 0 := by
        have e : b3 * c * (a3 * (c * (c * c))) = a3 * c * (b3 * (c * (c * c))) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have c2 : a3 * c * (b2 * (c * c)) + -(b2 * (a3 * (c * (c * c)))) = 0 := by
        have e : b2 * (a3 * (c * (c * c))) = a3 * c * (b2 * (c * c)) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have c3 : a2 * (b3 * (c * (c * c))) + -(b3 * c * (a2 * (c * c))) = 0 := by
        have e : b3 * c * (a2 * (c * c)) = a2 * (b3 * (c * (c * c))) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have c4 : a2 * (b2 * (c * c)) + -(b2 * (a2 * (c * c))) = 0 := by
        have e : b2 * (a2 * (c * c)) = a2 * (b2 * (c * c)) := by ac_rfl
        rw [e, OrderedField.add_neg_cancel]
      have e1 : a3 * b1 * (c * c) = a3 * c * (b1 * c) := by ac_rfl
      have e2 : a1 * b3 * (c * c) = b3 * c * (a1 * c) := by ac_rfl
      have e3 : a3 * b0 * c = a3 * c * b0 := by ac_rfl
      have e4 : a0 * b3 * c = b3 * c * a0 := by ac_rfl
      have e5 : a2 * b1 * c = a2 * (b1 * c) := by ac_rfl
      have e6 : a1 * b2 * c = b2 * (a1 * c) := by ac_rfl
      have e7 : a0 * b2 = b2 * a0 := OrderedField.mul_comm _ _
      rw [e1, e2, e3, e4, e5, e6, e7]
      have hre :
          (a3 * c * (b3 * (c * (c * c))) + a2 * (b3 * (c * (c * c)))) +
          (a3 * c * (b2 * (c * c)) + a2 * (b2 * (c * c))) +
          (a3 * c * (b1 * c) + a2 * (b1 * c)) + (a3 * c * b0 + a2 * b0) +
          ((-(b3 * c * (a3 * (c * (c * c)))) + -(b2 * (a3 * (c * (c * c))))) +
           (-(b3 * c * (a2 * (c * c))) + -(b2 * (a2 * (c * c)))) +
           (-(b3 * c * (a1 * c)) + -(b2 * (a1 * c))) + (-(b3 * c * a0) + -(b2 * a0))) =
          (a3 * c * (b1 * c) + -(b3 * c * (a1 * c)) +
            (a3 * c * b0 + -(b3 * c * a0) + (a2 * (b1 * c) + -(b2 * (a1 * c)))) +
            (a2 * b0 + -(b2 * a0))) +
          ((a3 * c * (b3 * (c * (c * c))) + -(b3 * c * (a3 * (c * (c * c))))) +
           (a3 * c * (b2 * (c * c)) + -(b2 * (a3 * (c * (c * c))))) +
           (a2 * (b3 * (c * (c * c))) + -(b3 * c * (a2 * (c * c)))) +
           (a2 * (b2 * (c * c)) + -(b2 * (a2 * (c * c))))) := by ac_rfl
      rw [hre, c1, c2, c3, c4, add_zero, add_zero, add_zero, add_zero]
    rw [heq, hA, hB, mul_zero, mul_zero, sub_self]
  have hr2 : d30 * (c * c) + d20 * c + d10 = 0 := by
    by_cases hc0 : c = 0
    · subst hc0
      simp only [mul_zero, OrderedField.zero_add] at hA hB
      simp only [d30, d20, d10, hA, hB, mul_zero, zero_mul, sub_self, add_zero]
    · apply mul_right_cancel hc0
      rw [OrderedField.mul_comm _ c, zero_mul]
      have heq : c * (d30 * (c * c) + d20 * c + d10) =
          b0 * (a3 * (c * (c * c)) + a2 * (c * c) + a1 * c + a0) -
          a0 * (b3 * (c * (c * c)) + b2 * (c * c) + b1 * c + b0) := by
        simp only [d30, d20, d10, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
                   mul_neg, neg_mul, neg_add]
        have hc : b0 * a0 + -(a0 * b0) = 0 := by
          rw [OrderedField.mul_comm b0 a0, OrderedField.add_neg_cancel]
        have e1 : c * (a3 * b0 * (c * c)) = b0 * (a3 * (c * (c * c))) := by ac_rfl
        have e2 : c * (a0 * b3 * (c * c)) = a0 * (b3 * (c * (c * c))) := by ac_rfl
        have e3 : c * (a2 * b0 * c) = b0 * (a2 * (c * c)) := by ac_rfl
        have e4 : c * (a0 * b2 * c) = a0 * (b2 * (c * c)) := by ac_rfl
        have e5 : c * (a1 * b0) = b0 * (a1 * c) := by ac_rfl
        have e6 : c * (a0 * b1) = a0 * (b1 * c) := by ac_rfl
        rw [e1, e2, e3, e4, e5, e6]
        have hre : b0 * (a3 * (c * (c * c))) + b0 * (a2 * (c * c)) + b0 * (a1 * c) + b0 * a0 +
            (-(a0 * (b3 * (c * (c * c)))) + -(a0 * (b2 * (c * c))) + -(a0 * (b1 * c)) + -(a0 * b0)) =
            (b0 * (a3 * (c * (c * c))) + -(a0 * (b3 * (c * (c * c)))) +
              (b0 * (a2 * (c * c)) + -(a0 * (b2 * (c * c)))) +
              (b0 * (a1 * c) + -(a0 * (b1 * c)))) + (b0 * a0 + -(a0 * b0)) := by ac_rfl
        rw [hre, hc, add_zero]
      rw [heq, hA, hB, mul_zero, mul_zero, sub_self]
  exact det3_eq_zero_of_kernel hr0 hr1 hr2

/-- Exact `3 × 3` vector Sylvester PSD theorem via Schur complement. -/
theorem sylvester3_nonneg {p00 p01 p02 p11 p12 p22 : K}
    (hd1 : 0 < p00)
    (hd2 : 0 < p00 * p11 - p01 * p01)
    (hd3 : 0 ≤ det3 p00 p01 p02 p11 p12 p22)
    (z0 z1 z2 : E) :
    0 ≤ quad3 p00 p01 p02 p11 p12 p22 z0 z1 z2 := by
  let t11 := p00 * p11 - p01 * p01
  let t12 := p00 * p12 - p01 * p02
  let t22 := p00 * p22 - p02 * p02
  have hdet_id : t11 * t22 - t12 * t12 = p00 * det3 p00 p01 p02 p11 p12 p22 := by
    simp only [t11, t12, t22, det3]
    have hms : ∀ a b c d : K, (a - b) * (c - d) = a * c - a * d - b * c + b * d := by
      intro a b c d
      rw [right_distrib_sub, left_distrib_sub, left_distrib_sub]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_assoc]
    rw [hms, hms]
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg, neg_add, neg_neg, mul_neg]
    have h1 : (p01 * p01) * (p02 * p02) = (p01 * p02) * (p01 * p02) := by ac_rfl
    have h2 : (p00 * p11) * (p00 * p22) = p00 * (p00 * (p11 * p22)) := by ac_rfl
    have h3 : (p00 * p12) * (p00 * p12) = p00 * (p00 * (p12 * p12)) := by ac_rfl
    have h4 : (p01 * p01) * (p00 * p22) = p00 * (p01 * (p01 * p22)) := by ac_rfl
    have h5 : (p00 * p11) * (p02 * p02) = p00 * (p02 * (p11 * p02)) := by ac_rfl
    have h6 : (p00 * p12) * (p01 * p02) = p00 * (p01 * (p12 * p02)) := by ac_rfl
    have h7 : (p01 * p02) * (p00 * p12) = p00 * (p02 * (p01 * p12)) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h7]
    have hcancel :
        (p00 * (p00 * (p11 * p22)) + -(p00 * (p02 * (p11 * p02))) + -(p00 * (p01 * (p01 * p22))) +
          (p01 * p02) * (p01 * p02)) +
        (-(p00 * (p00 * (p12 * p12))) + p00 * (p01 * (p12 * p02)) + p00 * (p02 * (p01 * p12)) +
          -((p01 * p02) * (p01 * p02))) =
        (p00 * (p00 * (p11 * p22)) + -(p00 * (p00 * (p12 * p12))) +
          (-(p00 * (p01 * (p01 * p22))) + p00 * (p01 * (p12 * p02))) +
          (p00 * (p02 * (p01 * p12)) + -(p00 * (p02 * (p11 * p02))))) +
        ((p01 * p02) * (p01 * p02) + -((p01 * p02) * (p01 * p02))) := by ac_rfl
    rw [hcancel, OrderedField.add_neg_cancel, add_zero]
  have ht2 : 0 ≤ t11 * t22 - t12 * t12 := by
    rw [hdet_id]; exact OrderedField.mul_nonneg (le_of_lt hd1) hd3
  have hschur := sylvester2_nonneg hd2 ht2 z1 z2
  let w : E := InnerSpace.smul p00 z0 + InnerSpace.smul p01 z1 + InnerSpace.smul p02 z2
  have hquad_id :
      p00 * quad3 p00 p01 p02 p11 p12 p22 z0 z1 z2 =
        nsq w + (t11 * nsq z1 + twoK K * t12 * InnerSpace.ip z1 z2 + t22 * nsq z2) := by
    simp only [w, quad3, nsq_add, nsq_smul, InnerSpace.ip_add_left, InnerSpace.ip_smul_left, ip_smul_right,
               OrderedField.left_distrib, right_distrib, t11, t12, t22,
               OrderedField.sub_eq_add_neg, mul_neg, neg_mul]
    have h1 : p00 * (p00 * nsq z0) = p00 * p00 * nsq z0 := by ac_rfl
    have h2 : p00 * (twoK K * p01 * InnerSpace.ip z0 z1) =
        twoK K * (p00 * (p01 * InnerSpace.ip z0 z1)) := by ac_rfl
    have h3 : p00 * (twoK K * p02 * InnerSpace.ip z0 z2) =
        twoK K * (p00 * (p02 * InnerSpace.ip z0 z2)) := by ac_rfl
    have h4 : p00 * (p11 * nsq z1) = p00 * p11 * nsq z1 := by ac_rfl
    have h5 : p00 * (twoK K * p12 * InnerSpace.ip z1 z2) =
        twoK K * (p00 * p12) * InnerSpace.ip z1 z2 := by ac_rfl
    have h6 : p00 * (p22 * nsq z2) = p00 * p22 * nsq z2 := by ac_rfl
    have h7 : twoK K * (p01 * (p02 * InnerSpace.ip z1 z2)) =
        twoK K * (p01 * p02) * InnerSpace.ip z1 z2 := by ac_rfl
    have h8 : twoK K * (p02 * (p00 * InnerSpace.ip z0 z2)) =
        twoK K * (p00 * (p02 * InnerSpace.ip z0 z2)) := by ac_rfl
    have h9 : twoK K * (p01 * (p00 * InnerSpace.ip z0 z1)) =
        twoK K * (p00 * (p01 * InnerSpace.ip z0 z1)) := by ac_rfl
    have h10 : twoK K * (p02 * (p01 * InnerSpace.ip z1 z2)) =
        twoK K * (p01 * p02) * InnerSpace.ip z1 z2 := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h8, h9, h10]
    have c1 : p01 * p01 * nsq z1 + -(p01 * p01 * nsq z1) = 0 := OrderedField.add_neg_cancel _
    have c2 : p02 * p02 * nsq z2 + -(p02 * p02 * nsq z2) = 0 := OrderedField.add_neg_cancel _
    have c3 : twoK K * (p01 * p02) * InnerSpace.ip z1 z2 +
        -(twoK K * (p01 * p02) * InnerSpace.ip z1 z2) = 0 := OrderedField.add_neg_cancel _
    have hrhs :
        (p00 * p00 * nsq z0 + twoK K * (p00 * (p01 * InnerSpace.ip z0 z1)) + p01 * p01 * nsq z1 +
          (twoK K * (p00 * (p02 * InnerSpace.ip z0 z2)) +
            twoK K * (p01 * p02) * InnerSpace.ip z1 z2) +
          p02 * p02 * nsq z2) +
        (p00 * p11 * nsq z1 + -(p01 * p01 * nsq z1) +
          (twoK K * (p00 * p12) * InnerSpace.ip z1 z2 +
            -(twoK K * (p01 * p02) * InnerSpace.ip z1 z2)) +
          (p00 * p22 * nsq z2 + -(p02 * p02 * nsq z2))) =
        (p00 * p00 * nsq z0 + twoK K * (p00 * (p01 * InnerSpace.ip z0 z1)) +
          twoK K * (p00 * (p02 * InnerSpace.ip z0 z2)) + p00 * p11 * nsq z1 +
          twoK K * (p00 * p12) * InnerSpace.ip z1 z2 + p00 * p22 * nsq z2) +
        ((p01 * p01 * nsq z1 + -(p01 * p01 * nsq z1)) +
          (twoK K * (p01 * p02) * InnerSpace.ip z1 z2 +
            -(twoK K * (p01 * p02) * InnerSpace.ip z1 z2)) +
          (p02 * p02 * nsq z2 + -(p02 * p02 * nsq z2))) := by ac_rfl
    rw [hrhs, c1, c2, c3, add_zero, add_zero, add_zero]
  exact nonneg_of_mul_nonneg_left hd1 (by rw [hquad_id]; exact add_nonneg (nsq_nonneg w) hschur)

/-- Exact `4 × 4` symmetric matrix Schur-complement vector Sylvester PSD theorem. -/
theorem sylvester4_schur_nonneg
    {s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : K}
    (hd1 : 0 < s00)
    (hd2 : 0 < s00 * s11 - s01 * s01)
    (hd3 : 0 < det3 s00 s01 s02 s11 s12 s22)
    (hd4_schur : 0 ≤ det3 (s00 * s11 - s01 * s01) (s00 * s12 - s01 * s02) (s00 * s13 - s01 * s03)
                          (s00 * s22 - s02 * s02) (s00 * s23 - s02 * s03) (s00 * s33 - s03 * s03))
    (z0 z1 z2 z3 : E) :
    0 ≤ quad4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 z0 z1 z2 z3 := by
  let t11 := s00 * s11 - s01 * s01
  let t12 := s00 * s12 - s01 * s02
  let t13 := s00 * s13 - s01 * s03
  let t22 := s00 * s22 - s02 * s02
  let t23 := s00 * s23 - s02 * s03
  let t33 := s00 * s33 - s03 * s03
  have ht2_id : t11 * t22 - t12 * t12 = s00 * det3 s00 s01 s02 s11 s12 s22 := by
    simp only [t11, t12, t22, det3]
    have hms : ∀ a b c d : K, (a - b) * (c - d) = a * c - a * d - b * c + b * d := by
      intro a b c d
      rw [right_distrib_sub, left_distrib_sub, left_distrib_sub]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_assoc]
    rw [hms, hms]
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg, neg_add, neg_neg, mul_neg]
    have h1 : (s01 * s01) * (s02 * s02) = (s01 * s02) * (s01 * s02) := by ac_rfl
    have h2 : (s00 * s11) * (s00 * s22) = s00 * (s00 * (s11 * s22)) := by ac_rfl
    have h3 : (s00 * s12) * (s00 * s12) = s00 * (s00 * (s12 * s12)) := by ac_rfl
    have h4 : (s01 * s01) * (s00 * s22) = s00 * (s01 * (s01 * s22)) := by ac_rfl
    have h5 : (s00 * s11) * (s02 * s02) = s00 * (s02 * (s11 * s02)) := by ac_rfl
    have h6 : (s00 * s12) * (s01 * s02) = s00 * (s01 * (s12 * s02)) := by ac_rfl
    have h7 : (s01 * s02) * (s00 * s12) = s00 * (s02 * (s01 * s12)) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h7]
    have hcancel :
        (s00 * (s00 * (s11 * s22)) + -(s00 * (s02 * (s11 * s02))) + -(s00 * (s01 * (s01 * s22))) +
          (s01 * s02) * (s01 * s02)) +
        (-(s00 * (s00 * (s12 * s12))) + s00 * (s01 * (s12 * s02)) + s00 * (s02 * (s01 * s12)) +
          -((s01 * s02) * (s01 * s02))) =
        (s00 * (s00 * (s11 * s22)) + -(s00 * (s00 * (s12 * s12))) +
          (-(s00 * (s01 * (s01 * s22))) + s00 * (s01 * (s12 * s02))) +
          (s00 * (s02 * (s01 * s12)) + -(s00 * (s02 * (s11 * s02))))) +
        ((s01 * s02) * (s01 * s02) + -((s01 * s02) * (s01 * s02))) := by ac_rfl
    rw [hcancel, OrderedField.add_neg_cancel, add_zero]
  have ht2_pos : 0 < t11 * t22 - t12 * t12 := by
    rw [ht2_id]; exact OrderedField.mul_pos hd1 hd3
  have hschur := sylvester3_nonneg hd2 ht2_pos hd4_schur z1 z2 z3
  let w : E := InnerSpace.smul s00 z0 + InnerSpace.smul s01 z1 +
               InnerSpace.smul s02 z2 + InnerSpace.smul s03 z3
  have hquad_id :
      s00 * quad4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 z0 z1 z2 z3 =
        nsq w + quad3 t11 t12 t13 t22 t23 t33 z1 z2 z3 := by
    simp only [w, quad4, quad3, nsq_add, nsq_smul, InnerSpace.ip_add_left, InnerSpace.ip_smul_left, ip_smul_right,
               OrderedField.left_distrib, right_distrib,
               t11, t12, t13, t22, t23, t33, OrderedField.sub_eq_add_neg, mul_neg, neg_mul]
    have h00 : s00 * (s00 * nsq z0) = s00 * s00 * nsq z0 := by ac_rfl
    have h01 : s00 * (twoK K * s01 * InnerSpace.ip z0 z1) =
        twoK K * (s00 * (s01 * InnerSpace.ip z0 z1)) := by ac_rfl
    have h02 : s00 * (twoK K * s02 * InnerSpace.ip z0 z2) =
        twoK K * (s00 * (s02 * InnerSpace.ip z0 z2)) := by ac_rfl
    have h03 : s00 * (twoK K * s03 * InnerSpace.ip z0 z3) =
        twoK K * (s00 * (s03 * InnerSpace.ip z0 z3)) := by ac_rfl
    have h11 : s00 * (s11 * nsq z1) = s00 * s11 * nsq z1 := by ac_rfl
    have h12 : s00 * (twoK K * s12 * InnerSpace.ip z1 z2) =
        twoK K * (s00 * s12) * InnerSpace.ip z1 z2 := by ac_rfl
    have h13 : s00 * (twoK K * s13 * InnerSpace.ip z1 z3) =
        twoK K * (s00 * s13) * InnerSpace.ip z1 z3 := by ac_rfl
    have h22 : s00 * (s22 * nsq z2) = s00 * s22 * nsq z2 := by ac_rfl
    have h23 : s00 * (twoK K * s23 * InnerSpace.ip z2 z3) =
        twoK K * (s00 * s23) * InnerSpace.ip z2 z3 := by ac_rfl
    have h33 : s00 * (s33 * nsq z3) = s00 * s33 * nsq z3 := by ac_rfl
    have q01 : twoK K * (s01 * (s00 * InnerSpace.ip z0 z1)) =
        twoK K * (s00 * (s01 * InnerSpace.ip z0 z1)) := by ac_rfl
    have q02 : twoK K * (s02 * (s00 * InnerSpace.ip z0 z2)) =
        twoK K * (s00 * (s02 * InnerSpace.ip z0 z2)) := by ac_rfl
    have q03 : twoK K * (s03 * (s00 * InnerSpace.ip z0 z3)) =
        twoK K * (s00 * (s03 * InnerSpace.ip z0 z3)) := by ac_rfl
    have q12 : twoK K * (s02 * (s01 * InnerSpace.ip z1 z2)) =
        twoK K * (s01 * s02) * InnerSpace.ip z1 z2 := by ac_rfl
    have q13 : twoK K * (s03 * (s01 * InnerSpace.ip z1 z3)) =
        twoK K * (s01 * s03) * InnerSpace.ip z1 z3 := by ac_rfl
    have q23 : twoK K * (s03 * (s02 * InnerSpace.ip z2 z3)) =
        twoK K * (s02 * s03) * InnerSpace.ip z2 z3 := by ac_rfl
    rw [h00, h01, h02, h03, h11, h12, h13, h22, h23, h33, q01, q02, q03, q12, q13, q23]
    have c11 : s01 * s01 * nsq z1 + -(s01 * s01 * nsq z1) = 0 := OrderedField.add_neg_cancel _
    have c22 : s02 * s02 * nsq z2 + -(s02 * s02 * nsq z2) = 0 := OrderedField.add_neg_cancel _
    have c33 : s03 * s03 * nsq z3 + -(s03 * s03 * nsq z3) = 0 := OrderedField.add_neg_cancel _
    have c12 : twoK K * (s01 * s02) * InnerSpace.ip z1 z2 +
        -(twoK K * (s01 * s02) * InnerSpace.ip z1 z2) = 0 := OrderedField.add_neg_cancel _
    have c13 : twoK K * (s01 * s03) * InnerSpace.ip z1 z3 +
        -(twoK K * (s01 * s03) * InnerSpace.ip z1 z3) = 0 := OrderedField.add_neg_cancel _
    have c23 : twoK K * (s02 * s03) * InnerSpace.ip z2 z3 +
        -(twoK K * (s02 * s03) * InnerSpace.ip z2 z3) = 0 := OrderedField.add_neg_cancel _
    have hrhs :
        (s00 * s00 * nsq z0 + twoK K * (s00 * (s01 * InnerSpace.ip z0 z1)) + s01 * s01 * nsq z1 +
          (twoK K * (s00 * (s02 * InnerSpace.ip z0 z2)) +
            twoK K * (s01 * s02) * InnerSpace.ip z1 z2) +
          s02 * s02 * nsq z2 +
          (twoK K * (s00 * (s03 * InnerSpace.ip z0 z3)) +
            twoK K * (s01 * s03) * InnerSpace.ip z1 z3 +
            twoK K * (s02 * s03) * InnerSpace.ip z2 z3) +
          s03 * s03 * nsq z3) +
        (s00 * s11 * nsq z1 + -(s01 * s01 * nsq z1) +
          (twoK K * (s00 * s12) * InnerSpace.ip z1 z2 +
            -(twoK K * (s01 * s02) * InnerSpace.ip z1 z2)) +
          (twoK K * (s00 * s13) * InnerSpace.ip z1 z3 +
            -(twoK K * (s01 * s03) * InnerSpace.ip z1 z3)) +
          (s00 * s22 * nsq z2 + -(s02 * s02 * nsq z2)) +
          (twoK K * (s00 * s23) * InnerSpace.ip z2 z3 +
            -(twoK K * (s02 * s03) * InnerSpace.ip z2 z3)) +
          (s00 * s33 * nsq z3 + -(s03 * s03 * nsq z3))) =
        (s00 * s00 * nsq z0 + twoK K * (s00 * (s01 * InnerSpace.ip z0 z1)) +
          twoK K * (s00 * (s02 * InnerSpace.ip z0 z2)) +
          twoK K * (s00 * (s03 * InnerSpace.ip z0 z3)) +
          s00 * s11 * nsq z1 + twoK K * (s00 * s12) * InnerSpace.ip z1 z2 +
          twoK K * (s00 * s13) * InnerSpace.ip z1 z3 + s00 * s22 * nsq z2 +
          twoK K * (s00 * s23) * InnerSpace.ip z2 z3 + s00 * s33 * nsq z3) +
        ((s01 * s01 * nsq z1 + -(s01 * s01 * nsq z1)) +
          (s02 * s02 * nsq z2 + -(s02 * s02 * nsq z2)) +
          (s03 * s03 * nsq z3 + -(s03 * s03 * nsq z3)) +
          (twoK K * (s01 * s02) * InnerSpace.ip z1 z2 +
            -(twoK K * (s01 * s02) * InnerSpace.ip z1 z2)) +
          (twoK K * (s01 * s03) * InnerSpace.ip z1 z3 +
            -(twoK K * (s01 * s03) * InnerSpace.ip z1 z3)) +
          (twoK K * (s02 * s03) * InnerSpace.ip z2 z3 +
            -(twoK K * (s02 * s03) * InnerSpace.ip z2 z3))) := by ac_rfl
    rw [hrhs, c11, c22, c33, c12, c13, c23, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
  exact nonneg_of_mul_nonneg_left hd1 (by rw [hquad_id]; exact add_nonneg (nsq_nonneg w) hschur)

/-- Exact `4 × 4` determinant of symmetric matrix via cofactor expansion along row 0. -/
def det4 (s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : K) : K :=
  let c0 := s11 * (s22 * s33 - s23 * s23) - s12 * (s12 * s33 - s23 * s13) + s13 * (s12 * s23 - s22 * s13)
  let c1 := s01 * (s22 * s33 - s23 * s23) - s12 * (s02 * s33 - s23 * s03) + s13 * (s02 * s23 - s22 * s03)
  let c2 := s01 * (s12 * s33 - s23 * s13) - s11 * (s02 * s33 - s23 * s03) + s13 * (s02 * s13 - s12 * s03)
  let c3 := s01 * (s12 * s23 - s22 * s13) - s11 * (s02 * s23 - s22 * s03) + s12 * (s02 * s13 - s12 * s03)
  s00 * c0 - s01 * c1 + s02 * c2 - s03 * c3

/-- Sylvester determinant identity: the `3 × 3` determinant of the scaled Schur complement
    `T = s00 * S_{1..3, 1..3} - s0 * s0ᵀ` equals `s00² * det4(S)`. -/
theorem det3_schur_eq_sq_mul_det4 (s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : K) :
    det3 (s00 * s11 - s01 * s01) (s00 * s12 - s01 * s02) (s00 * s13 - s01 * s03)
         (s00 * s22 - s02 * s02) (s00 * s23 - s02 * s03) (s00 * s33 - s03 * s03) =
      (s00 * s00) * det4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 := by
  -- Use multilinearity of 3x3 determinant on rows R_i = s00 * A_i - s0i * v where v = (s01, s02, s03):
  -- Any two rows containing v give 0 (linearly dependent!), so:
  -- det(s00*A1 - s01*v, s00*A2 - s02*v, s00*A3 - s03*v)
  -- = s00^3 * det(A1, A2, A3) - s00^2 * (s01*det(v, A2, A3) + s02*det(A1, v, A3) + s03*det(A1, A2, v))
  -- = s00^2 * (s00 * c0 - s01 * c1 + s02 * c2 - s03 * c3)!
  let d3 := fun (a1 a2 a3 b1 b2 b3 c1 c2 c3 : K) =>
    a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
  have hd3_row1 : ∀ a1 a2 a3 p1 p2 p3 b1 b2 b3 c1 c2 c3 : K,
      d3 (a1 - p1) (a2 - p2) (a3 - p3) b1 b2 b3 c1 c2 c3 =
      d3 a1 a2 a3 b1 b2 b3 c1 c2 c3 - d3 p1 p2 p3 b1 b2 b3 c1 c2 c3 := by
    intro a1 a2 a3 p1 p2 p3 b1 b2 b3 c1 c2 c3
    simp only [d3, OrderedField.sub_eq_add_neg, right_distrib, neg_mul, neg_add, neg_neg]; ac_rfl
  have hd3_row2 : ∀ a1 a2 a3 b1 b2 b3 q1 q2 q3 c1 c2 c3 : K,
      d3 a1 a2 a3 (b1 - q1) (b2 - q2) (b3 - q3) c1 c2 c3 =
      d3 a1 a2 a3 b1 b2 b3 c1 c2 c3 - d3 a1 a2 a3 q1 q2 q3 c1 c2 c3 := by
    intro a1 a2 a3 b1 b2 b3 q1 q2 q3 c1 c2 c3
    simp only [d3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
               mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
  have hd3_row3 : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 r1 r2 r3 : K,
      d3 a1 a2 a3 b1 b2 b3 (c1 - r1) (c2 - r2) (c3 - r3) =
      d3 a1 a2 a3 b1 b2 b3 c1 c2 c3 - d3 a1 a2 a3 b1 b2 b3 r1 r2 r3 := by
    intro a1 a2 a3 b1 b2 b3 c1 c2 c3 r1 r2 r3
    simp only [d3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]; ac_rfl
  have hd3_scale1 : ∀ k a1 a2 a3 b1 b2 b3 c1 c2 c3 : K,
      d3 (k * a1) (k * a2) (k * a3) b1 b2 b3 c1 c2 c3 = k * d3 a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    intro k a1 a2 a3 b1 b2 b3 c1 c2 c3
    simp only [d3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, OrderedField.mul_assoc]
  have hd3_scale2 : ∀ k a1 a2 a3 b1 b2 b3 c1 c2 c3 : K,
      d3 a1 a2 a3 (k * b1) (k * b2) (k * b3) c1 c2 c3 = k * d3 a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    intro k a1 a2 a3 b1 b2 b3 c1 c2 c3
    simp only [d3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have t1 : a1 * (k * b2 * c3) = k * (a1 * (b2 * c3)) := by ac_rfl
    have t2 : a1 * (k * b3 * c2) = k * (a1 * (b3 * c2)) := by ac_rfl
    have t3 : a2 * (k * b1 * c3) = k * (a2 * (b1 * c3)) := by ac_rfl
    have t4 : a2 * (k * b3 * c1) = k * (a2 * (b3 * c1)) := by ac_rfl
    have t5 : a3 * (k * b1 * c2) = k * (a3 * (b1 * c2)) := by ac_rfl
    have t6 : a3 * (k * b2 * c1) = k * (a3 * (b2 * c1)) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]
  have hd3_scale3 : ∀ k a1 a2 a3 b1 b2 b3 c1 c2 c3 : K,
      d3 a1 a2 a3 b1 b2 b3 (k * c1) (k * c2) (k * c3) = k * d3 a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    intro k a1 a2 a3 b1 b2 b3 c1 c2 c3
    simp only [d3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have t1 : a1 * (b2 * (k * c3)) = k * (a1 * (b2 * c3)) := by ac_rfl
    have t2 : a1 * (b3 * (k * c2)) = k * (a1 * (b3 * c2)) := by ac_rfl
    have t3 : a2 * (b1 * (k * c3)) = k * (a2 * (b1 * c3)) := by ac_rfl
    have t4 : a2 * (b3 * (k * c1)) = k * (a2 * (b3 * c1)) := by ac_rfl
    have t5 : a3 * (b1 * (k * c2)) = k * (a3 * (b1 * c2)) := by ac_rfl
    have t6 : a3 * (b2 * (k * c1)) = k * (a3 * (b2 * c1)) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]
  have hd3_dup12 : ∀ v1 v2 v3 c1 c2 c3 : K, d3 v1 v2 v3 v1 v2 v3 c1 c2 c3 = 0 := by
    intro v1 v2 v3 c1 c2 c3
    simp only [d3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
    have m1 : v1 * (v2 * c3) = v2 * (v1 * c3) := by ac_rfl
    have m2 : v1 * (v3 * c2) = v3 * (v1 * c2) := by ac_rfl
    have m3 : v2 * (v3 * c1) = v3 * (v2 * c1) := by ac_rfl
    rw [m1, m2, m3]
    have r : (v2 * (v1 * c3) + -(v3 * (v1 * c2))) + (-(v2 * (v1 * c3)) + v3 * (v2 * c1)) +
        (v3 * (v1 * c2) + -(v3 * (v2 * c1))) =
      (v2 * (v1 * c3) + -(v2 * (v1 * c3))) + (v3 * (v1 * c2) + -(v3 * (v1 * c2))) +
        (v3 * (v2 * c1) + -(v3 * (v2 * c1))) := by ac_rfl
    rw [r, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, add_zero, add_zero]
  have hd3_dup13 : ∀ v1 v2 v3 b1 b2 b3 : K, d3 v1 v2 v3 b1 b2 b3 v1 v2 v3 = 0 := by
    intro v1 v2 v3 b1 b2 b3
    simp only [d3, OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
    have m1 : v1 * (b2 * v3) = v3 * (b2 * v1) := by ac_rfl
    have m2 : v1 * (b3 * v2) = v2 * (b3 * v1) := by ac_rfl
    have m3 : v2 * (b1 * v3) = v3 * (b1 * v2) := by ac_rfl
    rw [m1, m2, m3]
    have r : (v3 * (b2 * v1) + -(v2 * (b3 * v1))) + (-(v3 * (b1 * v2)) + v2 * (b3 * v1)) +
        (v3 * (b1 * v2) + -(v3 * (b2 * v1))) =
      (v3 * (b2 * v1) + -(v3 * (b2 * v1))) + (v2 * (b3 * v1) + -(v2 * (b3 * v1))) +
        (v3 * (b1 * v2) + -(v3 * (b1 * v2))) := by ac_rfl
    rw [r, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, add_zero, add_zero]
  have hd3_dup23 : ∀ a1 a2 a3 v1 v2 v3 : K, d3 a1 a2 a3 v1 v2 v3 v1 v2 v3 = 0 := by
    intro a1 a2 a3 v1 v2 v3
    simp only [d3, OrderedField.sub_eq_add_neg]
    have c1 : v2 * v3 + -(v3 * v2) = 0 := by rw [OrderedField.mul_comm v3 v2, OrderedField.add_neg_cancel]
    have c2 : v1 * v3 + -(v3 * v1) = 0 := by rw [OrderedField.mul_comm v3 v1, OrderedField.add_neg_cancel]
    have c3 : v1 * v2 + -(v2 * v1) = 0 := by rw [OrderedField.mul_comm v2 v1, OrderedField.add_neg_cancel]
    rw [c1, c2, c3, mul_zero, mul_zero, mul_zero, neg_zero, add_zero, add_zero]
  have hgoal_lhs :
      det3 (s00 * s11 - s01 * s01) (s00 * s12 - s01 * s02) (s00 * s13 - s01 * s03)
           (s00 * s22 - s02 * s02) (s00 * s23 - s02 * s03) (s00 * s33 - s03 * s03) =
      d3 (s00 * s11 - s01 * s01) (s00 * s12 - s01 * s02) (s00 * s13 - s01 * s03)
         (s00 * s12 - s02 * s01) (s00 * s22 - s02 * s02) (s00 * s23 - s02 * s03)
         (s00 * s13 - s03 * s01) (s00 * s23 - s03 * s02) (s00 * s33 - s03 * s03) := by
    unfold det3; dsimp only [d3]
    have e1 : s01 * s02 = s02 * s01 := OrderedField.mul_comm _ _
    have e2 : s01 * s03 = s03 * s01 := OrderedField.mul_comm _ _
    have e3 : s02 * s03 = s03 * s02 := OrderedField.mul_comm _ _
    rw [e1, e2, e3]
  rw [hgoal_lhs]
  rw [hd3_row1, hd3_row2, hd3_row2, hd3_row3, hd3_row3, hd3_row3, hd3_row3]
  simp only [hd3_scale1, hd3_scale2, hd3_scale3, hd3_dup12, hd3_dup13, hd3_dup23,
             mul_zero, sub_zero]
  -- Match the 4 surviving terms with (s00 * s00) * det4:
  have hterm1 : d3 s01 s02 s03 s12 s22 s23 s13 s23 s33 =
      s01 * (s22 * s33 - s23 * s23) - s12 * (s02 * s33 - s23 * s03) + s13 * (s02 * s23 - s22 * s03) := by
    dsimp only [d3]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
    have t1 : s02 * (s12 * s33) = s12 * (s02 * s33) := by ac_rfl
    have t2 : s02 * (s23 * s13) = s13 * (s02 * s23) := by ac_rfl
    have t3 : s03 * (s12 * s23) = s12 * (s23 * s03) := by ac_rfl
    have t4 : s03 * (s22 * s13) = s13 * (s22 * s03) := by ac_rfl
    rw [t1, t2, t3, t4]; ac_rfl
  have hterm2 : d3 s11 s12 s13 s01 s02 s03 s13 s23 s33 =
      -(s01 * (s12 * s33 - s23 * s13) - s11 * (s02 * s33 - s23 * s03) + s13 * (s02 * s13 - s12 * s03)) := by
    dsimp only [d3]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
    have t1 : s11 * (s02 * s33) = s11 * (s02 * s33) := rfl
    have t2 : s11 * (s03 * s23) = s11 * (s23 * s03) := by ac_rfl
    have t3 : s12 * (s01 * s33) = s01 * (s12 * s33) := by ac_rfl
    have t4 : s12 * (s03 * s13) = s13 * (s12 * s03) := by ac_rfl
    have t5 : s13 * (s01 * s23) = s01 * (s23 * s13) := by ac_rfl
    have t6 : s13 * (s02 * s13) = s13 * (s02 * s13) := rfl
    rw [t2, t3, t4, t5]; ac_rfl
  have hterm3 : d3 s11 s12 s13 s12 s22 s23 s01 s02 s03 =
      s01 * (s12 * s23 - s22 * s13) - s11 * (s02 * s23 - s22 * s03) + s12 * (s02 * s13 - s12 * s03) := by
    dsimp only [d3]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_add, neg_neg]
    have t1 : s11 * (s22 * s03) = s11 * (s22 * s03) := rfl
    have t2 : s11 * (s23 * s02) = s11 * (s02 * s23) := by ac_rfl
    have t3 : s12 * (s12 * s03) = s12 * (s12 * s03) := rfl
    have t4 : s12 * (s23 * s01) = s01 * (s12 * s23) := by ac_rfl
    have t5 : s13 * (s12 * s02) = s12 * (s02 * s13) := by ac_rfl
    have t6 : s13 * (s22 * s01) = s01 * (s22 * s13) := by ac_rfl
    rw [t2, t4, t5, t6]; ac_rfl
  have hterm0 : d3 s11 s12 s13 s12 s22 s23 s13 s23 s33 =
      s11 * (s22 * s33 - s23 * s23) - s12 * (s12 * s33 - s23 * s13) + s13 * (s12 * s23 - s22 * s13) := by
    dsimp only [d3]
  rw [hterm0, hterm1, hterm2, hterm3]
  unfold det4
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, neg_neg, neg_add]
  ac_rfl

/-- Direct `4 × 4` symmetric matrix Sylvester PSD theorem using standard leading minors `d1, d2, d3, d4`! -/
theorem sylvester4_nonneg
    {s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 : K}
    (hd1 : 0 < s00)
    (hd2 : 0 < s00 * s11 - s01 * s01)
    (hd3 : 0 < det3 s00 s01 s02 s11 s12 s22)
    (hd4 : 0 ≤ det4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33)
    (z0 z1 z2 z3 : E) :
    0 ≤ quad4 s00 s01 s02 s03 s11 s12 s13 s22 s23 s33 z0 z1 z2 z3 := by
  apply sylvester4_schur_nonneg hd1 hd2 hd3
  rw [det3_schur_eq_sq_mul_det4]
  exact OrderedField.mul_nonneg (sq_nonneg s00) hd4

/-! ### General Finite-Sum Quadratic Form & Exact Factored `Wᵀ D W` PSD Theorem -/

def vecSum (d : Nat) (f : Fin d → E) : E :=
  let rec go : (k : Nat) → k ≤ d → E
    | 0, _ => 0
    | k + 1, hk => go k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩
  go d (Nat.le_refl d)

def kSum (d : Nat) (f : Fin d → K) : K :=
  let rec go : (k : Nat) → k ≤ d → K
    | 0, _ => 0
    | k + 1, hk => go k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩
  go d (Nat.le_refl d)

theorem kSum_nonneg {d : Nat} {f : Fin d → K} (hf : ∀ i, 0 ≤ f i) : 0 ≤ kSum d f := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ d), 0 ≤ kSum.go d f k hk from this d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; exact OrderedField.le_refl 0
  | succ m ih => intro hk; exact add_nonneg (ih (Nat.le_of_succ_le hk)) (hf ⟨m, hk⟩)

theorem kSum_congr {d : Nat} {f g : Fin d → K} (h : ∀ i, f i = g i) : kSum d f = kSum d g := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ d), kSum.go d f k hk = kSum.go d g k hk from this d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih => intro hk; simp only [kSum.go, ih (Nat.le_of_succ_le hk), h ⟨m, hk⟩]

theorem kSum_add {d : Nat} (f g : Fin d → K) :
    kSum d (fun i => f i + g i) = kSum d f + kSum d g := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ d),
      kSum.go d (fun i => f i + g i) k hk = kSum.go d f k hk + kSum.go d g k hk from
    this d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; simp [kSum.go, add_zero]
  | succ m ih => intro hk; simp only [kSum.go, ih (Nat.le_of_succ_le hk)]; ac_rfl

theorem kSum_mul_left {d : Nat} (c : K) (f : Fin d → K) :
    c * kSum d f = kSum d (fun i => c * f i) := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ d),
      c * kSum.go d f k hk = kSum.go d (fun i => c * f i) k hk from this d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; exact mul_zero c
  | succ m ih => intro hk; simp only [kSum.go, OrderedField.left_distrib, ih (Nat.le_of_succ_le hk)]

theorem kSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    kSum m (fun i => kSum n (fun j => f i j)) = kSum n (fun j => kSum m (fun i => f i j)) := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ m),
      kSum.go m (fun i => kSum.go n (fun j => f i j) n (Nat.le_refl n)) k hk =
        kSum.go n (fun j => kSum.go m (fun i => f i j) k hk) n (Nat.le_refl n) from
    this m (Nat.le_refl m)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [kSum.go]
    suffices ∀ (r : Nat) (hr : r ≤ n), (0 : K) = kSum.go n (fun _ => 0) r hr from this n (Nat.le_refl n)
    intro r
    induction r with
    | zero => intro _; rfl
    | succ s ihs => intro hr; simp only [kSum.go, ← ihs (Nat.le_of_succ_le hr), add_zero]
  | succ p ih =>
    intro hk
    simp only [kSum.go, ih (Nat.le_of_succ_le hk)]
    exact (kSum_add (fun j => kSum.go m (fun i => f i j) p (Nat.le_of_succ_le hk))
                    (fun j => f ⟨p, hk⟩ j)).symm

theorem ip_vecSum_left {d : Nat} (f : Fin d → E) (y : E) :
    InnerSpace.ip (vecSum d f) y = kSum d (fun i => InnerSpace.ip (f i) y) := by
  unfold vecSum kSum
  suffices ∀ (k : Nat) (hk : k ≤ d),
      InnerSpace.ip (vecSum.go d f k hk) y = kSum.go d (fun i => InnerSpace.ip (f i) y) k hk from
    this d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; exact InnerSpace.ip_zero_left y
  | succ m ih => intro hk; simp only [vecSum.go, kSum.go, InnerSpace.ip_add_left, ih (Nat.le_of_succ_le hk)]

theorem ip_vecSum_right {d : Nat} (x : E) (f : Fin d → E) :
    InnerSpace.ip x (vecSum d f) = kSum d (fun j => InnerSpace.ip x (f j)) := by
  rw [InnerSpace.ip_comm, ip_vecSum_left]
  exact kSum_congr (fun j => InnerSpace.ip_comm (f j) x)

def quadMat (d : Nat) (M : Fin d → Fin d → K) (z : Fin d → E) : K :=
  kSum d (fun i => kSum d (fun j => M i j * InnerSpace.ip (z i) (z j)))

theorem factored_quadMat_nonneg {d r : Nat}
    {M : Fin d → Fin d → K} {D : Fin r → K} {W : Fin r → Fin d → K}
    (hD : ∀ k, 0 ≤ D k)
    (hfac : ∀ i j, M i j = kSum r (fun k => D k * (W k i * W k j)))
    (z : Fin d → E) :
    0 ≤ quadMat d M z := by
  have hid : quadMat d M z =
      kSum r (fun k => D k * nsq (vecSum d (fun i => InnerSpace.smul (W k i) (z i)))) := by
    unfold quadMat
    have h1 : kSum d (fun i => kSum d (fun j => M i j * InnerSpace.ip (z i) (z j))) =
        kSum d (fun i => kSum d (fun j => kSum r (fun k => D k * (W k i * W k j) * InnerSpace.ip (z i) (z j)))) := by
      apply kSum_congr; intro i
      apply kSum_congr; intro j
      rw [hfac i j, OrderedField.mul_comm, kSum_mul_left]
      apply kSum_congr; intro k
      rw [OrderedField.mul_comm]
    rw [h1]
    have h2 : kSum d (fun i => kSum d (fun j => kSum r (fun k => D k * (W k i * W k j) * InnerSpace.ip (z i) (z j)))) =
        kSum d (fun i => kSum r (fun k => kSum d (fun j => D k * (W k i * W k j) * InnerSpace.ip (z i) (z j)))) := by
      apply kSum_congr; intro i
      exact kSum_comm _
    rw [h2, kSum_comm]
    apply kSum_congr; intro k
    unfold nsq
    rw [ip_vecSum_left, kSum_mul_left]
    apply kSum_congr; intro i
    rw [InnerSpace.ip_smul_left, ip_vecSum_right, kSum_mul_left, kSum_mul_left]
    apply kSum_congr; intro j
    rw [ip_smul_right]; ac_rfl
  rw [hid]
  exact kSum_nonneg (fun k => OrderedField.mul_nonneg (hD k) (nsq_nonneg _))

theorem kSum_sub {d : Nat} (f g : Fin d → K) :
    kSum d (fun i => f i - g i) = kSum d f - kSum d g := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ d),
      kSum.go d (fun i => f i - g i) k hk = kSum.go d f k hk - kSum.go d g k hk from
    this d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; simp [kSum.go, sub_self]
  | succ m ih =>
    intro hk
    simp only [kSum.go]
    rw [ih (Nat.le_of_succ_le hk)]
    simp only [OrderedField.sub_eq_add_neg, neg_add]
    ac_rfl

theorem kSum_zero {d : Nat} : kSum d (fun _ : Fin d => (0 : K)) = 0 := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ d), kSum.go d (fun _ => (0 : K)) k hk = 0 from this d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih => intro hk; simp only [kSum.go, ih (Nat.le_of_succ_le hk), add_zero]

theorem kSum_single {d : Nat} (j : Fin d) (v : K) :
    kSum d (fun i => if i.val == j.val then v else (0 : K)) = v := by
  unfold kSum
  suffices ∀ (k : Nat) (hk : k ≤ d),
      kSum.go d (fun i => if i.val == j.val then v else (0 : K)) k hk =
        if j.val < k then v else 0 by
    have h := this d (Nat.le_refl d)
    simp only [j.isLt, ↓reduceIte] at h
    exact h
  intro k
  induction k with
  | zero => intro _; simp [kSum.go]
  | succ m ih =>
    intro hk
    simp only [kSum.go, ih (Nat.le_of_succ_le hk)]
    by_cases hlt : j.val < m
    · have hne : (m == j.val) = false := by
        cases h : (m == j.val) with
        | true => exfalso; have := beq_iff_eq.mp h; omega
        | false => rfl
      have hlt2 : j.val < m + 1 := by omega
      simp [hlt, hlt2, hne, add_zero]
    · by_cases heq : j.val = m
      · have hbe : (m == j.val) = true := beq_iff_eq.mpr heq.symm
        have hlt2 : j.val < m + 1 := by omega
        simp [hlt, hlt2, hbe, OrderedField.zero_add]
      · have hbe : (m == j.val) = false := by
          cases h : (m == j.val) with
          | true => exfalso; exact heq (beq_iff_eq.mp h).symm
          | false => rfl
        have hlt2 : ¬ j.val < m + 1 := by omega
        simp [hlt, hlt2, hbe, add_zero]

theorem quadMat_congr {d : Nat} {M1 M2 : Fin d → Fin d → K} (h : ∀ i j, M1 i j = M2 i j) (z : Fin d → E) :
    quadMat d M1 z = quadMat d M2 z := by
  unfold quadMat
  apply kSum_congr; intro i
  apply kSum_congr; intro j
  rw [h i j]

theorem quadMat_add {d : Nat} (M1 M2 : Fin d → Fin d → K) (z : Fin d → E) :
    quadMat d (fun i j => M1 i j + M2 i j) z = quadMat d M1 z + quadMat d M2 z := by
  unfold quadMat
  rw [← kSum_add]
  apply kSum_congr; intro i
  rw [← kSum_add]
  apply kSum_congr; intro j
  rw [right_distrib]

theorem quadMat_sub {d : Nat} (M1 M2 : Fin d → Fin d → K) (z : Fin d → E) :
    quadMat d (fun i j => M1 i j - M2 i j) z = quadMat d M1 z - quadMat d M2 z := by
  unfold quadMat
  rw [← kSum_sub]
  apply kSum_congr; intro i
  rw [← kSum_sub]
  apply kSum_congr; intro j
  rw [right_distrib_sub]

theorem quadMat_scale {d : Nat} (c : K) (M : Fin d → Fin d → K) (z : Fin d → E) :
    quadMat d (fun i j => c * M i j) z = c * quadMat d M z := by
  unfold quadMat
  rw [kSum_mul_left]
  apply kSum_congr; intro i
  rw [kSum_mul_left]
  apply kSum_congr; intro j
  rw [OrderedField.mul_assoc]

theorem quadMat_zero {d : Nat} (z : Fin d → E) :
    quadMat d (fun _ _ => (0 : K)) z = 0 := by
  unfold quadMat
  have h1 : ∀ i : Fin d, kSum d (fun j => (0 : K) * InnerSpace.ip (z i) (z j)) = 0 := by
    intro i
    rw [kSum_congr (fun j => zero_mul _)]
    exact kSum_zero
  rw [kSum_congr h1]
  exact kSum_zero

theorem quadMat_single {d : Nat} (r : Fin d) (c : K) (z : Fin d → E) :
    quadMat d (fun i j => if i.val == r.val && j.val == r.val then c else (0 : K)) z = c * nsq (z r) := by
  unfold quadMat nsq
  have h1 : ∀ i : Fin d,
      kSum d (fun j => (if i.val == r.val && j.val == r.val then c else (0 : K)) * InnerSpace.ip (z i) (z j)) =
      if i.val == r.val then c * InnerSpace.ip (z r) (z r) else 0 := by
    intro i
    by_cases hi : i.val == r.val
    · have hir : i = r := Fin.ext (beq_iff_eq.mp hi)
      subst hir
      simp only [hi, Bool.true_and, ↓reduceIte]
      have h2 : ∀ j : Fin d,
          (if j.val == i.val then c else (0 : K)) * InnerSpace.ip (z i) (z j) =
          if j.val == i.val then c * InnerSpace.ip (z i) (z i) else 0 := by
        intro j
        by_cases hj : j.val == i.val
        · have hji : j = i := Fin.ext (beq_iff_eq.mp hj)
          subst hji; simp
        · simp [hj, zero_mul]
      rw [kSum_congr h2]
      exact kSum_single i (c * InnerSpace.ip (z i) (z i))
    · simp only [hi, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [kSum_congr (fun j => zero_mul _)]
      exact kSum_zero
  rw [kSum_congr h1]
  exact kSum_single r (c * InnerSpace.ip (z r) (z r))

theorem ip_linComb_eq {d : Nat} (u v : Fin d → K) (z : Fin d → E) :
    InnerSpace.ip (vecSum d (fun i => InnerSpace.smul (u i) (z i)))
                  (vecSum d (fun j => InnerSpace.smul (v j) (z j))) =
      quadMat d (fun i j => u i * v j) z := by
  unfold quadMat
  rw [ip_vecSum_left]
  apply kSum_congr; intro i
  rw [InnerSpace.ip_smul_left, ip_vecSum_right, kSum_mul_left]
  apply kSum_congr; intro j
  rw [ip_smul_right, OrderedField.mul_assoc]

end InnerSpaceProps

end NonconvexCyclicPEP
