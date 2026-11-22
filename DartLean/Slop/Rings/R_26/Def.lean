module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Ring
public import DartLean.Attributes

@[expose] public section

open Cardinal

namespace DartLean

/-! # `RING_000026` — a non-symmetric `2`-primal ring

DART (`CITE_000083` = G. Marks, *Reversible and symmetric rings*, J. Pure Appl. Algebra **174**
(2002), no. 3, Example 2, p. 313): *consider the semigroup `S = {a, b}` with `a² = ab = a`,
`b² = ba = b`.  Make the semigroup ring `T = F₂[S]`.  Make the Dorroh extension `T' = D(ℤ, T)`.
`T'` is the ring.*

So `S` is the two-element **left-zero semigroup**: `x * y = x` for all `x, y ∈ S`.  It has no
identity element (`a * b = a ≠ b` and `b * a = b ≠ a`), so it is a genuine `Semigroup`, not a
`Monoid`, and Mathlib's `MonoidAlgebra` is used through its `MonoidAlgebra.nonUnitalRing`
instance, which asks only for `Semigroup M`.  Thus `R_26T := F₂[S]` is the non-unital ring which
is the `F₂`-span of `{a, b}` — four elements `0, a, b, a + b` (`R_26T_card_eq`).

The **Dorroh extension** `D(R, S)` is DART's own `KWD_000020`: `R × S` with
`(r, s) * (r', s') = (r r', r s' + s r' + s s')`; this is exactly Mathlib's
`Unitization R S` (`Mathlib/Algebra/Algebra/Unitization.lean`, whose `Unitization.instRing`
is stated for `[CommRing R] [NonUnitalRing A] [Module R A] [IsScalarTower R A A]
[SMulCommClass R A A]`).  So `R_26 := Unitization ℤ R_26T`.

Useful bookkeeping for `R_26T`: writing `ε : R_26T → F₂` for the augmentation (sum of
coefficients), the left-zero law gives `u * v = ε v • u` for all `u v : R_26T`.  In particular
`R_26T` is *not* nilpotent (`a * a = a`), `(a + b) * (a + b) = 0`, and `u * (a + b) = 0` for
every `u`.

DART records no subsets for this ring, and `krull_dim = null` (it is noncommutative, so
`ringKrullDim` is not even statable).  Its recorded dimensions are cardinality `ℵ₀`
(`R_26_card_eq`) and composition length `∞`.  `is_commutative = false` is
`R_26_not_forall_mul_comm`.

All nine of DART's *directly input* properties for this ring are proved in the sibling files:
`P_21` (nilpotent radical, true), `P_24` (semilocal, false), `P_34` (`2`-primal, true),
`P_36` (symmetric, false), `P_40` (Abelian, false), `P_64` (Noetherian, true), `P_81` (Kasch,
false), `P_84` (duo, false) and `P_149` (countable, true).
-/

/-- The two-element **left-zero semigroup** `S = {a, b}`: `a² = ab = a` and `b² = ba = b`, i.e.
`x * y = x`.  Note `S` has no identity, so this is a `Semigroup` and not a `Monoid`. -/
inductive R_26S
  | a : R_26S
  | b : R_26S
deriving DecidableEq

namespace R_26S

instance : Fintype R_26S := ⟨{R_26S.a, R_26S.b}, by rintro ⟨⟩ <;> decide⟩

instance : Semigroup R_26S where
  mul x _ := x
  mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl

/-- The left-zero law: `x * y = x`. -/
@[simp] theorem mul_eq (x y : R_26S) : x * y = x := rfl

theorem a_ne_b : R_26S.a ≠ R_26S.b := by decide

@[simp] theorem card_eq : Fintype.card R_26S = 2 := rfl

end R_26S

/-- `T = F₂[S]`, the semigroup ring of the two-element left-zero semigroup over `F₂`.  It is a
`NonUnitalRing` (there is no identity: `S` has none, and no `F₂`-combination of `a, b` is one). -/
abbrev R_26T := MonoidAlgebra (ZMod 2) R_26S

instance : Finite R_26T :=
  Finite.of_equiv _ (MonoidAlgebra.coeffEquiv (R := ZMod 2) (M := R_26S)).symm

/-- `T = F₂[S]` has four elements: `0, a, b, a + b`. -/
theorem R_26T_card_eq : Nat.card R_26T = 4 := by
  rw [Nat.card_congr (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite)]
  simp [Nat.card_eq_fintype_card]

namespace R_26T

/-- The basis element `a ∈ T = F₂[S]`. -/
noncomputable def a : R_26T := MonoidAlgebra.single R_26S.a 1

/-- The basis element `b ∈ T = F₂[S]`. -/
noncomputable def b : R_26T := MonoidAlgebra.single R_26S.b 1

theorem a_ne_b : (a : R_26T) ≠ b := fun h =>
  R_26S.a_ne_b (MonoidAlgebra.single_left_injective (r := (1 : ZMod 2)) (by decide) h)

@[simp] theorem a_mul_a : (a : R_26T) * a = a := by
  simp [a, MonoidAlgebra.single_mul_single]

@[simp] theorem a_mul_b : (a : R_26T) * b = a := by
  simp [a, b, MonoidAlgebra.single_mul_single]

@[simp] theorem b_mul_a : (b : R_26T) * a = b := by
  simp [a, b, MonoidAlgebra.single_mul_single]

@[simp] theorem b_mul_b : (b : R_26T) * b = b := by
  simp [b, MonoidAlgebra.single_mul_single]

/-- `T = F₂[S]` has characteristic `2`. -/
@[simp] theorem a_add_a : (a : R_26T) + a = 0 := by
  rw [a, ← MonoidAlgebra.single_add, show (1 : ZMod 2) + 1 = 0 from by decide,
    MonoidAlgebra.single_zero]

theorem a_add_b_ne_zero : (a : R_26T) + b ≠ 0 := by
  rw [Ne, ← MonoidAlgebra.coeff_inj]
  intro h
  have h' := congrArg (fun f => f R_26S.a) h
  simp [a, b, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single] at h'

/-- Reading off the coefficient at `s`, as an additive hom (so it commutes with `ℤ`-scaling). -/
def coeffHom (s : R_26S) : R_26T →+ ZMod 2 where
  toFun u := u.coeff s
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coeffHom_apply (s : R_26S) (u : R_26T) : coeffHom s u = u.coeff s := rfl

@[simp] theorem coeffHom_single (s t : R_26S) (r : ZMod 2) :
    coeffHom t (MonoidAlgebra.single s r) = if s = t then r else 0 := by
  rw [coeffHom_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp] theorem coeffHom_a_a : coeffHom R_26S.a a = 1 := by simp [a]

@[simp] theorem coeffHom_b_a : coeffHom R_26S.b a = 0 := by simp [a]

@[simp] theorem coeffHom_b_b : coeffHom R_26S.b b = 1 := by simp [b]

/-- Every element of `T = F₂[S]` is `α·a + β·b`. -/
theorem eq_single_add_single (u : R_26T) :
    u = MonoidAlgebra.single R_26S.a (u.coeff R_26S.a)
      + MonoidAlgebra.single R_26S.b (u.coeff R_26S.b) := by
  rw [← MonoidAlgebra.coeff_inj]
  ext s
  cases s <;> simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]

/-- `T = F₂[S]` has characteristic `2`. -/
@[simp] theorem add_self (u : R_26T) : u + u = 0 := by
  rw [← MonoidAlgebra.coeff_inj]
  ext s
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [MonoidAlgebra.coeff_add, this]

/-- Right multiplication by a basis element is the identity: `u * s = ε s • u = u`. -/
theorem mul_single_one (u : R_26T) (s : R_26S) :
    u * MonoidAlgebra.single s (1 : ZMod 2) = u := by
  conv_lhs => rw [eq_single_add_single u]
  rw [add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp only [R_26S.mul_eq, mul_one]
  exact (eq_single_add_single u).symm

@[simp] theorem mul_a (u : R_26T) : u * a = u := mul_single_one u R_26S.a
@[simp] theorem mul_b (u : R_26T) : u * b = u := mul_single_one u R_26S.b

/-- Left multiplication by a basis element: `s * u = ε u • s`. -/
theorem single_one_mul (s : R_26S) (u : R_26T) :
    MonoidAlgebra.single s (1 : ZMod 2) * u =
      MonoidAlgebra.single s (u.coeff R_26S.a + u.coeff R_26S.b) := by
  conv_lhs => rw [eq_single_add_single u]
  rw [mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp only [R_26S.mul_eq, one_mul]
  rw [MonoidAlgebra.single_add]

@[simp] theorem coeffHom_b_a_mul (u : R_26T) : coeffHom R_26S.b (a * u) = 0 := by
  rw [a, single_one_mul]
  simp

/-- The **augmentation** `ε : T → F₂`, the sum of the coefficients.  It is a (non-unital) ring
hom, and the whole multiplication of `T` is `u * v = ε v • u` (`mul_eq` below). -/
noncomputable def eps : R_26T →+ ZMod 2 := coeffHom R_26S.a + coeffHom R_26S.b

theorem eps_apply (u : R_26T) : eps u = coeffHom R_26S.a u + coeffHom R_26S.b u := rfl

@[simp] theorem eps_single (s : R_26S) (r : ZMod 2) :
    eps (MonoidAlgebra.single s r) = r := by
  rw [eps_apply, coeffHom_single, coeffHom_single]
  cases s <;> simp

@[simp] theorem eps_a : eps a = 1 := by rw [a, eps_single]
@[simp] theorem eps_b : eps b = 1 := by rw [b, eps_single]

/-- Left multiplication by a `single`: `single s r * v = ε v • single s r`. -/
theorem single_mul (s : R_26S) (r : ZMod 2) (v : R_26T) :
    MonoidAlgebra.single s r * v = MonoidAlgebra.single s (r * eps v) := by
  conv_lhs => rw [eq_single_add_single v]
  rw [mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp only [R_26S.mul_eq]
  rw [← MonoidAlgebra.single_add, ← mul_add, ← coeffHom_apply, ← coeffHom_apply, ← eps_apply]

/-- **The multiplication of `T = F₂[S]`**: `u * v = ε v • u`, written out in coordinates. -/
theorem mul_eq (u v : R_26T) :
    u * v = MonoidAlgebra.single R_26S.a (u.coeff R_26S.a * eps v)
      + MonoidAlgebra.single R_26S.b (u.coeff R_26S.b * eps v) := by
  conv_lhs => rw [eq_single_add_single u]
  rw [add_mul, single_mul, single_mul]

/-- `ε` is multiplicative. -/
@[simp] theorem eps_mul (u v : R_26T) : eps (u * v) = eps u * eps v := by
  rw [mul_eq, map_add, eps_single, eps_single, eps_apply u, add_mul, coeffHom_apply,
    coeffHom_apply]

/-- `T · ker ε = 0`; in particular `(a + b)` annihilates `T` on the right and `T` is not a
nilpotent ring even though `ker ε` squares to zero. -/
theorem mul_eq_zero_of_eps_eq_zero {v : R_26T} (hv : eps v = 0) (u : R_26T) : u * v = 0 := by
  rw [mul_eq, hv, mul_zero, mul_zero, MonoidAlgebra.single_zero, MonoidAlgebra.single_zero,
    add_zero]

end R_26T

/-- **`RING_000026`** — the Dorroh extension `T' = D(ℤ, F₂[S])` of the semigroup ring of the
two-element left-zero semigroup. -/
@[implicit_reducible]
def R_26 := Unitization ℤ R_26T

noncomputable instance : Ring R_26 := inferInstanceAs (Ring (Unitization ℤ R_26T))

instance : Nontrivial R_26 := inferInstanceAs (Nontrivial (Unitization ℤ R_26T))

instance : Countable R_26 := Unitization.toProd_injective.countable (α := Unitization ℤ R_26T)

instance : Infinite R_26 :=
  Infinite.of_injective (Unitization.inl (A := R_26T)) Unitization.inl_injective

namespace R_26

/-- The image of `a ∈ T` in `T' = D(ℤ, T)`. -/
noncomputable def a : R_26 := Unitization.inr R_26T.a

/-- The image of `b ∈ T` in `T' = D(ℤ, T)`. -/
noncomputable def b : R_26 := Unitization.inr R_26T.b

@[simp] theorem fst_a : (a : Unitization ℤ R_26T).fst = 0 := rfl
@[simp] theorem snd_a : (a : Unitization ℤ R_26T).snd = R_26T.a := rfl
@[simp] theorem fst_b : (b : Unitization ℤ R_26T).fst = 0 := rfl
@[simp] theorem snd_b : (b : Unitization ℤ R_26T).snd = R_26T.b := rfl

theorem inr_mul_inr (u v : R_26T) :
    (Unitization.inr u * Unitization.inr v : R_26) = Unitization.inr (u * v) :=
  (Unitization.inr_mul ℤ u v).symm

@[simp] theorem a_mul_a : (a : R_26) * a = a := by rw [a, inr_mul_inr, R_26T.a_mul_a]
@[simp] theorem a_mul_b : (a : R_26) * b = a := by rw [a, b, inr_mul_inr, R_26T.a_mul_b]
@[simp] theorem b_mul_a : (b : R_26) * a = b := by rw [a, b, inr_mul_inr, R_26T.b_mul_a]
@[simp] theorem b_mul_b : (b : R_26) * b = b := by rw [b, inr_mul_inr, R_26T.b_mul_b]

theorem a_ne_b : (a : R_26) ≠ b := fun h => R_26T.a_ne_b (Unitization.inr_injective h)

theorem a_add_b_ne_zero : (a : R_26) + b ≠ 0 := by
  rw [a, b, ← Unitization.inr_add]
  intro h
  exact R_26T.a_add_b_ne_zero (Unitization.inr_injective (h.trans (Unitization.inr_zero ℤ).symm))

@[simp] theorem a_add_a : (a : R_26) + a = 0 := by
  rw [a, ← Unitization.inr_add, R_26T.a_add_a, Unitization.inr_zero]

end R_26

/-- **DART's `is_commutative = false` for `RING_000026`** — `a * b = a` but `b * a = b`. -/
theorem R_26_not_forall_mul_comm : ¬ ∀ x y : R_26, x * y = y * x := fun h => by
  have := h R_26.a R_26.b
  rw [R_26.a_mul_b, R_26.b_mul_a] at this
  exact R_26.a_ne_b this

attribute [dart_ring] R_26

end DartLean
