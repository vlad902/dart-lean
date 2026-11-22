module

public import DartLean.RingProperties.P_57.Def
public import DartLean.RingProperties.P_59.Def
public import DartLean.Slop.RingProperties.P_56.Def
public import DartLean.Slop.RingProperties.P_58.Def
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor

@[expose] public section

universe u

namespace DartLean

/-! # Generic tools for the ordered-field properties `P_57`/`P_58`

`P_57` (quadratically closed) and `P_58` (ordered) are both built with
`SymmetricRingProperty.ofFieldProperty`, so their `toPred R` is `∃ h : IsField R, letI := h.toField;
…`.  The lemmas here package the two routine halves of every ring-level proof: producing the
`IsField` witness from an ambient `Field` instance, and — on the refuting side — discharging the
`letI`-introduced `Field` structure against the ambient ring operations (they agree definitionally,
since `IsField.toField` reuses the ambient `Ring` data).
-/

/-- Squares are nonnegative in any ordered ring, so `x * x` can never be a negative integer.  This
is the standard obstruction to orderability: a field in which some `-n` (`n ≠ 0`) is a square
carries no compatible linear order. -/
theorem false_of_mul_self_eq_neg_natCast {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {i : R} {n : ℕ} (hn : n ≠ 0) (h : i * i = -(n : R)) : False := by
  have h0 : (0 : R) ≤ i * i := mul_self_nonneg i
  have hpos : (0 : R) < (n : R) := by
    have : 0 < n := Nat.pos_of_ne_zero hn
    exact_mod_cast this
  rw [h] at h0
  exact absurd hpos (not_lt.mpr (neg_nonneg.mp h0))

/-- Being Archimedean pulls back along an order-reflecting ring hom: if `f : R →+* S` reflects `≤`
and `S` is Archimedean, so is `R`.  Used to transport `Archimedean ℝ` to subfields of `ℝ` (and to
any field embedded in `ℝ` with the pulled-back order). -/
theorem archimedean_of_ringHom {R S : Type*} [Ring R] [PartialOrder R] [Ring S] [PartialOrder S]
    [Archimedean S] (f : R →+* S) (hf : ∀ a b : R, f a ≤ f b ↔ a ≤ b) : Archimedean R where
  arch x {y} hy := by
    have hinj : Function.Injective f := fun a b hab =>
      le_antisymm ((hf a b).mp hab.le) ((hf b a).mp hab.ge)
    have hy' : (0 : S) < f y := by
      rw [← map_zero f]
      exact lt_of_le_of_ne ((hf 0 y).mpr hy.le) (fun he => hy.ne (hinj he))
    obtain ⟨n, hn⟩ := Archimedean.arch (f x) hy'
    refine ⟨n, (hf x (n • y)).mp ?_⟩
    rwa [map_nsmul]

/-- A field that carries no compatible linear order is not an ordered field (`P_58`), witnessed by
a square root of `-n`. -/
theorem not_P_58_of_mul_self_eq_neg_natCast {R : Type u} [Ring R] {i : R} {n : ℕ} (hn : n ≠ 0)
    (h : i * i = -(n : R)) : ¬ P_58 R := by
  rintro ⟨hF, ord, hstrict⟩
  exact false_of_mul_self_eq_neg_natCast hn h

/-- To refute `P_57` it suffices to exhibit one element that is not a square, stated with the
ambient multiplication. -/
theorem not_P_57_of_ne_mul_self {R : Type u} [Ring R] (x : R) (hx : ∀ y : R, x ≠ y * y) :
    ¬ P_57 R := by
  rintro ⟨hF, hsq⟩
  obtain ⟨y, hy⟩ := hsq x
  exact hx y hy

/-- To prove `P_57` it suffices to check that every element is a square, with the ambient
multiplication, for a ring that is already a `Field`. -/
theorem P_57_of_forall_eq_mul_self {R : Type u} [Field R] (h : ∀ x : R, ∃ y : R, x = y * y) :
    P_57 R :=
  ⟨Field.toIsField R, h⟩

/-- A field with a compatible linear order is an ordered field (`P_58`). -/
theorem P_58_of_isStrictOrderedRing (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] : P_58 R :=
  ⟨Field.toIsField R, inferInstance, inferInstance⟩

/-- A field carrying a compatible linear order is never quadratically closed: `-1` would have to
be a square, but squares are nonnegative. -/
theorem not_P_57_of_isStrictOrderedRing (R : Type u) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : ¬ P_57 R :=
  not_P_57_of_ne_mul_self (-1) fun _ h =>
    false_of_mul_self_eq_neg_natCast (n := 1) one_ne_zero (by rw [← h]; norm_num)

/-- A field with a compatible linear order in which every nonnegative element is a square is a
**Euclidean field** (`P_56`). -/
theorem P_56_of_isStrictOrderedRing (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (h : ∀ x : R, 0 ≤ x → ∃ y : R, x = y * y) : P_56 R :=
  ⟨Field.toIsField R, inferInstance, inferInstance, h⟩

/-- To refute `P_59` (**Pythagorean field**: every sum of two squares is a square) it suffices to
exhibit one pair `a, b` with `a * a + b * b` not a square, stated with the ambient
multiplication. -/
theorem not_P_59_of_ne_mul_self {R : Type u} [Ring R] (a b : R)
    (h : ∀ z : R, a * a + b * b ≠ z * z) : ¬ P_59 R := by
  rintro ⟨hF, hsq⟩
  obtain ⟨z, hz⟩ := hsq a b
  exact h z hz

end DartLean
