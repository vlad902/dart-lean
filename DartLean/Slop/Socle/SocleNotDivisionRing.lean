module

public import DartLean.Slop.Socle.SocleDomain
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

namespace DartLean

/-!
# A domain that is not a division ring has zero socle, on both sides

`DartLean/Slop/Socle/SocleDomain.lean` proves that a domain containing an element `x ≠ 0` with **no left
inverse** has `socle R = ⊥`.  In a domain a one-sided inverse is automatically two-sided
(`isUnit_of_mul_eq_one_of_isDomain`), so the hypothesis is just "`x` is a nonzero non-unit", and it
is left/right symmetric: the same `x` witnesses `socle Rᵐᵒᵖ = ⊥`.

Consequently a domain that is not a division ring is simple-injective on **both** sides
(`P_107_of_not_isUnit`), vacuously — DART's ubiquitous "Trivial socle" reason for `PROP_000107`.
For commutative rings `P_107_of_not_isField` packages this with `¬ IsField R`, and
`not_isField_of_ringKrullDim_ne_zero` supplies that from a recorded Krull dimension.
-/

section

variable {R : Type*} [Ring R]

/-- **In a domain a left inverse is a two-sided inverse.** If `r * x = 1` then `(x * r - 1) * x = 0`
and `x ≠ 0`, so `x * r = 1` as well. -/
theorem isUnit_of_mul_eq_one_of_isDomain [IsDomain R] {x r : R} (h : r * x = 1) : IsUnit x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at h
    exact zero_ne_one h
  have hz : (x * r - 1) * x = 0 := by
    rw [sub_mul, one_mul, mul_assoc, h, mul_one, sub_self]
  have hxr : x * r = 1 := sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right hx0)
  exact ⟨⟨x, r, hxr, h⟩, rfl⟩

/-- A ring element killed by a ring hom into a nontrivial ring is not a unit. -/
theorem not_isUnit_of_map_eq_zero {S : Type*} [Ring S] [Nontrivial S] (φ : R →+* S) {x : R}
    (h : φ x = 0) : ¬ IsUnit x := by
  intro hu
  have : IsUnit (φ x) := hu.map φ
  rw [h] at this
  exact not_isUnit_zero this

/-- **A domain with a nonzero non-unit has zero socle.** -/
theorem socle_eq_bot_of_not_isUnit [IsDomain R] {x : R} (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    Ring.socle R = ⊥ :=
  socle_eq_bot_of_not_mul_eq_one hx0 fun _ hr => hx (isUnit_of_mul_eq_one_of_isDomain hr)

/-- The opposite-side form of `socle_eq_bot_of_not_isUnit`: the *same* witness works, because a
one-sided inverse in a domain is two-sided. -/
theorem socle_op_eq_bot_of_not_isUnit [IsDomain R] {x : R} (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    Ring.socle Rᵐᵒᵖ = ⊥ := by
  refine socle_eq_bot_of_not_isUnit (R := Rᵐᵒᵖ) (x := MulOpposite.op x) (by simpa using hx0) ?_
  simpa using hx

/-- **`PROP_000107` ("simple-injective") holds on both sides for any domain that is not a division
ring** — DART's "Trivial socle": there is no simple left (or right) ideal at all, so the hypothesis
of simple-injectivity is never met. -/
theorem P_107_of_not_isUnit [IsDomain R] {x : R} (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    P_107.left R ∧ P_107.right R :=
  ⟨P_107_of_socle_eq_bot (socle_eq_bot_of_not_isUnit hx0 hx),
    P_107_of_socle_eq_bot (socle_op_eq_bot_of_not_isUnit hx0 hx)⟩

/-- The convenient packaging of `P_107_of_not_isUnit`: a ring homomorphism out of the domain `R`
that sends `x` to a nonzero non-unit witnesses that `R` is not a division ring. -/
theorem P_107_of_map_not_isUnit [IsDomain R] {S : Type*} [Ring S] (φ : R →+* S) {x : R}
    (h0 : φ x ≠ 0) (hu : ¬ IsUnit (φ x)) : P_107.left R ∧ P_107.right R :=
  P_107_of_not_isUnit (fun h => h0 (by rw [h, map_zero])) fun h => hu (h.map φ)

end

section Comm

variable {R : Type*} [CommRing R]

/-- A commutative ring that is not a field contains a nonzero non-unit. -/
theorem exists_ne_zero_not_isUnit_of_not_isField [Nontrivial R] (h : ¬ IsField R) :
    ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x := by
  by_contra hcon
  refine h ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  have hu : IsUnit a := by
    by_contra hu
    exact hcon ⟨a, ha, hu⟩
  exact hu.exists_right_inv

/-- **`PROP_000107` on both sides for a commutative domain that is not a field.** -/
theorem P_107_of_not_isField [IsDomain R] (h : ¬ IsField R) : P_107.left R ∧ P_107.right R := by
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_not_isUnit_of_not_isField h
  exact P_107_of_not_isUnit hx0 hx

/-- A commutative ring with nonzero Krull dimension is not a field. -/
theorem not_isField_of_ringKrullDim_ne_zero (h : ringKrullDim R ≠ 0) : ¬ IsField R :=
  fun hf => h (ringKrullDim_eq_zero_of_isField hf)

end Comm

end DartLean
