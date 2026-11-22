module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

namespace DartLean

universe u

/-! # A one-dimensional semiprimitive domain is a Jacobson ring

In a domain of Krull dimension `≤ 1` the only prime that is not maximal is `⊥`, and
`Ideal.jacobson` is the identity on maximal ideals.  So the whole Jacobson-ring condition
collapses to the single statement `J(R) = ⊥` — which is DART's `PROP_000006` (semiprimitive).

This is exactly DART's stated reason for `RING_000033` (the algebraic integers) having
`PROP_000125`: *"krull dimension 1 + semiprimitive + domain implies Jacobson (Hilbert)"*.  Mathlib's
`IsJacobsonRing` API supplies the finite-type ascent (`isJacobsonRing_of_finiteType`); the
dimension-based criterion is proved here.
-/

/-- **A semiprimitive domain of Krull dimension `≤ 1` is a Jacobson ring.**

`IsJacobsonRing` reduces to "`P.jacobson = P` for every prime `P`"
(`isJacobsonRing_iff_prime_eq`).  If `P = ⊥` this is the hypothesis `Ring.jacobson R = ⊥`; if
`P ≠ ⊥` then `P` is maximal by `Ring.DimensionLEOne`, and a maximal ideal is its own Jacobson
radical. -/
theorem isJacobsonRing_of_dimensionLEOne_of_jacobson_eq_bot {R : Type u} [CommRing R]
    [IsDomain R] [Ring.DimensionLEOne R] (h : Ring.jacobson R = ⊥) : IsJacobsonRing R := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  rcases eq_or_ne P ⊥ with rfl | hP0
  · rw [Ideal.jacobson_bot, h]
  · have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
    exact Ideal.jacobson_eq_self_of_isMaximal

end DartLean
