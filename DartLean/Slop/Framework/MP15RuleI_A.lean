module

public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # `MP_15` Rule-I helpers (tag A)

Shared infrastructure for `not_MP_15_P_<n>` cells whose only recorded `¬MP_4`/`¬MP_12` witness is
noncommutative, so `FiniteTypeRefutation.lean`'s relation-level `PolynomialRingOf.not_MP_15` /
`ImageOf.not_MP_15` don't apply and a direct commutative witness is built instead. -/

/-- **`MP_15` from a field base forcing `IsField`.**  Mirrors
`FieldPolynomialPowerSeries.lean`'s `not_MP_12_of_isField`: any witness field `W` with `P.left W`
refutes `MP_15 P`, since `W[X]` is a finite-type `W`-algebra that is never a field
(`Polynomial.not_isField`). -/
theorem not_MP_15_of_isField {P : RingProperty}
    (hfield : ∀ {R : Type u} [Ring R], P.left R → IsField R)
    {W : Type u} [Ring W] (hW : P.left W) : ¬ MP_15 P := by
  have hF := hfield hW
  exact @not_MP_15_of_polynomial P W hF.toField.toCommRing hF.toField.toNontrivial hW
    (fun h => Polynomial.not_isField W (hfield h))

/-- **`MP_15` from a nontrivial commutative ring vs. its self-product.**  `R × R` is a finite
(rank-`2`) `R`-algebra via the diagonal `Prod.algebra`, hence finite-type
(`Module.Finite.prod` on the free rank-`1` module `R` gives `Module.Finite R (R × R)`, which
upgrades to `Algebra.FiniteType`). -/
theorem not_MP_15_of_prod_self {P : RingProperty} {R : Type u} [CommRing R] [Nontrivial R]
    (hR : P.toPred R) (hno : ¬ P.toPred (R × R)) : ¬ MP_15 P := fun hmp =>
  hno (hmp (R × R) hR)

end DartLean
