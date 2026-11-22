module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.AlgebraicNumbers

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000140`: `RING_000033` (algebraic integers) `SUBRING_OF` `RING_000018`
(algebraic numbers). `R_33_toA33 : R_33 →+* A33` (`DartLean/Slop/Rings/R_33/FractionField.lean`)
composed with the abstract isomorphism `A33 ≃ₐ[ℚ] R_18`. -/
@[dart_ring_rel]
theorem RR_140 : SubringOf R_33 R_18 :=
  ⟨A33EquivR18.toRingHom.comp R_33_toA33, A33EquivR18.injective.comp R_33_toA33_injective⟩

end DartLean
