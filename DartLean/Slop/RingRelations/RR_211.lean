module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.FreeAlgebraSurjective
public import DartLean.Slop.Rings.R_165.Def
public import DartLean.Slop.Rings.R_207.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000211`: `RING_000207` (`ℚ[x,y]`) `IMAGE_OF` `RING_000165` (`ℚ⟨x,y⟩`).
Abelianization `ι i ↦ X i`. -/
@[dart_ring_rel]
theorem RR_211 : ImageOf R_207 R_165 :=
  ⟨(FreeAlgebra.lift ℚ (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ) :
      FreeAlgebra ℚ (Fin 2) →+* MvPolynomial (Fin 2) ℚ),
    RingRelations.freeAlgebra_lift_X_surjective ℚ (Fin 2)⟩

end DartLean
