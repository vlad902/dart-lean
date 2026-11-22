module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_165.Def
public import DartLean.Slop.Rings.R_192.OfFreeInjective

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000172`: `RING_000165` (`ℚ⟨x,y⟩`) `SUBRING_OF` `RING_000192` (the Magnus
algebra `ℚ⟪x,y⟫`). The word presentation `FreeAlgebra ℚ (Fin 2) ≃ ℚ[FreeMonoid (Fin 2)]`
followed by the (injective, `R_192.ofFree_injective`) completion map. -/
@[dart_ring_rel]
theorem RR_172 : SubringOf R_165 R_192 :=
  ⟨(R_192.ofFree.comp (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)).toAlgHom :
      FreeAlgebra ℚ (Fin 2) →+* R_192),
    R_192.ofFree_injective.comp (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)).injective⟩

end DartLean
