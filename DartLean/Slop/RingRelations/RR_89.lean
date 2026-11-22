module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_112.Def
public import DartLean.Slop.Rings.R_165.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000089`: `RING_000112` (`ℚ⟨a,b⟩/(a²)`) `IMAGE_OF` `RING_000165` (`ℚ⟨x,y⟩`).
The quotient map `R_112.mk : ℚ⟨a,b⟩ → R_112`. -/
@[dart_ring_rel]
theorem RR_89 : ImageOf R_112 R_165 :=
  ⟨(R_112.mk : FreeAlgebra ℚ (Fin 2) →+* R_112), R_112.mk_surjective⟩

end DartLean
