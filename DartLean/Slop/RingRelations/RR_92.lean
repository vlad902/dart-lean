module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_66.Def
public import DartLean.Slop.Rings.R_165.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000092`: `RING_000066` (the first Weyl algebra) `IMAGE_OF` `RING_000165`
(`ℚ⟨x,y⟩`). The quotient map `R_66.mk : ℚ⟨x,y⟩ → ℚ⟨x,y⟩/(xy - yx - 1)`. -/
@[dart_ring_rel]
theorem RR_92 : ImageOf R_66 R_165 :=
  ⟨(R_66.mk : FreeAlgebra ℚ (Fin 2) →+* R_66), R_66.mk_surjective⟩

end DartLean
