module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_119.Def
public import DartLean.Slop.Rings.R_165.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000016`: `RING_000119` (the Toeplitz–Jacobson algebra `ℚ⟨x,y⟩/(xy-1)`)
`IMAGE_OF` `RING_000165` (`ℚ⟨x,y⟩`). The quotient map `R_119.mk : ℚ⟨x,y⟩ → R_119`. -/
@[dart_ring_rel]
theorem RR_16 : ImageOf R_119 R_165 :=
  ⟨(R_119.mk : FreeAlgebra ℚ (Fin 2) →+* R_119), R_119.mk_surjective⟩

end DartLean
