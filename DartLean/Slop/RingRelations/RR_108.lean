module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_148.Base

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000108`: `RING_000158` (the progression-free polynomial ring `T`) `IMAGE_OF`
`RING_000148` (Ram's Ore extension `T[x; σ]`). The constant-coefficient map `T[x; σ] → T`. -/
@[dart_ring_rel]
theorem RR_108 : ImageOf R_158 R_148 :=
  ⟨SkewPolynomial.constantCoeffHom, R_148.constantCoeffHom_surjective⟩

end DartLean
