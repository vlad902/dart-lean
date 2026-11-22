module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_148.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000042`: `RING_000158` (the progression-free polynomial ring `T`) `SUBRING_OF`
`RING_000148` (Ram's Ore extension `T[x; σ]`). The constants `SkewPolynomial.CRingHom`,
injective since the constant coefficient recovers `t`. -/
@[dart_ring_rel]
theorem RR_42 : SubringOf R_158 R_148 :=
  ⟨SkewPolynomial.CRingHom, fun a b h => by
    have := congrArg (fun p : SkewPolynomial R_158 => p.coeff 0) h
    change (SkewPolynomial.C a).coeff 0 = (SkewPolynomial.C b).coeff 0 at this
    simpa using this⟩

end DartLean
