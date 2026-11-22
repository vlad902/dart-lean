module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_125.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000095`: `RING_000125` (right-not-left simple-injective ring) `IMAGE_OF`
`RING_000044` (Bass's right-not-left perfect ring). `R_125` is *defined* as the quotient
`R_44 ⧸ Ideal.span R_44.rightSocleSet`, so the quotient map is the witness. -/
@[dart_ring_rel]
theorem RR_95 : ImageOf R_125 R_44 :=
  ⟨Ideal.Quotient.mk (Ideal.span R_44.rightSocleSet), Ideal.Quotient.mk_surjective⟩

end DartLean
