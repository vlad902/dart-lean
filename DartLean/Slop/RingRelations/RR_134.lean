module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_60.Countable

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000134`: `RING_000060` (Grams' atomic domain which doesn't satisfy ACCP)
`SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).  `R_60` is a countable `ℚ`-algebra, so it embeds via
`subringOf_R_174_of_ratHom`. -/
@[dart_ring_rel]
theorem RR_134 : ∀ prm : R_60.Param, SubringOf (R_60 prm) R_174 := fun prm =>
  subringOf_R_174_of_ratHom
    ((algebraMap (R_60.S prm) (R_60 prm)).comp (algebraMap ℚ (R_60.S prm)))

end DartLean
