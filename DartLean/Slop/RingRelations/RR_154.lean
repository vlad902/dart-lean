module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_74.Def
public import DartLean.Slop.Rings.R_180.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000154`: `RING_000074` (Hurwitz quaternions) `SUBRING_OF` `RING_000180`
(rational quaternions). `R_74` is by construction a `Subring (Quaternion ℚ)`, and `R_180 = Quaternion ℚ`. -/
@[dart_ring_rel]
theorem RR_154 : SubringOf R_74 R_180 :=
  ⟨R_74Subring.subtype, Subtype.val_injective⟩

end DartLean
