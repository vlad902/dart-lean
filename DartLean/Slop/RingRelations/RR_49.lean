module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_160.Def
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000049`: `RING_000160` (Henselization of ℤ_(2)) `SUBRING_OF` `RING_000084`
(ℤ_2). `R_160` is by construction a `Subring (PadicInt 2)`. -/
@[dart_ring_rel]
theorem RR_49 : SubringOf R_160 R_84 :=
  ⟨R_160_subring.subtype, Subtype.val_injective⟩

end DartLean
