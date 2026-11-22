module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_55.Def

@[expose] public section

namespace DartLean

/-- `RING_000055` (`ℤ_S`, `S = ((2) ∪ (3))ᶜ`) `LOCALIZATION_OF` `RING_000001` (`ℤ`). `R_55` is
*defined* as `Localization S_55`, so this is definitional. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100015 : LocalizationOf R_55 R_1 :=
  ⟨S_55, ⟨(RingEquiv.refl R_55 : R_55 ≃+* Localization S_55)⟩⟩

end DartLean
