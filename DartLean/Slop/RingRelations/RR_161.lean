module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_69.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000161`: `RING_000069` (ℤ_(2)) `LOCALIZATION_OF` `RING_000001` (ℤ). `R_69` is
*defined* as `Localization.AtPrime m_69 = Localization m_69.primeCompl`, so this is definitional. -/
@[dart_ring_rel]
theorem RR_161 : LocalizationOf R_69 R_1 :=
  ⟨m_69.primeCompl, ⟨(RingEquiv.refl R_69 : R_69 ≃+* Localization m_69.primeCompl)⟩⟩

end DartLean
