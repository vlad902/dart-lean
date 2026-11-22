module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Slop.Rings.R_85.Def

@[expose] public section

namespace DartLean

/-- `RING_000085` (`ℚ₂`) `LOCALIZATION_OF` `RING_000084` (`ℤ₂`), `ℚ₂ = Frac ℤ₂`
(Mathlib's `IsFractionRing ℤ_[p] ℚ_[p]`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100016 : LocalizationOf R_85 R_84 := by
  have : IsFractionRing (PadicInt 2) (Padic 2) := inferInstance
  exact ⟨nonZeroDivisors (PadicInt 2),
    ⟨(IsLocalization.algEquiv (nonZeroDivisors (PadicInt 2))
      (Localization (nonZeroDivisors (PadicInt 2))) (Padic 2)).symm.toRingEquiv⟩⟩

end DartLean
