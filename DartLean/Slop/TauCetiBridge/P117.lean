module

public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.TauCetiBridge.Homological

@[expose] public section

/-! # Bridge between `P_117` and TauCeti's Cohen–Macaulay rings

`P_117` uses the Mathlib PR #26218 predicate together with Noetherianity; TauCeti's
`TauCeti.Ring.IsCohenMacaulay` bundles Noetherianity and the same localization condition.
-/

universe u

namespace DartLean

/-- `P_117` is TauCeti's `IsCohenMacaulay` for a commutative ring. -/
theorem P_117_iff_tauCeti (R : Type u) [CommRing R] :
    P_117 R ↔ TauCeti.Ring.IsCohenMacaulay R := by
  constructor
  · rintro ⟨_, hnoeth, hCM⟩
    let := hnoeth
    exact (isCohenMacaulayRing_iff_tauCeti R).mp hCM
  · intro h
    have := h
    exact ⟨inferInstance, inferInstance, (isCohenMacaulayRing_iff_tauCeti R).mpr h⟩

end DartLean
