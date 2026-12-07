module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.GlobalDimension
public import MathlibPRs.PR26218.RingTheory.CohenMacaulay.Basic
public import MathlibPRs.PR29558.RingTheory.GlobalDimension

@[expose] public section

/-! # Bridges between TauCeti and the vendored PR notions of homological algebra

* `TauCeti.globalDimension R = globalDimension R` (the two definitions coincide).
* `IsCohenMacaulayLocalRing R ↔ Module.IsCohenMacaulay R R` for a local ring.
* `IsCohenMacaulayRing R ↔ TauCeti.Ring.IsCohenMacaulay R` for a Noetherian ring.
-/

universe u v

namespace DartLean

theorem tauCeti_globalDimension_eq (R : Type u) [Ring R] :
    TauCeti.globalDimension.{v} R = _root_.globalDimension.{v} R := by
  simp only [TauCeti.globalDimension, CategoryTheory.Abelian.globalDimension_def]
  rfl

theorem isCohenMacaulayLocalRing_iff_module (R : Type u) [CommRing R] [IsLocalRing R]
    [Small.{u} R] : IsCohenMacaulayLocalRing R ↔ Module.IsCohenMacaulay R R := by
  rw [isCohenMacaulayLocalRing_iff, ModuleCat.isCohenMacaulay_iff, Module.isCohenMacaulay_iff]
  exact or_congr_right eq_comm

theorem isCohenMacaulayRing_iff_tauCeti (R : Type u) [CommRing R] [IsNoetherianRing R] :
    IsCohenMacaulayRing R ↔ TauCeti.Ring.IsCohenMacaulay R := by
  rw [TauCeti.Ring.isCohenMacaulay_iff_forall_localization, isCohenMacaulayRing_def]
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  have := IsLocalization.AtPrime.isLocalRing (Localization.AtPrime p) p
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ ‹_›
  exact isCohenMacaulayLocalRing_iff_module _

end DartLean
