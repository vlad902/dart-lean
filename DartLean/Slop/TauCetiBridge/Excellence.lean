module

public import DartLean.Slop.RingProperties.P_137.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import TauCeti.RingTheory.UniversallyJapanese

@[expose] public section

/-! # Bridges between TauCeti and DART notions of N-1, N-2 and universally Japanese rings

* `P139.isJapanese_iff`: for a domain, `P138.IsJapanese` is TauCeti's `IsJapanese`.
* `P_137_iff`, `P_138_iff`, `P_139_iff`: `P_137` (N-1) is "domain and `IsN1`", `P_138` (N-2) is
  "domain and `IsJapanese`", `P_139` is `IsUniversallyJapanese`.

TauCeti's `IsN1` has no domain clause (it uses the total ring of fractions), so `P_137` keeps its
`IsDomain` conjunct; TauCeti's `IsJapanese` takes `[IsDomain R]` as an instance argument.
-/

universe u

namespace DartLean

open TauCeti.Ring

/-- For a domain, `P138.IsJapanese` is TauCeti's `IsJapanese`: the two have the same field, one as
a hypothesis `Module.Finite`, the other as an instance `FiniteDimensional`. -/
theorem P139.isJapanese_iff (A : Type u) [CommRing A] [IsDomain A] :
    P138.IsJapanese A ↔ TauCeti.Ring.IsJapanese A :=
  ⟨fun h ↦ ⟨fun L _ _ _ _ _ ↦ h L inferInstance⟩, fun h L _ _ _ _ hfin ↦
    have : FiniteDimensional (FractionRing A) L := hfin
    h.finite_integralClosure_fractionRing L⟩

/-- `P_137` (N-1) is "domain and TauCeti's `IsN1`". -/
theorem P_137_iff (R : Type u) [CommRing R] : P_137 R ↔ IsDomain R ∧ IsN1 R :=
  ⟨fun ⟨_, hd, hf⟩ ↦ ⟨hd, ⟨hf⟩⟩, fun ⟨hd, hf⟩ ↦ ⟨inferInstance, hd, hf.finite_integralClosure_fractionRing⟩⟩

/-- `P_138` (N-2) is "domain and TauCeti's `IsJapanese`". -/
theorem P_138_iff_exists (R : Type u) [CommRing R] :
    P_138 R ↔ ∃ _ : IsDomain R, IsJapanese R :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨_, (P139.isJapanese_iff R).mp h⟩,
    fun ⟨_, h⟩ ↦ ⟨inferInstance, inferInstance, (P139.isJapanese_iff R).mpr h⟩⟩

/-- For a domain, `P_138` (N-2) is TauCeti's `IsJapanese`. -/
theorem P_138_iff (R : Type u) [CommRing R] [IsDomain R] : P_138 R ↔ IsJapanese R :=
  (P_138_iff_exists R).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨inferInstance, h⟩⟩

/-- `P_139` (universally Japanese) is TauCeti's `IsUniversallyJapanese`. -/
theorem P_139_iff (R : Type u) [CommRing R] : P_139 R ↔ IsUniversallyJapanese R :=
  ⟨fun ⟨_, h⟩ ↦ ⟨fun S _ _ _ hft ↦ (P139.isJapanese_iff S).mp (h S hft inferInstance)⟩,
    fun h ↦ ⟨inferInstance, fun A _ _ _ _ ↦
      (P139.isJapanese_iff A).mpr (h.isJapanese_of_finiteType A)⟩⟩

end DartLean
