module

public import DartLean.RingProperties.P_112.Def
public import TauCeti.RingTheory.PruferDomain.Basic
public import TauCeti.RingTheory.PruferDomain.Flat
public import TauCeti.RingTheory.PruferDomain.Projective

@[expose] public section

/-! # Bridges between TauCeti's Prüfer domains and `P_112` / `IsPrufer`

* `P_112_iff`: DART's `P_112` is "a domain whose finitely generated ideals are projective",
  which is TauCeti's `IsPruferDomain` under an explicit `IsDomain` instance.
* `IsPrufer_iff`: our domain-free helper `IsPrufer` agrees with TauCeti's `IsPruferDomain` on
  domains.
-/

universe u

namespace DartLean

/-- `P_112` (Prüfer domain) is TauCeti's `IsPruferDomain`, under an explicit `IsDomain`. -/
theorem P_112_iff (R : Type u) [CommRing R] :
    P_112 R ↔ ∃ _ : IsDomain R, TauCeti.IsPruferDomain R := by
  constructor
  · rintro ⟨_, hdom, hproj⟩
    let := hdom
    refine ⟨hdom, ?_⟩
    have hflat : ∀ I : Ideal R, I.FG → Module.Flat R I := fun I hI => by
      have := hproj I hI
      infer_instance
    exact ((TauCeti.isPruferDomain_tfae_flat (R := R)).out 1 3).mpr hflat
  · rintro ⟨hdom, hPrufer⟩
    let := hdom
    have := hPrufer
    refine ⟨inferInstance, hdom, fun I hI => ?_⟩
    have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
    have : Module.IsTorsionFree R I := Submodule.instIsTorsionFree I
    infer_instance

end DartLean
