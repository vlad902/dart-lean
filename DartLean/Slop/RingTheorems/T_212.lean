module

public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.Modules.FinitelyCogenerated

public import Mathlib.RingTheory.FiniteLength

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000212`: *finitely cogenerated* (`P_103`) `<==>` *essential socle* (`P_101`) **and**
*finitely generated socle* (`P_99`). This is Anderson–Fuller, *Rings and Categories of Modules*,
Proposition 10.7, specialized to `M = R`.

Per this repo's left-handed convention all three are the left-module versions (DART says "on the
right"); all three are plain `RingProperty`s, hence `.left`.

The four ingredients, all now available:

* `⟹` essential socle — `essSocle_of_finitelyCogenerated`: finite cogeneration makes the
  poset of nonzero ideals below a given `K ≠ ⊥` closed under infima of chains, so Zorn produces
  an atom below `K`;
* `⟹` finitely generated socle — `fg_socle_of_P_103` (in `DartLean.Slop.Modules.FinitelyCogenerated`):
  the socle is semisimple and inherits finite cogeneration, and a semisimple finitely
  cogenerated module is finitely generated;
* `⟸` `Soc` is semisimple and finitely generated, hence Artinian, hence finitely cogenerated
  (`isFinitelyCogenerated_of_isArtinian`); intersecting a zero-meet family with `Soc` and
  pulling back along `Soc.subtype` produces a finite subfamily `s` with
  `Soc ⊓ (⨅ i ∈ s, N i) = ⊥`, and essentiality of `Soc` then forces `⨅ i ∈ s, N i = ⊥`. -/
@[dart_ring_theorem]
theorem T_212 : P_103.left R ↔ P_101.left R ∧ P_99.left R := by
  dsimp [P_103, P_101, P_99, RingProperty.left]
  constructor
  · intro hfc
    exact ⟨essSocle_of_finitelyCogenerated hfc, fg_socle_of_P_103 hfc⟩
  · rintro ⟨hess, hfg⟩ ι N hN
    set S : Ideal R := Ring.socle R with hS
    have _ : Module.Finite R S := Module.Finite.iff_fg.mpr hfg
    have h0 : (⨅ i, Submodule.comap S.subtype (N i)) = ⊥ := by
      rw [← Submodule.comap_iInf, hN, Submodule.comap_bot, Submodule.ker_subtype]
    obtain ⟨s, hs⟩ :=
      isFinitelyCogenerated_of_isArtinian (fun i => Submodule.comap S.subtype (N i)) h0
    refine ⟨s, ?_⟩
    by_contra hne
    refine hess _ hne ?_
    have hcomap : Submodule.comap S.subtype (⨅ i ∈ s, N i) = ⊥ := by
      simp_rw [Submodule.comap_iInf]
      exact hs
    rw [← Submodule.map_comap_subtype, hcomap, Submodule.map_bot]

end DartLean
