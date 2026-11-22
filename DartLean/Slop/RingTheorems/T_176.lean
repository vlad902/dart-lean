module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_28.Def
public import DartLean.Slop.RingProperties.P_30.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000176`: *"ring is primary `<==>` ring is nilpotent radical AND ring is top simple
Artinian."*

All three properties are `symmetric: true` in DART and `SymmetricRingProperty` here, so there is
no sidedness to resolve: the raw rule's `ring_deduced` calls all carry side code `0`.

Unfolding the definitions in this repo, the statement is

* `P_28 R` = `IsSemiprimaryRing R ∧ IsSimpleRing (R ⧸ J(R))`, where `IsSemiprimaryRing R` is
  Mathlib's `IsSemisimpleRing (R ⧸ J(R)) ∧ IsNilpotent (J(R))`;
* `P_21 R` = `IsNilpotent (J(R))`;
* `P_30 R` = `IsSimpleRing (R ⧸ J(R)) ∧ IsArtinianRing (R ⧸ J(R))`.

So — unlike `T_105`/`T_093`, where the right-hand side was *literally* the conjunction defining the
left-hand side — this one is **not** an `Iff.rfl`. `P_28`'s `Def.lean` builds "primary" out of
`P_20` ("semiprimary") and `P_29` ("top simple"), which is DART's `LOG_000175`; `LOG_000176`
replaces "semiprimary" by "nilpotent radical" and strengthens "top simple" to "top simple
Artinian", so after cancelling the common `IsNilpotent (J(R))` and `IsSimpleRing (R ⧸ J(R))`
conjuncts the real content is

  for a *simple* ring `S`:  `IsSemisimpleRing S ↔ IsArtinianRing S`,

taken at `S = R ⧸ J(R)`. That is one half of the Artin–Wedderburn circle of ideas and is in
Mathlib as `IsSimpleRing.isSemisimpleRing_iff_isArtinianRing` (a simple ring is semisimple iff it
is Artinian iff it has a minimal left ideal). The `→` direction alone is the generic instance
`IsSemisimpleRing → IsArtinianRing`; the `←` direction is where the simplicity hypothesis is
used. -/
@[dart_ring_theorem]
theorem T_176 : P_28 R ↔ P_21 R ∧ P_30 R := by
  dsimp [P_21, P_28, P_30]
  constructor
  · rintro ⟨hsp, hsimple⟩
    have _ : IsSemiprimaryRing R := hsp
    have _ : IsSimpleRing (R ⧸ Ring.jacobson R) := hsimple
    exact ⟨hsp.isNilpotent, hsimple, inferInstance⟩
  · rintro ⟨hnil, hsimple, hart⟩
    have _ : IsSimpleRing (R ⧸ Ring.jacobson R) := hsimple
    exact ⟨⟨IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hart, hnil⟩, hsimple⟩

end DartLean
