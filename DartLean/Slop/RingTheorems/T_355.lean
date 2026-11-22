module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import Mathlib.RingTheory.LocalProperties.Reduced

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000355`: "ring is J-1 AND ring is reduced ===> ring is J-0".

All three properties are symmetric (side code 0).

**Extra hypothesis `[Nontrivial R]` (deviation from DART).**  For the zero ring
`Spec R = ∅`, so `regularLocus R = ∅` is open (J-1 holds) and `R` is reduced, but J-0 asks for a
*nonempty* open subset of the regular locus, which does not exist.  So `LOG_000355` as stated in
DART is **false for `R = 0`**; it is true for every nonzero ring, which is what is proved here.

Proof.  J-1 gives that `regularLocus R` is open, so it suffices to show it is nonempty — then
`U := regularLocus R` itself witnesses J-0.  Pick a minimal prime `p` (one exists since
`⊥ ≠ ⊤`).  Then:

* `Ring.KrullDimLE 0 (R_p)` by `Ring.KrullDimLE.of_isLocalization` (localizing at a minimal
  prime),
* `IsReduced (R_p)` since localizations of reduced rings are reduced,
* `IsLocalRing (R_p)`,

so `Ring.KrullDimLE.isField_of_isReduced` makes `R_p` a field.  A field is a local Noetherian
PID, hence a regular local ring, so `p ∈ regularLocus R`.

(Note the argument does *not* use J-1's openness beyond transporting it; the real content is
that a reduced nonzero ring has a regular point, namely any minimal prime.  Noetherianity is not
needed: `IsRegularLocalRing` bundles `IsNoetherianRing`, and a field is Noetherian.) -/
@[dart_ring_theorem]
theorem T_355 [Nontrivial R] : P_141 R ∧ P_10 R → P_142 R := by
  dsimp [P_141, P_10, P_142]
  rintro ⟨⟨hcomm, hopen⟩, hred⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨regularLocus R, hopen, ?_, le_rfl⟩
  -- The regular locus contains every minimal prime, and there is one.
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal R)) bot_ne_top
  have hprime : p.IsPrime := hp.1.1
  have : p.IsPrime := hprime
  refine ⟨⟨p, hprime⟩, ?_⟩
  change IsRegularLocalRing (Localization.AtPrime p)
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) :=
    Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  have : IsReduced R := hred
  have hfield : IsField (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced
  let _ := hfield.toField
  infer_instance

end DartLean
