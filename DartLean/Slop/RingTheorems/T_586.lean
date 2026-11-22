module

public import DartLean.Slop.QuasiFrobenius.Frobenius
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingTheorems.T_581

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000586`: "ring is local AND ring is quasi-Frobenius ===> ring is subdirectly
irreducible".

Raw DART: `hyps = ring_deduced("has",0,23) AND ring_deduced("has",0,19)`,
`concs = ring_deduced("has",0,178)`. All three properties (`P_23` local, `P_19` quasi-Frobenius,
`P_178` subdirectly irreducible) are `SymmetricRingProperty`s (side code `0`), so this is
`P_23 R ∧ P_19 R → P_178 R` with no sidedness bookkeeping.

## Chain

The bridge lemma is **already formalized**: `T_581` (`LOG_000581`, in
`DartLean/Slop/RingTheorems/T_581.lean`) proves `P_101.left R ∧ P_98.left R → P_178 R`, i.e.
essential socle + simple socle together imply subdirectly irreducible. So it suffices to produce
both socle facts for a local quasi-Frobenius ring:

* `P_19 R` unfolds to `P_64.left R ∧ P_80.left R` (Noetherian + self-injective); combined with
  Hopkins–Levitzki this is left Artinian (`isArtinianRing_of_P_19`, already in
  `DartLean/Slop/RingProperties/P_19/Def.lean`), which alone gives **essential** socle
  (`isEssential_socle_of_isArtinianRing`, added to `DartLean/Slop/Socle/Socle.lean` for `T_250`
  — DCC alone makes every nonzero left ideal contain a minimal one, hence meet the socle).
* Local + Artinian + self-injective (`P_80.left R = Module.Injective R R`, `P_19`'s second
  conjunct directly) gives **simple** socle: `1` is then a primitive idempotent, so `_R R` is an
  injective indecomposable, hence uniform, hence its (unique, essential-in-itself) simple
  submodule *is* the socle (`isSimpleModule_socle_of_isLocalRing`, already in
  `DartLean/Slop/QuasiFrobenius/Frobenius.lean`, developed there for the Frobenius-ring socle isomorphism). -/
@[dart_ring_theorem]
theorem T_586 : P_23 R ∧ P_19 R → P_178 R := by
  rintro ⟨hlocal, hqf⟩
  have : IsLocalRing R := hlocal
  have hart : IsArtinianRing R := isArtinianRing_of_P_19 hqf
  have hinj : Module.Injective R R := hqf.2
  exact T_581 ⟨isEssential_socle_of_isArtinianRing R, isSimpleModule_socle_of_isLocalRing R hinj⟩

end DartLean
