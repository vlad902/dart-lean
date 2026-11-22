module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.Matrix.CornerMorita
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! ## `MP_8`: a full-idempotent corner of a ring with simple socle has simple socle

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000098`).**

Route, on top of the ideal-lattice correspondence `Ideal (eRe) ≃ [⊥, Re]`
(`Corner.spanIdeal`/`Corner.cornerIdeal`) and the atom lemmas added to
`DartLean/Slop/Matrix/CornerMorita.lean`:

1. `Soc(R)` is an atom `S` of `Ideal R`. By `Corner.exists_isAtom_le_span_singleton` (the fullness
   step, see `P_100/Meta.lean`) *some* atom lies inside `Re`; being an atom it is `≤ Soc(R) = S`,
   hence equals `S`. So **`Soc(R) ≤ Re`** — this is where fullness is really used, and it is
   exactly what can fail for a non-full idempotent (`R = Re ⊕ R(1-e)` and
   `Soc(R) = Soc(Re) ⊕ Soc(R(1-e))`, so a non-full `e` can have all of the socle in the other
   summand, making `Soc(eRe) = 0`).
2. `S ∩ eRe` is then an atom of `Ideal (eRe)` (`Corner.isAtom_cornerIdeal`).
3. Conversely every atom `K` of `Ideal (eRe)` has `R·K` an atom of `Ideal R`
   (`Corner.isAtom_spanIdeal`), hence `R·K ≤ Soc(R) = S`, hence `K = (R·K) ∩ eRe ≤ S ∩ eRe`.
   So `Soc(eRe) = S ∩ eRe`, an atom.

**Consistency with DART.** DART records `METAPROP_000001` (Morita) and `METAPROP_000002` (matrix)
as **false** for `PROP_000098`, and indeed `Soc(Mₙ(R)) = Mₙ(Soc(R))` is a direct sum of `n` copies
of a simple left ideal, so simplicity of the socle fails for `n ≥ 2`. Since
`MP_1 ↔ MP_2 ∧ MP_8` (`MP_1_of_MP_2_and_MP_8`), the Morita failure is entirely on the matrix leg,
leaving `MP_8` free to hold — the same split already seen for `P_7` (Baer) and `P_92`
(continuous). -/

/-- **`MP_8` for `PROP_000098` (simple socle)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_98 : MP_8 P_98 := by
  dsimp [MP_8, P_98, RingProperty.left]
  intro R _ e he hfull h
  rw [isSimpleModule_iff_isAtom] at h ⊢
  -- step 1: the socle of `R`, being the unique atom, sits inside `Re`
  obtain ⟨T, hT, hTe⟩ := Corner.exists_isAtom_le_span_singleton hfull h
  have hTsoc : T ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hT)
  have hTS : T = Ring.socle R := (h.le_iff.mp hTsoc).resolve_left hT.1
  have hle : Ring.socle R ≤ Ideal.span ({e} : Set R) := hTS ▸ hTe
  -- step 2: it cuts out an atom of `Ideal (eRe)`
  have hatom : IsAtom (Corner.cornerIdeal he (Ring.socle R)) :=
    Corner.isAtom_cornerIdeal he hfull hle h
  -- step 3: it is the whole socle of `eRe`
  have heq : Ring.socle he.Corner = Corner.cornerIdeal he (Ring.socle R) := by
    refine le_antisymm ?_ (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom))
    rw [socle_eq_sSup_atoms]
    refine sSup_le fun K hK => ?_
    have hKatom : IsAtom K := hK
    have h1 : Corner.spanIdeal he K ≤ Ring.socle R :=
      TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr (Corner.isAtom_spanIdeal he hfull hKatom))
    have h2 := Corner.cornerIdeal_mono he h1
    rwa [Corner.cornerIdeal_spanIdeal] at h2
  rw [heq]
  exact hatom

end DartLean
