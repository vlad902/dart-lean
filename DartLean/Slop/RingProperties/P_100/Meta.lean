module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_99.Meta

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_100` (nonzero socle)

DART records `PROP_000100` as having stable finite (`MP_5`) and arbitrary (`MP_6`) products. Both
are proved directly from `socle_ne_bot_pi_of_socle_ne_bot`: given *any nonempty* family of rings
with nonzero socle, pick a witness index `i₀` (via the `Nonempty ι` hypothesis now carried by
`MP_5`/`MP_6`'s own framework definitions, `DartLean/RingMetaProperty.lean`) and embed a simple
submodule of `R i₀` into the product as a simple submodule (`PiSocle.singleI`/
`PiSocle.isAtom_singleI`, shared infrastructure in `DartLean/Slop/Products/PiSocle.lean`) — no hypothesis is
needed on the other factors at all. -/

section PositiveCase

variable {ι : Type u} (R : ι → Type u) [∀ i, Ring (R i)]

/-- **The core lemma.** If *any single* factor `R i₀` has nonzero socle, the whole (possibly
infinite) product `∀ i, R i` does too — no finiteness, and no hypothesis on the *other* factors, is
needed: a single simple submodule of `R i₀` embeds as a simple submodule of the product via
`PiSocle.singleI`/`PiSocle.isAtom_singleI`. -/
theorem socle_ne_bot_pi_of_socle_ne_bot (i₀ : ι) (h : Ring.socle (R i₀) ≠ ⊥) :
    Ring.socle (∀ i, R i) ≠ ⊥ := by
  classical
  have hne : {p : Ideal (R i₀) | IsAtom p}.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hempty
    exact h (by rw [socle_eq_sSup_atoms, hempty, sSup_empty])
  obtain ⟨p, hp⟩ := hne
  have hp' : IsAtom p := hp
  have hatom : IsAtom (PiSocle.singleI (R := R) i₀ p) := PiSocle.isAtom_singleI hp'
  intro hbot
  rw [socle_eq_sSup_atoms] at hbot
  exact hatom.1 (le_bot_iff.mp (hbot ▸ le_sSup hatom))

end PositiveCase

/-- **Arbitrary products.** Any nonempty family of nonzero-socle rings has nonzero-socle product:
pick a witness index via `Nonempty ι` and apply `socle_ne_bot_pi_of_socle_ne_bot`. -/
@[dart_metaproperty]
theorem MP_6_P_100 : MP_6 P_100 := by
  dsimp [MP_6, P_100, RingProperty.left]
  intro ι hι R _ hR
  exact socle_ne_bot_pi_of_socle_ne_bot R hι.some (hR hι.some)

/-- **Finite products.** A free specialization of `MP_6_P_100` via the generic `MP_5_of_MP_6`
bridge. -/
@[dart_metaproperty]
theorem MP_5_P_100 : MP_5 P_100 := MP_5_of_MP_6 MP_6_P_100

/-! ## `MP_8`: a full-idempotent corner of a ring with nonzero socle has nonzero socle

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000100`).**

The socle is *not* Morita invariant as an ideal, but "having a simple left ideal" is: under the
lattice correspondence `Ideal (eRe) ≃ [⊥, Re]` (`Corner.spanIdeal`/`Corner.cornerIdeal`) the
simple left ideals of `eRe` match exactly the simple left ideals of `R` that lie inside `Re`. The
one nontrivial point is that fullness forces such an ideal to exist as soon as `R` has any simple
left ideal at all: writing `1 = ∑ᵢ aᵢ e bᵢ`, a nonzero `s` of a simple left ideal `S` satisfies
`s = ∑ᵢ (s aᵢ e) bᵢ`, so right multiplication by some `aᵢ e` does not kill `S`, and its image
`S·(aᵢe) ⊆ Re` is again simple. That is `Corner.exists_isAtom_le_span_singleton` in
`DartLean/Slop/Matrix/CornerMorita.lean`; `Corner.isAtom_cornerIdeal` then brings it down to `eRe`.

Classical background: `Soc(eRe) = e·Soc(R)` for any idempotent (Anderson–Fuller, *Rings and
Categories of Modules*, GTM 13, §§9, 21), and a Morita equivalence carries socles to socles;
the argument above is the elementary form of the nonvanishing half.

Note the contrast with `MP_7`, which fails for `P_100` at `e = 0` (the zero corner): fullness is
genuinely doing work here, not merely excluding `e = 0`. -/

/-- **`MP_8` for `PROP_000100` (nonzero socle)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_100 : MP_8 P_100 := by
  dsimp [MP_8, P_100, RingProperty.left]
  intro R _ e he hfull h
  -- a nonzero socle means the ideal lattice of `R` has an atom
  obtain ⟨S, hS⟩ : ∃ S : Ideal R, IsAtom S := by
    by_contra hcon
    push Not at hcon
    refine h ?_
    have hempty : {p : Ideal R | IsAtom p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp => hcon p hp
    rw [socle_eq_sSup_atoms, hempty, sSup_empty]
  -- fullness produces an atom inside `Re`, which cuts out an atom of `eRe`
  obtain ⟨T, hT, hTe⟩ := Corner.exists_isAtom_le_span_singleton hfull hS
  have hatom : IsAtom (Corner.cornerIdeal he T) := Corner.isAtom_cornerIdeal he hfull hTe hT
  intro hbot
  refine hatom.1 (le_bot_iff.mp ?_)
  rw [← hbot]
  exact TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`)

**DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000100`).**  Both are **TRUE**.

Classically `Soc(Mₙ(R)) = Mₙ(Soc R)` (Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM **131**, §11; Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, §9), so a
nonzero socle stays nonzero.  The proof here runs the corner engine **backwards**, in the shape of
`Corner.injective_matrix_of_index`: `E := E_{i₀i₀}` is a full idempotent of `A := Mₙ(R)` with
`EAE ≅ R` (`Corner.matrixUnit_idem`/`Corner.matrixUnit_full`/`Corner.matrixCornerEquiv`), so
`Soc(EAE) ≠ 0` transports from `R`, and `Corner.spanIdeal_ne_bot` pushes it up the left-ideal
correspondence to `A·Soc(EAE) = Soc A ⊓ A·E ≠ 0` (`Corner.spanIdeal_socle`), whence `Soc A ≠ 0`.
Unlike `P_99`/`P_101` no matrix-specific input is needed: the column decomposition of
`DartLean/Slop/Socle/MatrixSocle.lean` never enters, only fullness of `E`.

`MP_1` (Morita invariance) is then free: `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`)
combines `MP_2_P_100` with `MP_8_P_100` above.  This is the expected answer — the socle is the
trace of the semisimple part, and a Morita equivalence carries simple modules to simple modules,
so "has a minimal left ideal" is a Morita invariant. -/

/-- **`MP_2` for `PROP_000100` (nonzero socle)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_2_P_100 : MP_2.{u} P_100 := by
  dsimp [MP_2, P_100, RingProperty.left]
  intro R _ n hn h
  have he := Corner.matrixUnit_idem (R := R) (⟨0, hn⟩ : Fin n)
  have hfull := Corner.matrixUnit_full (R := R) (⟨0, hn⟩ : Fin n)
  have hcorner : Ring.socle he.Corner ≠ ⊥ :=
    P_100.well_defined (Corner.matrixCornerEquiv (⟨0, hn⟩ : Fin n)).symm h
  have h1 : Corner.spanIdeal he (Ring.socle he.Corner) ≠ ⊥ := Corner.spanIdeal_ne_bot he hcorner
  rw [Corner.spanIdeal_socle he hfull] at h1
  intro hc
  exact h1 (by rw [hc, bot_inf_eq])

/-- **`MP_1` for `PROP_000100` (nonzero socle)** — DART-unrecorded.
Free from `MP_2_P_100` and `MP_8_P_100`. -/
@[dart_metaproperty]
theorem MP_1_P_100 : MP_1.{u} P_100 := MP_1_of_MP_2_and_MP_8 MP_2_P_100 MP_8_P_100

end DartLean
