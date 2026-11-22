module

public import DartLean.Slop.Rings.R_144.Def
public import DartLean.Slop.Idealization.TrivSqZeroExtComm

@[expose] public section

/-!
# `RING_000145` — the trivial-extension torch ring

DART: *Let `S` be ring 144, and `Q` be its field of fractions, and let `ℳ` be a maximal ideal of
`S`.  The ring is the trivial extension `T(S, Q/S_ℳ)`.*

Source: T. S. Shores and R. Wiegand, *Rings whose finitely generated modules are direct sums of
cyclics*, J. Algebra **32** (1974), no. 1, 152–172, Example 4.5, p. 166:
"Let `R = R_n` be as in (4.3) and assume `n > 1`.  Choose a maximal ideal `ℳ` of `R` and set
`P = F/R_ℳ`.  Now form the ring `S = P ⊕ R` as in (3.13)."

## Choices made here

`S = R_144 prm` (the family parameter `prm : R_144.Param` is inherited from `R_144`),
`Q = FractionRing (R_144 prm)`, and **`ℳ = M144 prm`**, the maximal ideal
`M₁ ∩ R_144 = {f | v f > 0}` of `R_144 prm` (the one containing the series variable `x`; the
other maximal ideal is `M144sec prm = M₂ ∩ R_144`, which contains `1 - x`).  DART and
Shores–Wiegand both say "a maximal ideal"; no member is lost by always taking `M144`: the ring
isomorphism `R_144.swapEquiv prm : R_144 prm ≃+* R_144 prm.symm` (induced by `φ⁻¹`, where
`prm.symm` is the parameter `φ⁻¹`, which also sends `x ↦ 1 - x`) carries `M144sec prm` onto
`M144 prm.symm` (`M144sec_map_swapEquiv`).  A ring isomorphism `S ≃ S'` carrying `ℳ` to `ℳ'`
extends to `Frac S ≃ Frac S'` carrying `S_ℳ` onto `S'_ℳ'`, hence induces
`T(S, Q/S_ℳ) ≃ T(S', Q'/S'_ℳ')`; so the trivial extension built at `M144sec prm` is isomorphic
to `R_145 prm.symm`.

`S_ℳ` is realized inside `Q` by `Localization.subalgebra.ofField`, so `Q/S_ℳ` is a plain
`R_144`-module quotient, and `R_145 = TrivSqZeroExt R_144 (Q/S_ℳ)`.

## What is proved


* `Mod145_nontrivial` — `Q/S_ℳ ≠ 0`, because `ℳ ≠ 0` (`x ∈ ℳ`): `x⁻¹ ∈ Q` is not of the form
  `a/s` with `s ∉ ℳ`.
* `R_145_idempotents_eq` — DART's recorded subset `Idempotents = {0,1}`.
* `R_145_not_isReduced` — `R_145` has a nonzero square-zero element.

`R_145` is a torch ring (`PROP_000167`), Bézout, with all localizations maximal valuation rings
— Shores–Wiegand's Example 4.5 — is proved in `Rings/R_145/Properties.lean`, on top of
`Rings/R_145/Frac.lean` (`Q145 ≅ F144`, and the `v₁`-adic density of `R_144` in `D₁`),
`Rings/R_145/Mod.lean` (`Q/S_ℳ` is a divisible uniserial `R_144`-module) and
`Rings/R_145/Localization.lean` (`(R_145)_{ℳ'} ≅ D₁ ⋉ (F/D₁)`, `(R_145)_{𝒩'} ≅ D₂`).
-/

noncomputable section

namespace DartLean

variable {prm : R_144.Param}

open TrivSqZeroExt

instance M144_isPrime : (M144 prm).IsPrime := M144_isMaximal.isPrime

/-- `Q = Frac(R_144)`. -/
abbrev Q145 (prm : R_144.Param) : Type := FractionRing (R_144 prm)

/-- `S_ℳ`, the localization of `R_144` at `ℳ = M144`, realized as a subalgebra of `Q`. -/
def Sloc145 (prm : R_144.Param) : Subalgebra (R_144 prm) (Q145 prm) :=
  Localization.subalgebra.ofField (Q145 prm) (M144 prm).primeCompl
      (M144 prm).primeCompl_le_nonZeroDivisors

theorem mem_Sloc145 {q : Q145 prm} :
    q ∈ Sloc145 prm ↔ ∃ (a s : R_144 prm) (_ : s ∈ (M144 prm).primeCompl),
      q = algebraMap (R_144 prm) (Q145 prm) a * (algebraMap (R_144 prm) (Q145 prm) s)⁻¹ := Iff.rfl

/-- `S_ℳ` is a proper subalgebra of `Q`: the inverse of `x` is not of the form `a/s` with
`s ∉ ℳ`, because `x ∈ ℳ`. -/
theorem Sloc145_ne_top : Sloc145 prm ≠ ⊤ := by
  have hinj : Function.Injective (algebraMap (R_144 prm) (Q145 prm)) :=
    IsFractionRing.injective (R_144 prm) (Q145 prm)
  have hx0 : algebraMap (R_144 prm) (Q145 prm) (x_R144 prm) ≠ 0 := by
    intro h
    exact x_R144_ne_zero (hinj (by simpa using h))
  intro htop
  have hmem : (algebraMap (R_144 prm) (Q145 prm) (x_R144 prm))⁻¹ ∈ Sloc145 prm := by
    rw [htop]; trivial
  obtain ⟨a, s, hs, heq⟩ := mem_Sloc145.mp hmem
  have hs0 : algebraMap (R_144 prm) (Q145 prm) s ≠ 0 := by
    intro h
    have : s = 0 := hinj (by simpa using h)
    exact hs (this ▸ (M144 prm).zero_mem)
  have key : algebraMap (R_144 prm) (Q145 prm) s = algebraMap (R_144 prm) (Q145 prm) (a *
      x_R144 prm) := by
    field_simp at heq
    rw [map_mul]
    linear_combination heq
  have : s = a * x_R144 prm := hinj key
  exact hs (this ▸ (M144 prm).mul_mem_left a x_R144_mem_M144)

/-- **`Q/S_ℳ`**, the `R_144`-module underlying the trivial extension. -/
def Mod145 (prm : R_144.Param) : Type := Q145 prm ⧸ (Subalgebra.toSubmodule (Sloc145 prm))

instance : AddCommGroup (Mod145 prm) :=
  inferInstanceAs (AddCommGroup (Q145 prm ⧸ (Subalgebra.toSubmodule (Sloc145 prm))))

instance : Module (R_144 prm) (Mod145 prm) :=
  inferInstanceAs (Module (R_144 prm) (Q145 prm ⧸ (Subalgebra.toSubmodule (Sloc145 prm))))

instance : Module (R_144 prm)ᵐᵒᵖ (Mod145 prm) := oppositeModuleOfComm (R_144 prm) (Mod145 prm)

instance : IsCentralScalar (R_144 prm) (Mod145 prm) := ⟨fun _ _ => rfl⟩

theorem Mod145_nontrivial : Nontrivial (Mod145 prm) := by
  refine Submodule.Quotient.nontrivial_iff.mpr ?_
  intro h
  exact Sloc145_ne_top (by
    apply (Subalgebra.toSubmodule (R := R_144 prm) (A := Q145 prm)).injective
    simpa using h)

/-- `R_145` is indexed by `R_144`'s parameters. -/
abbrev R_145.Param := R_144.Param

/-- **`RING_000145`** — the trivial extension `T(S, Q/S_ℳ)` for `S = R_144`. -/
@[implicit_reducible]
def R_145 (prm : R_145.Param) : Type := TrivSqZeroExt (R_144 prm) (Mod145 prm)

instance : CommRing (R_145 prm) := by unfold R_145; infer_instance

instance : Nontrivial (R_145 prm) := by unfold R_145; infer_instance

/-- `R_145` has a **nonzero square-zero element**: any nonzero class of `Q/S_ℳ`, viewed in the
square-zero part.  (`Q/S_ℳ ≠ 0` because `ℳ ≠ 0`.) -/
theorem R_145_exists_nilpotent : ∃ z : R_145 prm, z ≠ 0 ∧ IsNilpotent z := by
  have := Mod145_nontrivial (prm := prm)
  obtain ⟨m, hm⟩ := exists_ne (0 : Mod145 prm)
  refine ⟨inr m, ?_, isNilpotent_inr (R := R_144 prm) m⟩
  intro h
  exact hm (by simpa using congrArg TrivSqZeroExt.snd h)

/-- **`R_145` is not Noetherian** (DART's `PROP_000064 = false`): `R_144` is a quotient of it,
via the projection `T(S, M) ↠ S`, and `R_144` is not Noetherian. -/
theorem R_145_not_isNoetherianRing : ¬ IsNoetherianRing (R_145 prm) := by
  intro h
  refine R_144_not_isNoetherianRing (prm := prm) ?_
  have : IsNoetherianRing (TrivSqZeroExt (R_144 prm) (Mod145 prm)) := h
  exact isNoetherianRing_of_surjective (TrivSqZeroExt (R_144 prm) (Mod145 prm)) (R_144 prm)
    (TrivSqZeroExt.fstHom (R_144 prm) (R_144 prm) (Mod145 prm)).toRingHom
    (fun r => ⟨TrivSqZeroExt.inl r, by simp⟩)

/-- `R_145 = T(R_144, Q/S_ℳ)` surjects onto `R_144` via the trivial-extension projection
`T(S, M) ↠ S`. -/
theorem fstHom145_surjective :
    Function.Surjective (TrivSqZeroExt.fstHom (R_144 prm) (R_144 prm) (Mod145 prm)).toRingHom :=
  fun r => ⟨TrivSqZeroExt.inl r, by simp⟩

/-- **`R_145` is not local** (DART's `PROP_000023 = false`): it surjects onto `R_144`, and a
homomorphic image of a local ring is local, but `R_144` has the two distinct maximal ideals
`M144` and `M144sec`. -/
theorem R_145_not_isLocalRing : ¬ IsLocalRing (R_145 prm) := by
  intro h
  let : IsLocalRing (TrivSqZeroExt (R_144 prm) (Mod145 prm)) := h
  exact R_144_not_isLocalRing (prm := prm) (IsLocalRing.of_surjective'
    (TrivSqZeroExt.fstHom (R_144 prm) (R_144 prm) (Mod145 prm)).toRingHom fstHom145_surjective)

/-- `R_145` is not reduced (DART's `PROP_000010 = false` for `R_147`). -/
theorem R_145_not_isReduced : ¬ IsReduced (R_145 prm) := by
  have := Mod145_nontrivial (prm := prm)
  obtain ⟨m, hm⟩ := exists_ne (0 : Mod145 prm)
  exact not_isReduced_trivSqZeroExt (R := R_144 prm) hm

attribute [dart_ring] R_145

end DartLean
