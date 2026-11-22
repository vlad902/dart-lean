module

public import DartLean.Slop.RingProperties.P_142.Meta
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_49.Def
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

namespace DartLean

namespace LocProdR49

/-! # `ℝ × R_49` localized at `(0, 1)` is `R_49`

`ℝ × R_49` is J-0 (`P_142`): `Spec ℝ` sits in `Spec (ℝ × R_49)` as the clopen basic open
`D((1, 0))`, and the stalk there is `ℝ`, a regular local ring.  Inverting the idempotent
`(0, 1)` gives the factor `R_49 = ℝ[ε]/(ε²)`, which is Artinian local and not a field, hence has
empty regular locus (`not_P_142_R_49`). -/

/-- The product ring `ℝ × R_49`. -/
abbrev B : Type := ℝ × R_49

theorem isIdempotentElem_e₁ : IsIdempotentElem ((1, 0) : B) := by
  ext <;> simp

theorem isIdempotentElem_e₂ : IsIdempotentElem ((0, 1) : B) := by
  ext <;> simp

theorem ker_fst : RingHom.ker (RingHom.fst ℝ R_49) = Ideal.span {1 - ((1, 0) : B)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    ext
    · simpa using hx.symm
    · simp
  · rintro ⟨a, rfl⟩
    simp

theorem ker_snd : RingHom.ker (RingHom.snd ℝ R_49) = Ideal.span {1 - ((0, 1) : B)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    ext
    · simp
    · simpa using hx.symm
  · rintro ⟨a, rfl⟩
    simp

theorem fst_surjective : Function.Surjective (RingHom.fst ℝ R_49) :=
  fun r => ⟨(r, 0), rfl⟩

theorem snd_surjective : Function.Surjective (RingHom.snd ℝ R_49) :=
  fun r => ⟨(0, r), rfl⟩

/-- **`ℝ × R_49` is J-0.** -/
theorem P_142_B : P_142.left B := by
  refine ⟨inferInstance, ?_⟩
  change ∃ U : Set (PrimeSpectrum B), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus B
  obtain ⟨U, hUopen, hUne, hUsub⟩ := (P_142_of_field ℝ).2
  have hemb := IdemSplit.isOpenEmbedding_comap_of_idempotent_ker fst_surjective
    isIdempotentElem_e₁ ker_fst
  have hpre : PrimeSpectrum.comap (RingHom.fst ℝ R_49) ⁻¹' regularLocus B = regularLocus ℝ :=
    IdemSplit.primeLocus_comap_preimage
      (Q := fun A _ => IsRegularLocalRing A) (fun e hA => haveI := hA; _root_.IsRegularLocalRing.of_ringEquiv e)
      _ fst_surjective isIdempotentElem_e₁ ker_fst
  refine ⟨_, hemb.isOpenMap _ hUopen, hUne.image _, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have : p ∈ regularLocus ℝ := hUsub hp
  rw [← hpre] at this
  exact this

/-- **`R_49` is the localization of `ℝ × R_49` away from `(0, 1)`.** -/
theorem localizationOf : LocalizationOf R_49 B := by
  let : IsLocalization.Away ((0, 1) : B) (B ⧸ Ideal.span ({1 - ((0, 1) : B)} : Set B)) :=
    IsLocalization.Away.quotient_of_isIdempotentElem isIdempotentElem_e₂
  refine ⟨Submonoid.powers ((0, 1) : B), ⟨?_⟩⟩
  exact ((RingHom.quotientKerEquivOfSurjective snd_surjective).symm.trans
    (Ideal.quotEquivOfEq ker_snd)).trans
    (IsLocalization.algEquiv (Submonoid.powers ((0, 1) : B))
      (B ⧸ Ideal.span ({1 - ((0, 1) : B)} : Set B))
      (Localization (Submonoid.powers ((0, 1) : B)))).toRingEquiv

end LocProdR49

end DartLean
