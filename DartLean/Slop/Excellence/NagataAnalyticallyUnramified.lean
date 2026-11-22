module

public import DartLean.Slop.Excellence.NagataRing
public import DartLean.Slop.Excellence.JapaneseCompletion

@[expose] public section

/-! # A local Nagata domain is analytically unramified

**Stacks [0331](https://stacks.math.columbia.edu/tag/0331)** (Algebra, Lemma
"local-nagata-domain-analytically-unramified"): if `(A, 𝔪)` is a Noetherian local Nagata domain,
its completion `Â` is reduced (`isReduced_localCompletion_of_isNagata`).

Induction on `dim A`:
* *normal case* (`isReduced_localCompletion_of_isNagata_of_isIntegrallyClosed`): Stacks 0330 via
  `isReduced_localCompletion_of_isIntegrallyClosed`, whose hypothesis (`A ⧸ 𝔭` analytically
  unramified for `𝔭 ≠ 0`) is the induction hypothesis, as `dim A ⧸ 𝔭 < dim A`;
* *general case*: the normalization `S` of `A` is finite (N-2) and Nagata, so each `S_𝔫` is a
  normal local Nagata domain of dimension `≤ dim A`; and `Â ↪ S ⊗_A Â ≅ ∏_𝔫 (S_𝔫)^`
  (flatness and Stacks 07N9, `tensorEquivPi'`).
-/

namespace DartLean

universe u

open IsLocalRing
open scoped TensorProduct

/-- `Â` is reduced when `A` is a field. -/
theorem isReduced_localCompletion_of_maximalIdeal_eq_bot {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (h : maximalIdeal A = ⊥) :
    IsReduced (localCompletion A) := by
  have hmax : maximalIdeal (localCompletion A) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [AdicCompletion.maximalIdeal_eq_map] at hz
    exact (Ideal.map_le_iff_le_comap.mpr (h.le.trans bot_le)) hz
  let _ : Field (localCompletion A) :=
    ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hmax).toField
  infer_instance

/-- `dim A ⧸ 𝔭 + 1 ≤ dim A` for a nonzero prime `𝔭` of a domain. -/
theorem ringKrullDim_quotient_add_one_le {A : Type u} [CommRing A] [IsDomain A] (𝔭 : Ideal A)
    (h : 𝔭 ≠ ⊥) : ringKrullDim (A ⧸ 𝔭) + 1 ≤ ringKrullDim A := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hle : Ideal.span {r} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).mpr hr
  have h1 : ringKrullDim (A ⧸ 𝔭) ≤ ringKrullDim (A ⧸ Ideal.span {r}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  exact (add_le_add h1 le_rfl).trans
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hr0))

theorem le_of_add_one_le_natCast_add_one {a : WithBot ℕ∞} {n : ℕ} (h : a + 1 ≤ ((n + 1 : ℕ) : WithBot ℕ∞)) :
    a ≤ n := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((⊤ : ℕ∞) + 1 : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
      rw [top_add, top_le_iff] at h2
      exact ENat.natCast_ne_top _ h2
    | coe a =>
      have : a + 1 ≤ n + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : a ≤ n)

/-- **The normal case.**  A normal Noetherian local Nagata domain of dimension `≤ n + 1` is
analytically unramified, given that every Noetherian local Nagata domain of dimension `≤ n` is. -/
theorem isReduced_localCompletion_of_isNagata_of_isIntegrallyClosed (n : ℕ)
    (IH : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsDomain B],
      ringKrullDim B ≤ n → IsNagata B → IsReduced (localCompletion B))
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] (hdim : ringKrullDim A ≤ (n + 1 : ℕ)) (h : IsNagata A) :
    IsReduced (localCompletion A) := by
  by_cases hne : maximalIdeal A = ⊥
  · exact isReduced_localCompletion_of_maximalIdeal_eq_bot hne
  refine isReduced_localCompletion_of_isIntegrallyClosed hne fun 𝔭 _ _ h𝔭 => ?_
  refine IH (A ⧸ 𝔭) ?_ (h.quotient 𝔭)
  exact le_of_add_one_le_natCast_add_one ((ringKrullDim_quotient_add_one_le 𝔭 h𝔭).trans hdim)

/-- **Stacks 0331.**  A Noetherian local Nagata domain is analytically unramified. -/
theorem isReduced_localCompletion_of_isNagata {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] (h : IsNagata A) : IsReduced (localCompletion A) := by
  suffices H : ∀ n : ℕ, ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
      [IsDomain B], ringKrullDim B ≤ n → IsNagata B → IsReduced (localCompletion B) by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim A ≤ n := by
      have : ringKrullDim A < ⊤ := ringKrullDim_lt_top
      induction h' : ringKrullDim A using WithBot.recBotCoe with
      | bot => exact ⟨0, bot_le⟩
      | coe a =>
        rw [h'] at this
        induction a using ENat.recTopCoe with
        | top => exact absurd this (lt_irrefl _)
        | coe a => exact ⟨a, le_rfl⟩
    exact H n A hn h
  intro n
  induction n with
  | zero =>
    intro B _ _ _ _ hB _
    refine isReduced_localCompletion_of_maximalIdeal_eq_bot ?_
    by_contra hne
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have := ringKrullDim_quotient_add_one_le (maximalIdeal B) hne
    have h0 : ringKrullDim B ≤ 0 := by exact_mod_cast hB
    have hq : (0 : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ maximalIdeal B) := ringKrullDim_nonneg_of_nontrivial
    have h1 := (add_le_add hq le_rfl).trans (this.trans h0)
    rw [zero_add] at h1
    exact absurd h1 (by decide)
  | succ n IH =>
    intro A _ _ _ _ hdim h
    -- the normalization `S`
    set S := integralClosure A (FractionRing A)
    have hN2 : IsN2 A := IsN2.of_ringEquiv (RingEquiv.quotientBot A) (h.2 ⊥ Ideal.isPrime_bot)
    have : Module.Finite A S := hN2.finite_integralClosure (FractionRing A)
    have hS : IsNagata S := h.of_moduleFinite
    have : IsNoetherianRing S := hS.1
    have : IsIntegrallyClosed S :=
      integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)
    have hdimS : ringKrullDim S ≤ ringKrullDim A := TauCeti.ringKrullDim_le_of_isIntegral
    -- every `S_𝔫` is analytically unramified
    have hloc : ∀ i : MaximalSpectrum S,
        IsReduced (localCompletion (Localization.AtPrime i.asIdeal)) := by
      intro i
      have : IsIntegrallyClosed (Localization.AtPrime i.asIdeal) :=
        isIntegrallyClosed_of_isLocalization _ i.asIdeal.primeCompl
          i.asIdeal.primeCompl_le_nonZeroDivisors
      have : IsDomain (Localization.AtPrime i.asIdeal) :=
        IsLocalization.isDomain_localization i.asIdeal.primeCompl_le_nonZeroDivisors
      refine isReduced_localCompletion_of_isNagata_of_isIntegrallyClosed n IH ?_
        (hS.of_isLocalization i.asIdeal.primeCompl)
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height i.asIdeal]
      exact Ideal.height_le_ringKrullDim_of_isPrime.trans (hdimS.trans hdim)
    -- `Â ↪ S ⊗ Â ≅ ∏ (S_𝔫)^`
    have hinj : Function.Injective (Algebra.TensorProduct.includeRight :
        localCompletion A →ₐ[A] S ⊗[A] localCompletion A) := by
      have h1 : Function.Injective ((Algebra.linearMap A S).rTensor (localCompletion A)) :=
        Module.Flat.rTensor_preserves_injective_linearMap _
          (FaithfulSMul.algebraMap_injective A S)
      intro u v huv
      apply (TensorProduct.lid A (localCompletion A)).symm.injective
      apply h1
      simpa [TensorProduct.lid_symm_apply, Algebra.TensorProduct.includeRight_apply] using huv
    have : IsReduced (S ⊗[A] localCompletion A) :=
      isReduced_of_injective (tensorEquivPi' A S).toRingEquiv.toRingHom
        (tensorEquivPi' A S).injective
    exact isReduced_of_injective (Algebra.TensorProduct.includeRight :
      localCompletion A →ₐ[A] S ⊗[A] localCompletion A) hinj

end DartLean
