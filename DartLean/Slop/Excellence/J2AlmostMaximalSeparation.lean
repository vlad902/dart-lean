module

public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.Excellence.J2LinearlyCompactDomain
public import DartLean.Slop.RingProperties.P_134.Meta

@[expose] public section

/-! # Adic separation for J-2 almost maximal domains

Brandal's Theorem 2.9 (Trans. Amer. Math. Soc. 183 (1973), 203–222) supplies
linear compactness of the nonzero quotients of each maximal localization.
To prove separation there, let `I` be the intersection of the maximal ideal powers and assume
`I ≠ 0`. In the linearly compact quotient by `𝔪 I`, the intersection of the maximal ideal powers
is `I / 𝔪 I`. The J-2 linear compactness theorem makes this intersection divisible by the maximal
ideal, which also kills it. Now `I = 𝔪 I`, and the linearly compact quotient by `I` is complete
Noetherian. The J-2 obstruction for such divisible ideals gives `I = 0`.
-/

universe u

namespace DartLean
namespace J2AlmostMaximal

open IsLocalRing J2LC

variable {D : Type u} [CommRing D] [IsDomain D]

private theorem omegaIdeal_eq_bot_of_quotients [IsLocalRing D] (hJ : IsJ2 D)
    (hquot : ∀ K : Ideal D, K ≠ ⊥ → IsLinearlyCompact (D ⧸ K) (D ⧸ K)) :
    omegaIdeal D = ⊥ := by
  by_contra hI
  let I := omegaIdeal D
  let K := maximalIdeal D * I
  have hKI : K ≤ I := Ideal.mul_le_right
  have hK : K ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro heq
    have hmem : x * x ∈ K := Ideal.mul_mem_mul (omegaIdeal_le_maximalIdeal hx) hx
    rw [heq, Ideal.mem_bot] at hmem
    exact mul_ne_zero hx0 hx0 hmem
  obtain ⟨hloc, hmax⟩ := isLocalRing_quotient (hKI.trans omegaIdeal_le_maximalIdeal)
  let π := Ideal.Quotient.mk K
  have hp := p170_left_iff_isLinearlyCompact (D ⧸ K)
  have hJ' : IsJ2 (D ⧸ K) := hJ.of_finiteType inferInstance
  have hω : omegaIdeal (D ⧸ K) = I.map π := by
    rw [omegaIdeal]
    simp_rw [hmax hloc, ← Ideal.map_pow]
    refine le_antisymm ?_ (le_iInf fun n => Ideal.map_mono (omegaIdeal_le_pow n))
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.mem_map_of_mem
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    have h := (Submodule.mem_iInf _).mp hz n
    change x ∈ ((maximalIdeal D ^ n).map π).comap π at h
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr (hKI.trans (omegaIdeal_le_pow n))] at h
    exact h
  have hdiv := omegaIdeal_le_mul hJ' (hp.mpr (hquot K hK))
  rw [hω, hmax hloc, ← Ideal.map_mul] at hdiv
  have hmapK : K.map π = ⊥ := by rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  change I.map π ≤ K.map π at hdiv
  rw [hmapK] at hdiv
  have hIK : I ≤ K := by
    rwa [le_bot_iff, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at hdiv
  have hcomp : IsAdicComplete ((maximalIdeal D).map (Ideal.Quotient.mk I)) (D ⧸ I) :=
    { toIsHausdorff := isHausdorff_quotient_omegaIdeal
      toIsPrecomplete := isPrecomplete_of_P_170
        ((p170_left_iff_isLinearlyCompact _).mpr (hquot I hI)) _ }
  obtain ⟨hlocI, hmaxI⟩ := isLocalRing_quotient (omegaIdeal_le_maximalIdeal (D := D))
  have hnoeth : IsNoetherianRing (D ⧸ I) := by
    have : IsAdicComplete (maximalIdeal (D ⧸ I)) (D ⧸ I) := hmaxI hlocI ▸ hcomp
    exact J2Noetherian.isNoetherianRing_of_isJ2_of_isAdicComplete (hJ.of_finiteType inferInstance)
  exact hI (eq_bot_of_isJ2_of_le_maximalIdeal_mul hJ I hIK hnoeth hcomp)

/-- Every maximal localization of a J-2 almost maximal domain is separated for its
maximal-adic topology. -/
theorem separated_at_maximal (hJ : IsJ2 D) (hAMD : IsLocallyAlmostMaximal D)
    (m : Ideal D) [hm : m.IsMaximal] (x : Localization.AtPrime m)
    (hx : ∀ n : ℕ, x ∈ maximalIdeal (Localization.AtPrime m) ^ n) : x = 0 := by
  have hω := omegaIdeal_eq_bot_of_quotients
    (hJ.of_isLocalization m.primeCompl (Localization.AtPrime m)) (hAMD m hm)
  have hmem : x ∈ omegaIdeal (Localization.AtPrime m) := (Submodule.mem_iInf _).mpr hx
  rwa [hω, Ideal.mem_bot] at hmem

end J2AlmostMaximal
end DartLean
