module

public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.CommutativeAlgebra.CompleteIntersectionDimOne
public import DartLean.Slop.CommutativeAlgebra.LciHyperplane
public import DartLean.Slop.Rings.R_138.P_118
public import DartLean.Slop.Rings.R_138.Zeta
public import DartLean.Slop.CommutativeAlgebra.CohenMacaulayLowDim
public import DartLean.Slop.Excellence.JapaneseCompletion
public import DartLean.Slop.Rings.R_138.Dimension

@[expose] public section

namespace DartLean

open MvPolynomial IsLocalRing

/-! # `RING_000138` is a complete intersection (`PROP_000129`)

The source's route is Nishimura's Theorem 1.4, `Â ≅ K[[ζ₁,ζ₂,ζ₃]]/(ζ₁ζ₂)`.  We avoid the structure
of `Â` and cut by the hyperplane `p₀ = z₁ + z₂ + z₃` instead:

* `A` is a normal (`R_138_isIntegrallyClosed`) Noetherian local domain of dimension `2`, so `𝔪`
  is not an associated prime of `A/p₀A` (every associated prime of a principal ideal localises
  to a DVR, hence has height one): some `y ∈ 𝔪` is a nonzerodivisor on `A/p₀A`;
* `A/p₀A` is a one-dimensional local ring of embedding dimension `2` (`μ(𝔪_A) = 3`, since
  `ζ₁ζ₂ = 0` in `Â` makes `A` non-regular, and `p₀ ∉ 𝔪²`) with a nonzerodivisor in its maximal
  ideal, hence a complete intersection
  (`CIDimOne.isCompleteIntersectionLocalRing_of_dim_one_of_mem_nonZeroDivisors`);
* a Noetherian local ring with a complete-intersection hyperplane section `A/xA`, `x ∈ 𝔪 ∖ 𝔪²`
  a nonzerodivisor, is a complete intersection
  (`LciHyperplane.isCompleteIntersectionLocalRing_of_quotient`). -/

theorem toA_138_injective : Function.Injective toA_138 := by
  have h1 : Function.Injective toB_138 := fun x y h =>
    IsFractionRing.injective S_138 L_138 (congrArg Subtype.val h)
  have h2 : Function.Injective (algebraMap Bsub_138 R_138) :=
    IsLocalization.injective R_138 M_138.primeCompl_le_nonZeroDivisors
  exact h2.comp h1

/-- `p₀ ∉ 𝔪²` in `A`: no linear form with a coefficient outside `N` lies in `𝔪²`. -/
theorem toA_p_zero_notMem_sq_138 :
    toA_138 (p_138 0) ∉ maximalIdeal R_138 ^ 2 := by
  intro h
  obtain ⟨u, w, hu, hrel⟩ := exists_coeff_relation_A_138 (c := fun _ => 1) (d := fun _ => 0)
    (v := 0) (by
      have e : toA_138 (∑ j, (fun _ => (1 : S_138)) j * za_138 j) - 0 *
          toA_138 (∑ j, (fun _ => (0 : S_138)) j * za_138 j) = toA_138 (p_138 0) := by
        rw [p_138_zero, p1_138, Fin.sum_univ_three]; simp
      rw [e]; exact h)
  have := hrel 0
  simp only [mul_one, mul_zero, sub_zero] at this
  exact hu this

theorem toA_p_zero_mem_maximalIdeal_138 : toA_138 (p_138 0) ∈ maximalIdeal R_138 := by
  rw [toA_138_apply, ← M_138_map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ (mem_M_of_mem_N_138 (p_138_mem_N 0))

/-- Some `y ∈ 𝔪` is a nonzerodivisor on `A/p₀A`: `A` is normal of dimension `2`, so `𝔪` is not
an associated prime of `A/p₀A`. -/
theorem exists_isSMulRegular_quotient_p_zero_138 :
    ∃ y ∈ maximalIdeal R_138,
      IsSMulRegular (R_138 ⧸ Ideal.span {toA_138 (p_138 0)}) y := by
  have : IsNoetherianRing R_138 := R_138_isNoetherianRing
  have hx0 : toA_138 (p_138 0) ≠ 0 := by
    rw [Ne, ← map_zero toA_138]
    exact fun h => p_138_ne_zero 0 (toA_138_injective h)
  have hdim : ringKrullDim R_138 = 2 :=
    (ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_138_krullDim_eq
  refine exists_mem_isSMulRegular_of_forall_not_le _ _ fun P hP hle => ?_
  have hPp : P.IsPrime := IsAssociatedPrime.isPrime hP
  have hPm : P = maximalIdeal R_138 := le_antisymm (le_maximalIdeal hPp.ne_top) hle
  have := isDiscreteValuationRing_localization_of_mem_associatedPrimes hx0 P hP
  have h1 : ringKrullDim (Localization.AtPrime P) = 1 :=
    IsDiscreteValuationRing.ringKrullDim_eq_one _
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, hPm,
    maximalIdeal_height_eq_ringKrullDim, hdim] at h1
  exact absurd h1 (by decide)

/-- `μ(𝔪_A) = 3`: at most three generators, and `A` is not regular of dimension `2`. -/
theorem R_138_spanFinrank_maximalIdeal_eq_three :
    (maximalIdeal R_138).spanFinrank = 3 := by
  have : IsNoetherianRing R_138 := R_138_isNoetherianRing
  have hlt := ringKrullDim_lt_spanFinrank_of_adicCompletion_mul_eq_zero (zeta_138_ne_zero 0)
    (zeta_138_ne_zero 1) zeta_138_mul_eq_zero
  rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_138_krullDim_eq)] at hlt
  have h2 : 2 < (maximalIdeal R_138).spanFinrank := by exact_mod_cast hlt
  have h3 := R_138_spanFinrank_maximalIdeal_le_three
  omega

/-- **`RING_000138` is a local complete intersection.** -/
theorem R_138_isCompleteIntersectionLocalRing : IsCompleteIntersectionLocalRing R_138 := by
  have : IsNoetherianRing R_138 := R_138_isNoetherianRing
  set x := toA_138 (p_138 0)
  have hx0 : x ≠ 0 := by
    rw [Ne, ← map_zero toA_138]
    exact fun h => p_138_ne_zero 0 (toA_138_injective h)
  have hxm : x ∈ maximalIdeal R_138 := toA_p_zero_mem_maximalIdeal_138
  have hx2 : x ∉ maximalIdeal R_138 ^ 2 := toA_p_zero_notMem_sq_138
  have hreg : x ∈ nonZeroDivisors R_138 := mem_nonZeroDivisors_of_ne_zero hx0
  refine LciHyperplane.isCompleteIntersectionLocalRing_of_quotient hxm hx2 hreg ?_
  have hne : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).1 hxm
  have : Nontrivial (R_138 ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (R_138 ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  -- dimension one
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R_138) hreg) hxm
  rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_138_krullDim_eq)] at hdim
  have hdim1 : ringKrullDim (R_138 ⧸ Ideal.span {x}) = 1 := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R_138 ⧸ Ideal.span {x}) = d := by
      generalize hn : ringKrullDim (R_138 ⧸ Ideal.span {x}) = n
      induction n with
      | bot => exact absurd hn ringKrullDim_ne_bot
      | coe n =>
          induction n with
          | top => exact absurd hn ringKrullDim_ne_top
          | coe n => exact ⟨n, rfl⟩
    rw [hd] at hdim ⊢
    have : d + 1 = 2 := by exact_mod_cast hdim
    have hd1 : d = 1 := by omega
    rw [hd1]; rfl
  -- embedding dimension two
  have hcomap : maximalIdeal R_138 =
      (maximalIdeal (R_138 ⧸ Ideal.span {x})).comap (Ideal.Quotient.mk _) :=
    (IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)).symm
  have hμ := spanFinrank_comap R_138 x _ _ hcomap hxm (by rwa [← pow_two])
  rw [R_138_spanFinrank_maximalIdeal_eq_three] at hμ
  -- a nonzerodivisor in the maximal ideal of `A/xA`
  obtain ⟨y, hym, hy⟩ := exists_isSMulRegular_quotient_p_zero_138
  have hymq : Ideal.Quotient.mk (Ideal.span {x}) y ∈ maximalIdeal (R_138 ⧸ Ideal.span {x}) := by
    rw [hcomap] at hym; exact hym
  have hynzd : Ideal.Quotient.mk (Ideal.span {x}) y ∈ nonZeroDivisors (R_138 ⧸ Ideal.span {x}) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    refine hy (show y • z = y • 0 from ?_)
    rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm, hz]
  exact CIDimOne.isCompleteIntersectionLocalRing_of_dim_one_of_mem_nonZeroDivisors hdim1
    (by omega) hymq hynzd

/-- **`RING_000138 × PROP_000129`**: `A` is a local complete intersection. -/
@[dart_ring_property]
theorem P_129_R_138 : P_129 R_138 := by
  refine ⟨CommMagma.to_isCommutative, ?_⟩
  exact R_138_isCompleteIntersectionLocalRing

end DartLean
