module

public import DartLean.Slop.FPF.SemilocalFPF.PrimeProjective
public import DartLean.Slop.FPF.SemilocalFPF.UniformDimension
public import DartLean.Slop.PI.PIRules
public import DartLean.Slop.Regular.StableRange

@[expose] public section

/-! # A free summand in finite modules over semilocal FPF rings

Compare the simple multiplicities of the detected top with those of the residue ring.
Amplify the module and split off the largest free power allowed by the limiting simple
type. Its complement cannot generate, so FPF gives a nonzero annihilator. On powers
of this annihilator the split surjection restricts to an injection. Finite uniform
dimension shows that the free power has at least as many factors as the amplified
module, so the detected top already surjects onto the residue ring.
-/

namespace DartLean.SemilocalFPF

open Function DetectedTop

universe u

variable {R : Type u} [Ring R]
variable {M : Type u} [AddCommGroup M] [Module R M]

private theorem le_of_ker_annihilator_ne_bot (hdim : HasFiniteUniformDimension R R)
    (j : R →ₗ[R] M) (hj : Injective j) {k t : ℕ}
    (f : (Fin k → M) →ₗ[R] (Fin t → R)) (s : (Fin t → R) →ₗ[R] (Fin k → M))
    (hs : f.comp s = LinearMap.id) (hK : Module.annihilator R f.ker ≠ ⊥) : k ≤ t := by
  classical
  let K := Module.annihilator R f.ker
  let J : (Fin k → K) →ₗ[R] (Fin k → M) :=
    LinearMap.pi fun i => j.comp (K.subtype.comp (LinearMap.proj i))
  have hJ : Injective J :=
    fun a b hab => funext fun i => K.subtype_injective (hj (congrFun hab i))
  have hsum (a : Fin k → K) : J a = ∑ i, (a i : R) • Pi.single i (j 1) := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · change j (a l : R) = ((a l : R) • (Pi.single l (j 1) : Fin k → M)) l
      rw [Pi.smul_apply, Pi.single_eq_same, ← map_smul, smul_eq_mul, mul_one]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  let F : (Fin k → K) →ₗ[R] (Fin t → K) := LinearMap.pi fun l =>
    ((LinearMap.proj l).comp (f.comp J)).codRestrict K fun a => by
      change f (J a) l ∈ K
      rw [hsum, map_sum, Finset.sum_apply]
      exact K.sum_mem fun i _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact Ideal.IsTwoSided.mul_mem_of_left _ (a i).property
  have hF : Injective F := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro a ha
    have hfa : f (J a) = 0 := funext fun l =>
      congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp ha) l)
    let w (i : Fin k) : f.ker := ⟨Pi.single i (j 1) - s (f (Pi.single i (j 1))), by
      have h := LinearMap.congr_fun hs (f (Pi.single i (j 1)))
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr h.symm⟩
    have hw (i : Fin k) : (a i : R) • (w i : Fin k → M) = 0 :=
      congrArg Subtype.val (Module.mem_annihilator.mp (a i).property (w i))
    have hzero : J a - s (f (J a)) = 0 := by
      rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      simp_rw [map_smul, ← smul_sub]
      exact Finset.sum_eq_zero fun i _ => hw i
    rw [hfa, map_zero, sub_zero] at hzero
    exact (Submodule.mem_bot R).mpr (hJ (hzero.trans J.map_zero.symm))
  have hdimK := PIRules.hasFiniteUniformDimension_of_injective K.subtype K.subtype_injective hdim
  have hpos : 0 < (udim R K).toNat := by
    have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
    have hne : udim R K ≠ 0 := fun h => top_ne_bot (udim_eq_zero_iff.mp h)
    exact Nat.pos_of_ne_zero fun he => hne (by rw [udim_eq_toNat hdimK, he, Nat.cast_zero])
  have h := ENat.toNat_le_toNat (udim_le_of_injective hF)
    (udim_ne_top (hasFiniteUniformDimension_pi_fin hdimK t))
  rw [udim_pi_fin hdimK, udim_pi_fin hdimK, ENat.toNat_mul, ENat.toNat_mul,
    ENat.toNat_natCast, ENat.toNat_natCast] at h
  exact Nat.le_of_mul_le_mul_right h hpos

/-- A finitely generated module containing the regular module has a split surjection
onto the regular module over a semilocal left FPF ring. -/
theorem exists_surjective_of_embedding [Module.Finite R M] (h24 : P_24 R)
    (h79 : P_79.left R) (hdim : HasFiniteUniformDimension R R)
    (j : R →ₗ[R] M) (hj : Injective j) : ∃ f : M →ₗ[R] R, Surjective f := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl => exact ⟨0, fun r => ⟨0, Subsingleton.elim _ _⟩⟩
  | inr =>
    let S := R ⧸ Ring.jacobson R
    let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top R).ne
    let : IsArtinianRing S := h24
    let : IsSemisimpleRing S :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    let : Module.Finite S (Top R M) := Module.Finite.of_restrictScalars_finite R S (Top R M)
    have hfaith : FaithfulSMul R M := ⟨fun {a b} h => hj (by
      simpa only [← map_smul, smul_eq_mul, mul_one] using h (j 1))⟩
    obtain ⟨n, g, hg⟩ := h79 M inferInstance hfaith
    obtain ⟨g', hg'⟩ := topGenerator g hg
    choose U hU hE using fun i : isotypicComponents S S => i.property
    obtain ⟨k, t, _, i, q, hq, hkill, hdescend⟩ := block_map U hU hE g' hg'
    obtain ⟨f, hf, hfq⟩ := exists_surjective_lift R M h24 (q.restrictScalars R) hq
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
    let N := f.ker
    obtain ⟨p, hp⟩ := exists_kernel_retraction f s hs
    have : Module.Finite R N := Module.Finite.of_surjective p fun x =>
      ⟨N.subtype x, LinearMap.congr_fun hp x⟩
    have hK : Module.annihilator R N ≠ ⊥ := fun h =>
      not_generator_ker_of_missing_block q (U i) hkill f s hs hfq
        (h79 N inferInstance (Module.annihilator_eq_bot.mp h))
    obtain ⟨q₁, hq₁⟩ := hdescend (le_of_ker_annihilator_ne_bot hdim j hj f s hs hK)
    obtain ⟨f₁, hf₁⟩ := exists_lift R M h24 (q₁.restrictScalars R)
    obtain ⟨y, hy⟩ := hq₁ 1
    obtain ⟨x, hx⟩ := (cutoff R M).mkQ_surjective y
    have hu : IsUnit (f₁ x) := isUnit_of_isUnit_quotient_jacobson R (by
      rw [hf₁, hx]
      exact hy ▸ isUnit_one)
    obtain ⟨w, hw⟩ := hu
    refine ⟨f₁, fun r => ⟨(r * ((w⁻¹ : Rˣ) : R)) • x, ?_⟩⟩
    rw [map_smul, smul_eq_mul, ← hw, mul_assoc, Units.inv_mul, mul_one]

end DartLean.SemilocalFPF
