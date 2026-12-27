module

public import DartLean.Slop.CommutativeAlgebra.IntegralDescentMinimalPrimes

@[expose] public section

/-! # The normalization of a Noetherian local domain, via its completion

Let `(A, 𝔪)` be a Noetherian local domain with fraction field `K`, `Â` its `𝔪`-adic completion,
and for each minimal prime `P` of `Â` let `N_P` be the integral closure of the complete local
domain `Â ⧸ P` in its fraction field (finite over `Â ⧸ P`, Stacks 032W).  Since nonzero elements of
`A` are `Â`-regular, `K` embeds into `Frac(Â ⧸ P)` (`toFracQuot`).

* `isIntegral_of_forall_minimalPrimes_localCompletion` — **Mori–Nagata** (Nagata, *Local Rings*
  (33.10)): `y ∈ K` is integral over `A` as soon as its image in every `Frac(Â ⧸ P)` is integral
  over `Â ⧸ P`.
* `finite_quotient_integralClosure_of_isMaximal` — **Nagata (33.10), residue fields**: for every
  maximal ideal `M` of the normalization `A'` of `A`, `A' ⧸ M` is a finite `A`-module; i.e. the
  residue field extension `κ(M) / κ(𝔪)` is finite.  Proof: `M` is the contraction of a maximal
  ideal of some `N_P` (prime avoidance plus Mori–Nagata), and the residue fields of `N_P` are
  finite over `κ(Â) = κ(𝔪)`.
-/

namespace DartLean

universe u

open IsLocalRing
open scoped nonZeroDivisors

/-- A minimal prime is prime. -/
instance isPrime_of_mem_minimalPrimes {R : Type*} [CommRing R] (P : ↥(minimalPrimes R)) :
    (P : Ideal R).IsPrime :=
  P.property.1.1

section Residue

/-- If `A → D ⧸ J` is surjective, `N` is a finite `D`-module killed by `J`, then `N` is a finite
`A`-module. -/
theorem finite_of_finite_of_surjective_quotient {A D N : Type*} [CommRing A] [CommRing D]
    [Algebra A D] [AddCommGroup N] [Module A N] [Module D N] [IsScalarTower A D N]
    (J : Ideal D) (hJ : ∀ j ∈ J, ∀ x : N, j • x = 0)
    (hsurj : ∀ d : D, ∃ a : A, d - algebraMap A D a ∈ J) [Module.Finite D N] :
    Module.Finite A N := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := N)
  refine ⟨⟨s, ?_⟩⟩
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x ∈ Submodule.span D (s : Set N) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span A (s : Set N))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun d y _ hy => ?_) hx
  obtain ⟨a, ha⟩ := hsurj d
  have : d • y = a • y := by
    have h0 := hJ _ ha y
    rw [sub_smul, algebraMap_smul, sub_eq_zero] at h0
    exact h0
  rw [this]
  exact Submodule.smul_mem _ a hy

end Residue

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]

local notation "Â" => localCompletion A

instance : Module.FaithfullyFlat A Â := Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- `A → Â ⧸ P` is injective for a minimal prime `P`. -/
theorem injective_algebraMap_quotient_minimalPrimes (P : Ideal Â) (hP : P ∈ minimalPrimes Â) :
    Function.Injective (algebraMap A (Â ⧸ P)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hreg : algebraMap A Â a ∈ (localCompletion A)⁰ :=
    algebraMap_mem_nonZeroDivisors_of_flat ⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩
  have hmem : algebraMap A Â a ∈ P := by
    rw [IsScalarTower.algebraMap_apply A Â (Â ⧸ P), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    exact ha
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) hmem hreg

variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

/-- The embedding `K ↪ Frac(Â ⧸ P)` for a minimal prime `P` of `Â`. -/
noncomputable def toFracQuot (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â) :
    K →ₐ[A] FractionRing (Â ⧸ P) :=
  IsFractionRing.liftAlgHom (K := K) (g := Algebra.ofId A (FractionRing (Â ⧸ P))) (by
    change Function.Injective (algebraMap A (FractionRing (Â ⧸ P)))
    rw [IsScalarTower.algebraMap_eq A (Â ⧸ P) (FractionRing (Â ⧸ P)), RingHom.coe_comp]
    exact (IsFractionRing.injective _ _).comp (injective_algebraMap_quotient_minimalPrimes P hP))

theorem toFracQuot_algebraMap (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â) (a : A) :
    toFracQuot K P hP (algebraMap A K a) =
      algebraMap (Â ⧸ P) (FractionRing (Â ⧸ P)) (Ideal.Quotient.mk P (algebraMap A Â a)) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A (Â ⧸ P) (FractionRing (Â ⧸ P)),
    IsScalarTower.algebraMap_apply A Â (Â ⧸ P), Ideal.Quotient.algebraMap_eq]

/-- **Mori–Nagata** (the hard inclusion): `y ∈ K` is integral over `A` if its image in every
`Frac(Â ⧸ P)`, `P` a minimal prime of `Â`, is integral over `Â ⧸ P`. -/
theorem isIntegral_of_forall_minimalPrimes_localCompletion (y : K)
    (h : ∀ (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â),
      IsIntegral (Â ⧸ P) (toFracQuot K P hP y)) : IsIntegral A y := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine isIntegral_div_of_forall_minimalPrimes (S := Â) hb0 fun P _ hP => ?_
  have := h P hP
  rwa [map_div₀, toFracQuot_algebraMap, toFracQuot_algebraMap] at this

/-! ### Residue fields of the normalization -/

section ResidueFields

/-- The quotient of `Â` by a prime is local. -/
instance isLocalRing_quotient_localCompletion (P : Ideal Â) [P.IsPrime] : IsLocalRing (Â ⧸ P) :=
  .of_surjective' _ Ideal.Quotient.mk_surjective

/-- The integral closure of `Â ⧸ P` in its fraction field is a finite `Â ⧸ P`-module (Stacks
032W). -/
instance finite_integralClosure_quotient_localCompletion (P : Ideal Â) [P.IsPrime] :
    Module.Finite (Â ⧸ P) (integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))) := by
  have : IsAdicComplete (maximalIdeal (Â ⧸ P)) (Â ⧸ P) := isAdicComplete_quotient P
  exact (isN2_of_isAdicComplete (Â ⧸ P)).finite_integralClosure _

omit [IsDomain A] in
/-- `A → (Â ⧸ P) ⧸ 𝔪` is surjective: every element of `Â ⧸ P` is congruent to an element of `A`
modulo the maximal ideal. -/
theorem exists_sub_mem_maximalIdeal_quotient (P : Ideal Â) [P.IsPrime] (d : Â ⧸ P) :
    ∃ a : A, d - algebraMap A (Â ⧸ P) a ∈ maximalIdeal (Â ⧸ P) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (maximalIdeal A) z)
  refine ⟨a, ?_⟩
  have hz : z - algebraMap A Â a ∈ maximalIdeal Â := by
    have hker : z - algebraMap A Â a ∈
        RingHom.ker (AdicCompletion.evalOneₐ (maximalIdeal A)).toRingHom := by
      rw [RingHom.mem_ker]
      change AdicCompletion.evalOneₐ (maximalIdeal A) (z - algebraMap A Â a) = 0
      rw [map_sub, AlgHom.commutes, ← ha]
      exact sub_eq_zero.mpr rfl
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ (maximalIdeal A).fg_of_isNoetherianRing] at hker
    exact (Ideal.map_le_iff_le_comap.mpr (show maximalIdeal A ≤
      (maximalIdeal Â).comap (algebraMap A Â) from fun x hx => map_nonunit (algebraMap A Â) x hx))
      hker
  rw [IsScalarTower.algebraMap_apply A Â (Â ⧸ P), Ideal.Quotient.algebraMap_eq, ← map_sub]
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  exact map_nonunit (Ideal.Quotient.mk P) _ hz

variable {K}

/-- The restriction of `toFracQuot` to the normalizations. -/
noncomputable def toNormQuot (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â) :
    integralClosure A K →ₐ[A] integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P)) where
  toFun y := ⟨toFracQuot K P hP y,
    IsIntegral.tower_top (R := A) (A := Â ⧸ P) (y.property.map (toFracQuot K P hP))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  commutes' a := Subtype.ext (by
    simp only [Subalgebra.coe_algebraMap, AlgHom.commutes])

theorem coe_toNormQuot (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â)
    (y : integralClosure A K) : (toNormQuot P hP y : FractionRing (Â ⧸ P)) =
      toFracQuot K P hP (y : K) := rfl

/-- **Every maximal ideal of the normalization `A'` is the contraction of a maximal ideal of some
`N_P`.**  Otherwise prime avoidance gives `y ∈ M` whose image in every `N_P` is a unit; then
`y⁻¹ ∈ K` lies in every `N_P`, hence in `A'` by Mori–Nagata, so `y` is a unit of `A'`. -/
theorem exists_eq_comap_toNormQuot (M : Ideal (integralClosure A K)) [hM : M.IsMaximal] :
    ∃ (P : Ideal Â) (_ : P.IsPrime) (hP : P ∈ minimalPrimes Â)
      (n : Ideal (integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P)))), n.IsMaximal ∧
      M = n.comap (toNormQuot P hP).toRingHom := by
  classical
  by_contra hcon
  push Not at hcon
  let N : ↥(minimalPrimes Â) → Type u := fun P =>
    ↥(integralClosure (Â ⧸ (P : Ideal Â)) (FractionRing (Â ⧸ (P : Ideal Â))))
  let ι := Σ P : ↥(minimalPrimes Â), MaximalSpectrum (N P)
  have : Finite ↥(minimalPrimes Â) := (minimalPrimes.finite_of_isNoetherianRing Â).to_subtype
  have : ∀ P : ↥(minimalPrimes Â), Finite (MaximalSpectrum (N P)) := fun P =>
    finite_maximalSpectrum (Â ⧸ (P : Ideal Â)) (N P)
  have : Finite ι := inferInstance
  have := Fintype.ofFinite ι
  let f : ι → Ideal (integralClosure A K) :=
    fun i => i.2.asIdeal.comap (toNormQuot i.1.val i.1.property).toRingHom
  have hfprime : ∀ i, (f i).IsPrime := fun i => Ideal.comap_isPrime _ _
  have hnot : ∀ i, ¬ M ≤ f i := fun i hle =>
    hcon i.1.val inferInstance i.1.property i.2.asIdeal i.2.isMaximal
      (hM.eq_of_le (hfprime i).ne_top hle)
  -- a minimal prime exists
  obtain ⟨P₀, hP₀, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal Â) ≤ maximalIdeal Â)
  -- an element of `M` outside every `f i`
  have hy : ∃ y ∈ M, ∀ i, y ∉ f i := by
    by_cases hι : Nonempty ι
    · obtain ⟨a⟩ := hι
      have := (Ideal.subset_union_prime (s := Finset.univ) (f := f) a a
        (fun i _ _ _ => hfprime i) (I := M)).not.mpr (by simpa using hnot)
      rw [Set.not_subset] at this
      obtain ⟨y, hyM, hy⟩ := this
      exact ⟨y, hyM, fun i hi => hy (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ i)) hi)⟩
    · exact ⟨0, M.zero_mem, fun i => (hι ⟨i⟩).elim⟩
  obtain ⟨y, hyM, hyf⟩ := hy
  -- its images are units
  have hunit : ∀ P : ↥(minimalPrimes Â), IsUnit (toNormQuot (K := K) P.val P.property y) := by
    intro P
    by_contra hu
    obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal (Ideal.span {toNormQuot (K := K) P.val P.property y})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    exact hyf ⟨P, ⟨n, hn⟩⟩ (hle (Ideal.mem_span_singleton_self _))
  have hy0 : (y : K) ≠ 0 := by
    intro h0
    have h0' : y = 0 := Subtype.ext h0
    have : P₀.IsPrime := hP₀.1.1
    have hu : IsUnit (toNormQuot (K := K) P₀ hP₀ y) := hunit ⟨P₀, hP₀⟩
    rw [h0', map_zero, isUnit_zero_iff] at hu
    have h := congrArg Subtype.val hu
    simp at h
  -- `y⁻¹` is integral over `A`
  have hint : IsIntegral A (y : K)⁻¹ := by
    refine isIntegral_of_forall_minimalPrimes_localCompletion K _ fun P _ hP => ?_
    obtain ⟨u, hu⟩ := hunit ⟨P, hP⟩
    have hinv : (toFracQuot K P hP (y : K))⁻¹ =
        (((u⁻¹ : Units _) : integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))) :
          FractionRing (Â ⧸ P)) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← coe_toNormQuot, ← hu, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    rw [map_inv₀, hinv]
    exact ((u⁻¹ : Units _) : integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))).property
  have hone : y * ⟨(y : K)⁻¹, hint⟩ = 1 := Subtype.ext (by
    rw [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ hy0)
  exact hM.ne_top (M.eq_top_of_isUnit_mem hyM (IsUnit.of_mul_eq_one _ hone))

/-- **Nagata, *Local Rings* (33.10), residue fields.**  For a maximal ideal `M` of the
normalization `A'` of a Noetherian local domain `A`, `A' ⧸ M` is a finite `A`-module. -/
theorem finite_quotient_integralClosure_of_isMaximal (M : Ideal (integralClosure A K))
    [M.IsMaximal] : Module.Finite A (integralClosure A K ⧸ M) := by
  obtain ⟨P, _, hP, n, hn, rfl⟩ := exists_eq_comap_toNormQuot M
  let N := integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))
  have hmax : (n.comap (algebraMap (Â ⧸ P) N)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (fun x => Algebra.IsIntegral.isIntegral x) n
  have hmeq : n.comap (algebraMap (Â ⧸ P) N) = maximalIdeal (Â ⧸ P) :=
    IsLocalRing.eq_maximalIdeal hmax
  have hfinD : Module.Finite (Â ⧸ P) (N ⧸ n) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (Â ⧸ P) n).toLinearMap
      Ideal.Quotient.mk_surjective
  have hNfin : Module.Finite A (N ⧸ n) := by
    refine finite_of_finite_of_surjective_quotient (maximalIdeal (Â ⧸ P)) (fun j hj x => ?_)
      (exists_sub_mem_maximalIdeal_quotient P)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk n (j • t) = 0
    rw [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem]
    refine n.mul_mem_right _ ?_
    rw [← hmeq] at hj
    exact hj
  let φ := Ideal.quotientMapₐ n (toNormQuot (K := K) P hP) le_rfl
  have hinj : Function.Injective φ := Ideal.quotientMap_injective
  exact Module.Finite.of_injective φ.toLinearMap (by exact hinj)

end ResidueFields

end DartLean
