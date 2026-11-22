module

public import DartLean.Slop.Excellence.GeomRegularFibre
public import DartLean.Slop.Excellence.CompleteNagata
public import DartLean.Slop.RingProperties.P_133.Def
public import Mathlib.RingTheory.Finiteness.Descent

@[expose] public section

universe u

namespace DartLean

open IsLocalRing
open scoped nonZeroDivisors TensorProduct

/-!
# Rees's theorem: an analytically unramified local domain is N-1

**Stacks [032Y](https://stacks.math.columbia.edu/tag/032Y)(4)/(5)** (Algebra, Lemma 10.162.10).

The argument is Stacks' own, with one simplification.  Stacks decomposes the total ring of
fractions `Q(B)` of the reduced Noetherian ring `B = A^∧` as the *product* `∏ᵢ κ(𝔭ᵢ)` over the
minimal primes.  Only the *injection* `Q(B) ↪ ∏ᵢ κ(𝔭ᵢ)` is needed, and that is elementary:
`⋂ᵢ 𝔭ᵢ = nilradical B = 0`.  In fact `Q(B)` never appears below either — the localization
`B ⊗_A K` of `B` at the image of `A ∖ {0}` is already the only overring that occurs, and it maps
to `∏ᵢ κ(𝔭ᵢ)` because a nonzero element of the domain `A` becomes a nonzerodivisor of `B` (`B` is
`A`-flat), hence avoids every minimal prime of `B`.
-/

section Descent

variable {A : Type u} [CommRing A] [IsDomain A]
variable {B : Type u} [CommRing B] [Algebra A B]

omit [IsDomain A] in
/-- Every element of `A⁰` becomes a nonzerodivisor in a flat `A`-algebra. -/
theorem algebraMap_mem_nonZeroDivisors_of_flat [Module.Flat A B] (a : A⁰) :
    algebraMap A B (a : A) ∈ B⁰ := by
  have hreg : IsSMulRegular B (a : A) := Module.Flat.isSMulRegular_of_nonZeroDivisors a.property
  have key : ∀ x : B, algebraMap A B (a : A) * x = 0 → x = 0 := fun x hx =>
    hreg (by simpa [Algebra.smul_def] using hx)
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

variable [IsNoetherianRing B] [IsReduced B] [Module.Flat A B]
variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] in
/-- **Stacks [032Y](https://stacks.math.columbia.edu/tag/032Y)(4), the `B`-side.**  If every
`B ⧸ 𝔭` for `𝔭` a minimal prime of the reduced Noetherian ring `B` is N-1, then the base change
`B ⊗_A A'` of the integral closure `A'` of the domain `A` in a fraction field `K` is a finite
`B`-module. -/
theorem finite_tensor_integralClosure
    (hleaf : ∀ p : Ideal B, p ∈ minimalPrimes B →
      Module.Finite (B ⧸ p) ↥(integralClosure (B ⧸ p) (FractionRing (B ⧸ p)))) :
    Module.Finite B (B ⊗[A] ↥(integralClosure A K)) := by
  classical
  have hfin : Finite ↥(minimalPrimes B) := minimalPrimes.finite_of_isNoetherianRing B
  have hfintype : Fintype ↥(minimalPrimes B) := Fintype.ofFinite _
  set A' : Subalgebra A K := integralClosure A K with hA'
  set T : Submonoid B := Algebra.algebraMapSubmonoid B A⁰ with hT
  -- every element of `T` is a nonzerodivisor of `B`, hence avoids every minimal prime
  have hTnzd : ∀ t ∈ T, t ∈ B⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact algebraMap_mem_nonZeroDivisors_of_flat ⟨a, ha⟩
  have hTp : ∀ p : Ideal B, p ∈ minimalPrimes B → ∀ t ∈ T, t ∉ p := fun p hp t ht hmem =>
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hmem (hTnzd t ht)
  -- the base-change map `B ⊗ A' → B ⊗ K`
  set tmap : (B ⊗[A] ↥A') →ₐ[B] (B ⊗[A] K) :=
    Algebra.TensorProduct.map (AlgHom.id B B) A'.val with htmap
  have htmap_inj : Function.Injective tmap := by
    have heq : ∀ z, tmap z = LinearMap.lTensor B (A'.val.toLinearMap) z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b r => simp [htmap]
      | add x y hx hy => simp [map_add, hx, hy]
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := B) (A'.val.toLinearMap)
      (by exact Subtype.val_injective)
    intro x y hxy
    exact this (by rw [← heq, ← heq, hxy])
  -- for each minimal prime, a ring map `B ⊗ K → Frac(B ⧸ 𝔭)`
  have key : ∀ p : Ideal B, p ∈ minimalPrimes B →
      ∃ θ : (B ⊗[A] K) →+* FractionRing (B ⧸ p),
      (∀ b : B, θ (algebraMap B (B ⊗[A] K) b) = algebraMap B (FractionRing (B ⧸ p)) b) ∧
      (∀ z : B ⊗[A] ↥A', θ (tmap z) ∈
        integralClosure (B ⧸ p) (FractionRing (B ⧸ p))) := by
    intro p hp
    have hpp : p.IsPrime := hp.1.1
    have hunit : ∀ t : T, IsUnit (algebraMap B (FractionRing (B ⧸ p)) (t : B)) := by
      rintro ⟨t, ht⟩
      refine isUnit_iff_ne_zero.mpr ?_
      rw [IsScalarTower.algebraMap_apply B (B ⧸ p) (FractionRing (B ⧸ p)), ne_eq,
        map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ p) (FractionRing (B ⧸ p))),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hTp p hp t ht
    set θ : (B ⊗[A] K) →ₐ[B] FractionRing (B ⧸ p) :=
      { IsLocalization.lift hunit with
        commutes' := fun b => IsLocalization.lift_eq hunit b } with hθ
    refine ⟨θ.toRingHom, fun b => IsLocalization.lift_eq hunit b, fun z => ?_⟩
    have hσ : ∀ r : ↥A', IsIntegral (B ⧸ p) (θ (tmap (1 ⊗ₜ[A] r))) := by
      intro r
      have h1 : IsIntegral A ((1 : B) ⊗ₜ[A] (r : K)) :=
        (r.property : IsIntegral A (r : K)).map (Algebra.TensorProduct.includeRight (R := A) (A := B))
      have h3 : tmap (1 ⊗ₜ[A] r) = (1 : B) ⊗ₜ[A] (r : K) := by simp [htmap]
      rw [h3]
      exact ((h1.tower_top (A := B)).map θ).tower_top
    rw [mem_integralClosure_iff]
    change IsIntegral (B ⧸ p) (θ (tmap z))
    induction z using TensorProduct.inductionOn with
    | tmul b r =>
        have hbr : (b ⊗ₜ[A] r : B ⊗[A] ↥A') =
            (algebraMap B (B ⊗[A] ↥A') b) * (1 ⊗ₜ[A] r) := by
          simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
        rw [hbr, map_mul, map_mul]
        refine IsIntegral.mul ?_ (hσ r)
        rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply B (B ⧸ p)]
        exact isIntegral_algebraMap
    | add x y hx hy => simpa [map_add] using hx.add hy
  choose θ hθmap hθint using key
  -- the product map to `∏ κ(𝔭)`, and its injectivity
  set Θ : (B ⊗[A] K) →+* (∀ p : ↥(minimalPrimes B), FractionRing (B ⧸ (p : Ideal B))) :=
    RingHom.pi (fun p => θ (p : Ideal B) p.property) with hΘ
  have hΘalg : ∀ b : B, Θ (algebraMap B (B ⊗[A] K) b) =
      algebraMap B (∀ p : ↥(minimalPrimes B), FractionRing (B ⧸ (p : Ideal B))) b := by
    intro b
    funext q
    exact hθmap _ q.property b
  have hΘinj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj (M := T) x
    have hb : ∀ q : Ideal B, q ∈ minimalPrimes B → b ∈ q := by
      intro q hq
      have h2 : θ q hq x = 0 := congrFun hx ⟨q, hq⟩
      have h1 : θ q hq x * θ q hq (algebraMap B (B ⊗[A] K) (t : B)) =
          θ q hq (algebraMap B (B ⊗[A] K) b) := by
        rw [← map_mul, hbt]
      rw [h2, zero_mul, hθmap q hq b, IsScalarTower.algebraMap_apply B (B ⧸ q),
        eq_comm, map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ q) (FractionRing (B ⧸ q))),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
    have hb0 : b = 0 := by
      have : b ∈ nilradical B := by
        rw [nilradical_eq_sInf]
        refine Ideal.mem_sInf.mpr fun {q} hq => ?_
        have : q.IsPrime := hq
        obtain ⟨q', hq', hq'q⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q) bot_le
        exact hq'q (hb q' hq')
      simpa [nilradical_eq_zero] using this
    rw [hb0, map_zero] at hbt
    exact (IsLocalization.map_units (M := T) (B ⊗[A] K) t).mul_left_eq_zero.mp hbt
  -- a finitely generated `B`-submodule of `∏ κ(𝔭)` containing the image
  set C : ∀ q : ↥(minimalPrimes B), Submodule B (FractionRing (B ⧸ (q : Ideal B))) := fun q =>
    (Subalgebra.toSubmodule (integralClosure (B ⧸ (q : Ideal B))
      (FractionRing (B ⧸ (q : Ideal B))))).restrictScalars B with hC
  have hsurj : ∀ q : Ideal B, Function.Surjective (algebraMap B (B ⧸ q)) := fun q => by
    rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective
  have hCfg : ∀ q : ↥(minimalPrimes B), (C q).FG := by
    intro q
    obtain ⟨t, ht⟩ := (Module.Finite.iff_fg (N := Subalgebra.toSubmodule
      (integralClosure (B ⧸ (q : Ideal B)) (FractionRing (B ⧸ (q : Ideal B)))))).mp
      (hleaf (q : Ideal B) q.property)
    refine ⟨t, ?_⟩
    rw [hC]
    simp only [← ht]
    exact (Submodule.restrictScalars_span B (B ⧸ (q : Ideal B)) (hsurj _)
      (M := FractionRing (B ⧸ (q : Ideal B))) (↑t : Set (FractionRing (B ⧸ (q : Ideal B))))).symm
  set N : Submodule B (∀ q : ↥(minimalPrimes B), FractionRing (B ⧸ (q : Ideal B))) :=
    ⨆ q, (C q).map (LinearMap.single B _ q) with hN
  have hNfg : N.FG := Submodule.fg_iSup _ fun q => (hCfg q).map _
  have hNmem : ∀ x : (∀ q : ↥(minimalPrimes B), FractionRing (B ⧸ (q : Ideal B))),
      (∀ q, x q ∈ C q) → x ∈ N := by
    intro x hx
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact Submodule.mem_iSup_of_mem q ⟨x q, hx q, rfl⟩
  -- assemble
  set ΘA : (B ⊗[A] K) →ₐ[B] (∀ q : ↥(minimalPrimes B), FractionRing (B ⧸ (q : Ideal B))) :=
    { Θ with commutes' := hΘalg } with hΘA
  set Φ : (B ⊗[A] ↥A') →ₗ[B]
      (∀ q : ↥(minimalPrimes B), FractionRing (B ⧸ (q : Ideal B))) :=
    (ΘA.comp tmap).toLinearMap with hΦ
  have hΦinj : Function.Injective Φ := fun x y hxy => htmap_inj (hΘinj hxy)
  have hΦmem : ∀ z, Φ z ∈ N := by
    intro z
    refine hNmem _ fun q => ?_
    exact hθint (q : Ideal B) q.property z
  have hnoethN : IsNoetherian B ↥N := isNoetherian_of_fg_of_noetherian N hNfg
  have : IsNoetherian B (B ⊗[A] ↥A') :=
    isNoetherian_of_injective (LinearMap.codRestrict N Φ hΦmem)
      (fun x y hxy => hΦinj (congrArg Subtype.val hxy))
  exact Module.IsNoetherian.finite B _

omit [IsDomain A] [Module.Flat A B] in
/-- **Stacks [032Y](https://stacks.math.columbia.edu/tag/032Y)(4)**, descended to `A`.  Faithfully
flat descent of module finiteness along `A → B` turns `finite_tensor_integralClosure` into
finiteness of the integral closure of `A` itself. -/
theorem finite_integralClosure_of_forall_minimalPrimes [Module.FaithfullyFlat A B]
    (hleaf : ∀ p : Ideal B, p ∈ minimalPrimes B →
      Module.Finite (B ⧸ p) ↥(integralClosure (B ⧸ p) (FractionRing (B ⧸ p)))) :
    Module.Finite A ↥(integralClosure A K) := by
  have : Module.Finite B (B ⊗[A] ↥(integralClosure A K)) :=
    finite_tensor_integralClosure K hleaf
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B

end Descent

/-! ### Rees's theorem -/

/-- **Stacks [032Y](https://stacks.math.columbia.edu/tag/032Y)(5)** (Algebra, Lemma 10.162.10(5),
Rees): *a Noetherian local domain whose completion is reduced — i.e. which is analytically
unramified — is N-1.*

The completion `Â` is a Noetherian complete local ring, faithfully flat over `A`; each `Â ⧸ 𝔭` for
`𝔭` a minimal prime is a Noetherian complete local *domain* (Stacks
[0325](https://stacks.math.columbia.edu/tag/0325), `isAdicComplete_quotient`), hence N-2 by Stacks
[032W](https://stacks.math.columbia.edu/tag/032W); `finite_integralClosure_of_forall_minimalPrimes`
does the rest. -/
@[stacks 032Y]
theorem finite_integralClosure_of_isReduced_localCompletion {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] (h : IsReduced (localCompletion A))
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] :
    Module.Finite A ↥(integralClosure A K) := by
  have hff : Module.FaithfullyFlat A (localCompletion A) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine finite_integralClosure_of_forall_minimalPrimes (B := localCompletion A) K ?_
  intro p hp
  have hpp : p.IsPrime := hp.1.1
  have hnt : Nontrivial (localCompletion A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hpp.ne_top
  have hloc : IsLocalRing (localCompletion A ⧸ p) :=
    .of_surjective' _ Ideal.Quotient.mk_surjective
  have hnoeth : IsNoetherianRing (localCompletion A ⧸ p) :=
    isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hdom : IsDomain (localCompletion A ⧸ p) := Ideal.Quotient.isDomain p
  have hcompl : IsAdicComplete (maximalIdeal (localCompletion A ⧸ p)) (localCompletion A ⧸ p) :=
    isAdicComplete_quotient p
  exact (isN2_of_isAdicComplete (localCompletion A ⧸ p)).finite_integralClosure _

end DartLean
