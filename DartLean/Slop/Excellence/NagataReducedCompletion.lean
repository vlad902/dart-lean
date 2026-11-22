module

public import DartLean.Slop.Excellence.NagataAnalyticallyUnramified

@[expose] public section

/-! # A reduced local Nagata ring is analytically unramified

Stacks [0331](https://stacks.math.columbia.edu/tag/0331) (`isReduced_localCompletion_of_isNagata`)
handles a Noetherian local Nagata *domain*.  Here it is extended to reduced rings
(`isReduced_localCompletion_of_isNagata_of_isReduced`): `R ↪ ∏_{𝔭 minimal} R ⧸ 𝔭`, the completion is
flat, and `R^ ⊗_R R ⧸ 𝔭 ≅ R^ ⧸ 𝔭 R^ ≅ (R ⧸ 𝔭)^` (`localQuotientAdicCompletionEquiv`), which is
reduced by 0331 since `R ⧸ 𝔭` is a local Nagata domain.  Compare Nagata, *Local Rings* (1962),
(36.4), which proves the result for pseudo-geometric reduced local rings.
-/

namespace DartLean

universe u

open IsLocalRing
open scoped TensorProduct

/-- A flat algebra `S` over a reduced Noetherian ring `R` is reduced as soon as every
`S ⊗_R R ⧸ 𝔭`, `𝔭` a minimal prime, is reduced. -/
theorem isReduced_of_flat_of_isReduced_tensor_quotient_minimalPrimes {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]
    (h : ∀ p : Ideal R, p ∈ minimalPrimes R → IsReduced (S ⊗[R] (R ⧸ p))) :
    IsReduced S := by
  classical
  have : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  let K : minimalPrimes R → Type u := fun p ↦ R ⧸ (p : Ideal R)
  let f : R →ₐ[R] ∀ p, K p := AlgHom.pi fun p ↦ Algebra.ofId R (K p)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∀ p : minimalPrimes R, x ∈ (p : Ideal R) := by
      intro p
      have h1 : algebraMap R (K p) x = 0 := by simpa [f, Algebra.ofId] using congrFun hx p
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have : x ∈ nilradical R := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.mpr fun p hp ↦ hx' ⟨p, hp⟩
    simpa [nilradical_eq_zero R] using this
  have : ∀ p : minimalPrimes R, IsReduced (S ⊗[R] K p) := fun p ↦ h (p : Ideal R) p.property
  have : IsReduced (S ⊗[R] ∀ p, K p) :=
    isReduced_of_injective
      (Algebra.TensorProduct.piRight R R S K).toRingEquiv.toRingHom
      (Algebra.TensorProduct.piRight R R S K).injective
  have hcomp : ∀ x : S,
      (Algebra.TensorProduct.includeLeftRingHom x : S ⊗[R] ∀ p, K p) =
        LinearMap.lTensor S f.toLinearMap ((TensorProduct.rid R S).symm x) := by
    intro x
    simp [Algebra.TensorProduct.includeLeftRingHom]
  have hlt : Function.Injective (LinearMap.lTensor S f.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  refine isReduced_of_injective
    (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] ∀ p, K p) ?_
  intro a b hab
  rw [hcomp, hcomp] at hab
  exact (TensorProduct.rid R S).symm.injective (hlt hab)

/-- **A reduced Noetherian local Nagata ring is analytically unramified** (Stacks 0331 extended
from domains to reduced rings). -/
theorem isReduced_localCompletion_of_isNagata_of_isReduced {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsReduced A] (h : IsNagata A) :
    IsReduced (localCompletion A) := by
  refine isReduced_of_flat_of_isReduced_tensor_quotient_minimalPrimes (R := A) (localCompletion A)
    fun p hp ↦ ?_
  have hpp : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have : IsLocalRing (A ⧸ p) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have : IsNoetherianRing (A ⧸ p) :=
    isNoetherianRing_of_surjective A _ (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hq : IsReduced (localCompletion (A ⧸ p)) :=
    isReduced_localCompletion_of_isNagata (h.quotient p)
  let e1 := localQuotientAdicCompletionEquiv p
  have : IsReduced (localCompletion A ⧸ p.map (algebraMap A (localCompletion A))) :=
    isReduced_of_injective e1.toRingHom e1.injective
  let e2 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (localCompletion A) p
  exact isReduced_of_injective e2.symm.toRingEquiv.toRingHom e2.symm.injective

/-- A commutative ring that is Noetherian and universally Japanese (`P_139`'s predicate) is Nagata
in the sense of `IsNagata` (every `R ⧸ 𝔭` is N-2). -/
theorem isNagata_of_universallyJapanese {R : Type u} [CommRing R] [IsNoetherianRing R]
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A) : IsNagata R :=
  ⟨inferInstance, fun p _ ↦ IsN2.of_isJapanese (h (R ⧸ p) inferInstance inferInstance)⟩

end DartLean
