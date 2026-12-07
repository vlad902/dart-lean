module

public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

public import DartLean.Slop.Excellence.GeomRegularFibre
public import DartLean.Slop.CommutativeAlgebra.RegularityDescent

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct

/-!
# Regularity of `L ⊗[K] T` for a separably generated field extension `L / K`

This module supplies the two ring-theoretic halves of the "transcendence-degree" step of
Stacks Algebra Lemma 10.166.1 ([0381](https://stacks.math.columbia.edu/tag/0381)):

* `isRegularRing_tensor_fractionRing_mvPolynomial` — a purely transcendental base change of a
  regular ring is regular (`K(t₁,…,tₙ) ⊗[K] T` is a localization of `T[t₁,…,tₙ]`);
* `IsRegularRing.of_module_finite_free` — regularity **descends** along a module-finite free
  faithfully flat extension, the global form of
  `DartLean.IsRegularLocalRing.of_module_finite_free`.
-/

/-! ## Purely transcendental base change -/

/-- `K(t₁,…,tₙ) ⊗[K] T` is regular for every regular `K`-algebra `T`: it is a localization of
the polynomial ring `T[t₁,…,tₙ]`, which is regular by
`MvPolynomial.isRegularRing_of_isRegularRing`. -/
theorem isRegularRing_tensor_fractionRing_mvPolynomial (K : Type u) [Field K] (ι : Type u)
    [Finite ι] (T : Type u) [CommRing T] [IsRegularRing T] [Algebra K T] :
    IsRegularRing (FractionRing (MvPolynomial ι K) ⊗[K] T) := by
  have hS : IsRegularRing (MvPolynomial ι K ⊗[K] T) :=
    IsRegularRing.of_ringEquiv (R := MvPolynomial ι T)
      ((MvPolynomial.algebraTensorAlgEquiv K T).toRingEquiv.symm.trans
        (Algebra.TensorProduct.comm K T (MvPolynomial ι K)).toRingEquiv)
  have hloc : IsLocalization
      (Algebra.algebraMapSubmonoid (MvPolynomial ι K ⊗[K] T) (nonZeroDivisors (MvPolynomial ι K)))
      ((MvPolynomial ι K ⊗[K] T) ⊗[MvPolynomial ι K] FractionRing (MvPolynomial ι K)) :=
    IsLocalization.tensor _ _
  have h2 : IsRegularRing
      ((MvPolynomial ι K ⊗[K] T) ⊗[MvPolynomial ι K] FractionRing (MvPolynomial ι K)) :=
    TauCeti.IsRegularRing.of_isLocalization
      (Algebra.algebraMapSubmonoid (MvPolynomial ι K ⊗[K] T) (nonZeroDivisors (MvPolynomial ι K)))
      _
  refine IsRegularRing.of_ringEquiv (R :=
    (MvPolynomial ι K ⊗[K] T) ⊗[MvPolynomial ι K] FractionRing (MvPolynomial ι K)) ?_
  exact ((Algebra.TensorProduct.comm (MvPolynomial ι K) _ _).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange K (MvPolynomial ι K) (MvPolynomial ι K)
      (FractionRing (MvPolynomial ι K)) T).toRingEquiv)

/-! ## Descent of regularity along a module-finite free extension -/

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **Regularity descends along a module-finite free faithfully flat extension.**  This is the
global form of `DartLean.IsRegularLocalRing.of_module_finite_free`: localize at each prime `p`
of `R`, note that `R_p ⊗[R] T` is a localization of `T` (hence regular) and is finite free over
`R_p` (base change of a basis). -/
theorem isNoetherianRing_of_basis (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] {ι : Type*} [Nonempty ι] (b : Module.Basis ι R S) :
    IsNoetherianRing R := by
  have hfree : Module.Free R S := Module.Free.of_basis b
  rcases subsingleton_or_nontrivial R with _ | _
  · infer_instance
  · have : Nontrivial S := nontrivial_of_ne _ _ (b.ne_zero (Classical.arbitrary ι))
    have hff : Module.FaithfullyFlat R S := inferInstance
    have hn : IsNoetherian S (S ⊗[R] R) :=
      isNoetherian_of_linearEquiv (Algebra.TensorProduct.rid R S S).symm.toLinearEquiv
    exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat hn

/-- **Regularity descends along a module-finite free faithfully flat extension.**  This is the
global form of `DartLean.IsRegularLocalRing.of_module_finite_free`: localize at each prime `p`
of `R`, note that `R_p ⊗[R] T` is a localization of `T` (hence regular) and is finite free over
`R_p` (base change of a basis). -/
theorem IsRegularRing.of_basis (R T : Type u) [CommRing R] [Nontrivial R]
    [CommRing T] [Algebra R T] [IsRegularRing T] {ι : Type*} [Finite ι] [Nonempty ι]
    (b : Module.Basis ι R T) : IsRegularRing R := by
  have : Module.Finite R T := Module.Finite.of_basis b
  have : Module.Free R T := Module.Free.of_basis b
  have : IsNoetherianRing R := isNoetherianRing_of_basis R T b
  rw [isRegularRing_iff]
  intro p hp
  have := hp
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid T p.primeCompl)
      (Localization.AtPrime p ⊗[R] T) := IsLocalization.tensorRight _ _
  have hreg : IsRegularRing (Localization.AtPrime p ⊗[R] T) :=
    TauCeti.IsRegularRing.of_isLocalization (Algebra.algebraMapSubmonoid T p.primeCompl) _
  have hfin : Module.Finite (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] T) :=
    inferInstance
  have hfree : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] T) :=
    inferInstance
  have hb := b.baseChange (Localization.AtPrime p)
  have : Nontrivial (Localization.AtPrime p ⊗[R] T) :=
    nontrivial_of_ne _ _ (hb.ne_zero (Classical.arbitrary ι))
  exact IsRegularLocalRing.of_module_finite_free (Localization.AtPrime p)
    (Localization.AtPrime p ⊗[R] T)

/-! ## Base change along a separably generated extension -/

/-- If `L` is finite separable over a purely transcendental extension `M = K(v)` of `K`, then
`L ⊗[K] T` is regular for every regular `K`-algebra `T`. -/
theorem isRegularRing_tensor_of_separatingBasis (K : Type u) [Field K] (M L : Type u) [Field M]
    [Field L] [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    {ι : Type u} [Finite ι] (v : ι → M) (hv : AlgebraicIndependent K v)
    (htop : IntermediateField.adjoin K (Set.range v) = ⊤)
    [Module.Finite M L] [Algebra.IsSeparable M L]
    (T : Type u) [CommRing T] [IsRegularRing T] [Algebra K T] :
    IsRegularRing (L ⊗[K] T) := by
  have e : FractionRing (MvPolynomial ι K) ≃ₐ[K] M :=
    hv.aevalEquivField.trans ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have h0 : IsRegularRing (FractionRing (MvPolynomial ι K) ⊗[K] T) :=
    isRegularRing_tensor_fractionRing_mvPolynomial K ι T
  have h1 : IsRegularRing (M ⊗[K] T) :=
    IsRegularRing.of_ringEquiv (R := FractionRing (MvPolynomial ι K) ⊗[K] T)
      (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := T))).toRingEquiv
  have h2 : IsRegularRing (L ⊗[M] (M ⊗[K] T)) := isRegularRing_tensor_of_finite_separable _
  exact IsRegularRing.of_ringEquiv (R := L ⊗[M] (M ⊗[K] T))
    (Algebra.TensorProduct.cancelBaseChange K M M L T).toRingEquiv

end DartLean
