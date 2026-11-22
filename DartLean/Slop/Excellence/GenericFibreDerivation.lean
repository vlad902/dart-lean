module

public import DartLean.Slop.CommutativeAlgebra.DerivationExtension
public import DartLean.Slop.CommutativeAlgebra.PDescentFamily
public import DartLean.Slop.CommutativeAlgebra.FiniteSubalgebra
public import DartLean.Slop.Completion.CompletionQuotient
public import DartLean.Slop.RingProperties.P_133.Def

@[expose] public section

universe u

namespace DartLean

open scoped TensorProduct nonZeroDivisors

-- Force the canonical `ℤ`-algebra structure everywhere, so that the `Derivation ℤ _ _`
-- produced by one construction in this file is accepted by the next.
attribute [local instance 2000] Ring.toIntAlgebra

/-! # The derivation input to Stacks 07PR

The inductive step of Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) needs, for a
Noetherian domain `A` of characteristic `p` over which Stacks 07PH holds
(`HasDerivationDetectingNonPow`, e.g. `A = k⟦x₁,…,x_n⟧[y₁,…,y_m]`), a prime `𝔭 ⊆ A`, `E` a model
of `A_𝔭`, `K = Frac E` and
`M / K` finite, a derivation of `T = M ⊗_E E^∧` sending a given `f ∈ M` (not a `p`-th power in
`M`) to a **unit**.  This is exactly the composite of Stacks 07PH (existence of the derivation
downstairs) with the two halves of Stacks 07PE (extension through localizations and through the
completion).

Stacks phrases the intermediate identification via 07N9 (`A_𝔭^∧ ⊗_A B = ∏_𝔯 B_𝔯^∧`).  The route
taken here avoids the product decomposition entirely: writing `S = B ⊗_A E` for the semilocal
`E`-algebra obtained from a finite `A`-subalgebra `B ⊆ M` with `Frac B = M`, one has
`E^∧ ⊗_E S = S^∧` (the `𝔪_E S`-adic completion, `AdicCompletionBase.tensorEquiv`, Stacks 00MA(3))
and hence `M ⊗_E E^∧ = S^∧ ⊗_S M`, a *localization of a completion of a localization of `B`*.
So a single chain `B ⇝ S ⇝ S^∧ ⇝ S^∧ ⊗_S M` of 07PE extensions carries the derivation all the
way up.
-/


/-! ## The core: transporting a derivation from `S` to `M ⊗_E E^∧` -/

/-- **The core 07PE bookkeeping.**  Let `E` be a Noetherian local ring, `S` a finite `E`-algebra
and `M` a localization of `S`.  Then `M ⊗_E E^∧` is a localization of the `𝔪_E S`-adic completion
of `S`, so a derivation of `S` extends to it; and an element of `S` whose derivative becomes a
unit in `M` has a derivative which is a unit in `M ⊗_E E^∧`. -/
theorem exists_derivation_isUnit_tensor_localCompletion_core
    (E : Type u) [CommRing E] [IsLocalRing E] [IsNoetherianRing E]
    (S : Type u) [CommRing S] [Algebra E S] [Module.Finite E S] (V : Submonoid S)
    (M : Type u) [CommRing M] [Algebra S M] [Algebra E M] [IsScalarTower E S M]
    [IsLocalization V M]
    (D₁ : Derivation ℤ S S) (s₀ : S) (hunit : IsUnit (algebraMap S M (D₁ s₀))) :
    ∃ Dt : Derivation ℤ (M ⊗[E] localCompletion E) (M ⊗[E] localCompletion E),
      IsUnit (Dt (algebraMap M (M ⊗[E] localCompletion E) (algebraMap S M s₀))) := by
  classical
  -- `Ŝ = S^∧` and the identification `S ⊗_E E^∧ = Ŝ` (Stacks 00MA(3))
  have e₁ : (S ⊗[E] localCompletion E) ≃ₐ[S]
      AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S :=
    AlgEquiv.ofRingEquiv
      (f := ((Algebra.TensorProduct.comm E S (localCompletion E)).trans
        (AdicCompletionBase.tensorEquiv (IsLocalRing.maximalIdeal E) S)).toRingEquiv)
      (fun s ↦ by
        change AdicCompletionBase.tensorEquiv (IsLocalRing.maximalIdeal E) S
          ((Algebra.TensorProduct.comm E S (localCompletion E))
            (algebraMap S (S ⊗[E] localCompletion E) s)) = _
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.comm_tmul,
          AdicCompletionBase.tensorEquiv_tmul, map_one, one_mul]
        rfl)
  -- `Ŝ ⊗_S M = M ⊗_E E^∧`
  have Φ : (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) ⊗[S] M ≃ₐ[S]
      M ⊗[E] localCompletion E :=
    (Algebra.TensorProduct.comm S _ M).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := M)) e₁.symm).trans
        (Algebra.TensorProduct.cancelBaseChange E S S M (localCompletion E)))
  -- the chain of 07PE extensions
  refine ⟨derivCongr Φ.toRingEquiv
    (derivLocalization (derivAdicCompletion D₁ ((IsLocalRing.maximalIdeal E).map (algebraMap E S)))
      (Algebra.algebraMapSubmonoid
        (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) V)
      ((AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) ⊗[S] M)), ?_⟩
  -- `Φ` is an `S`-algebra map, so it matches the two maps out of `S`
  have key : ∀ s : S,
      Φ.toRingEquiv (algebraMap (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S)
          ((AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) ⊗[S] M)
          (algebraMap S (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) s))
        = algebraMap M (M ⊗[E] localCompletion E) (algebraMap S M s) := by
    intro s
    change Φ _ = _
    rw [← IsScalarTower.algebraMap_apply S
      (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) _, Φ.commutes,
      IsScalarTower.algebraMap_apply S M (M ⊗[E] localCompletion E)]
  have hstep : ∀ s : S,
      derivCongr Φ.toRingEquiv
          (derivLocalization
            (derivAdicCompletion D₁ ((IsLocalRing.maximalIdeal E).map (algebraMap E S)))
            (Algebra.algebraMapSubmonoid
              (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) V)
            ((AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) ⊗[S] M))
          (algebraMap M (M ⊗[E] localCompletion E) (algebraMap S M s)) =
        algebraMap M (M ⊗[E] localCompletion E) (algebraMap S M (D₁ s)) := by
    intro s
    rw [← key s, derivCongr_apply_apply, ← key (D₁ s)]
    congr 1
    rw [derivLocalization_algebraMap, derivAdicCompletion_algebraMap]
  rw [hstep]
  exact hunit.map (algebraMap M (M ⊗[E] localCompletion E))

/-! ## From a finite subalgebra of `M` to the generic fibre -/

/-- **The derivation input to Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR)**, given a
finite subalgebra.  `B` is module-finite over `A` with fraction field `M`; `E` is a
model of `A_𝔭`.  If `f₀ ∈ B` is not a `p`-th power in `M`, then `M ⊗_E E^∧` carries a derivation
sending (the image of) `f₀` to a unit. -/
theorem exists_derivation_isUnit_of_finite_subalgebra
    (A : Type u) [CommRing A] [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (hA : HasDerivationDetectingNonPow A p)
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (E : Type u) [CommRing E] [IsLocalRing E] [IsNoetherianRing E]
    [Algebra A E] [IsLocalization 𝔭.primeCompl E]
    (M : Type u) [Field M] [Algebra E M] [CharP M p]
    [Algebra A M] [IsScalarTower A E M]
    (hEM : Function.Injective (algebraMap E M))
    (B : Type u) [CommRing B]
    [Algebra A B] [Module.Finite A B]
    [Algebra B M] [IsScalarTower A B M] [IsFractionRing B M]
    (f₀ : B) (hpow : ∀ u : M, u ^ p ≠ algebraMap B M f₀) :
    ∃ Dt : Derivation ℤ (M ⊗[E] localCompletion E) (M ⊗[E] localCompletion E),
      IsUnit (Dt (algebraMap M (M ⊗[E] localCompletion E) (algebraMap B M f₀))) := by
  classical
  have : IsDomain A := NoZeroDivisors.to_isDomain _
  have hBM : Function.Injective (algebraMap B M) := IsFractionRing.injective B M
  have : IsDomain B := Function.Injective.isDomain (algebraMap B M) hBM
  have hAE : Function.Injective (algebraMap A E) :=
    IsLocalization.injective E 𝔭.primeCompl_le_nonZeroDivisors
  have hAM : Function.Injective (algebraMap A M) := by
    rw [IsScalarTower.algebraMap_eq A E M]
    exact hEM.comp hAE
  have hAB : Function.Injective (algebraMap A B) := by
    intro x y hxy
    exact hAM (by
      rw [IsScalarTower.algebraMap_apply A B M,
        IsScalarTower.algebraMap_apply A B M, hxy])
  -- Stacks 07PH: a derivation of `B` not killing `f₀`
  obtain ⟨Dv, hDv⟩ := hA B hAB M f₀ hpow
  -- `S = B ⊗_A E`, a finite `E`-algebra with `Frac S = M`
  have hunitS : ∀ w : 𝔭.primeCompl,
      IsUnit (algebraMap A
        (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl))
        (w : A)) := by
    intro w
    have hmem : algebraMap A B (w : A) ∈
        Algebra.algebraMapSubmonoid B 𝔭.primeCompl :=
      ⟨(w : A), w.property, rfl⟩
    rw [IsScalarTower.algebraMap_apply A B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl))]
    exact IsLocalization.map_units _ ⟨_, hmem⟩
  let : Algebra E (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) :=
    (IsLocalization.lift (M := 𝔭.primeCompl)
      (g := algebraMap A
        (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl))) hunitS).toAlgebra
  have : IsScalarTower A E
      (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hunitS).symm
  have : Module.Finite E (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) :=
    Module.Finite.of_isLocalization A B 𝔭.primeCompl
  have hunitM : ∀ w : Algebra.algebraMapSubmonoid B 𝔭.primeCompl,
      IsUnit (algebraMap B M (w : B)) := by
    rintro ⟨-, a, ha, rfl⟩
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ 𝔭.zero_mem)
    refine ha0 (hAM ?_)
    rw [map_zero, ← h0, IsScalarTower.algebraMap_apply A B M]
  let : Algebra (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) M :=
    (IsLocalization.lift (M := Algebra.algebraMapSubmonoid B 𝔭.primeCompl)
      (g := algebraMap B M) hunitM).toAlgebra
  have : IsScalarTower B (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) M :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hunitM).symm
  have : IsFractionRing (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) M :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Algebra.algebraMapSubmonoid B 𝔭.primeCompl) _ M
  have : IsScalarTower E (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) M := by
    refine IsScalarTower.of_algebraMap_eq' (IsLocalization.ringHom_ext 𝔭.primeCompl ?_)
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq A E
        (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)),
      ← IsScalarTower.algebraMap_eq A E M,
      IsScalarTower.algebraMap_eq A B
        (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)), ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq B
        (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) M,
      ← IsScalarTower.algebraMap_eq A B M]
  -- apply the core lemma
  have hcore := exists_derivation_isUnit_tensor_localCompletion_core E
    (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl))
    (nonZeroDivisors (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl))) M
    (derivLocalization Dv (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)))
    (algebraMap B (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) f₀) ?_
  · rwa [← IsScalarTower.algebraMap_apply B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) M] at hcore
  · rw [derivLocalization_algebraMap, ← IsScalarTower.algebraMap_apply B
      (Localization (Algebra.algebraMapSubmonoid B 𝔭.primeCompl)) M]
    exact isUnit_iff_ne_zero.2 fun h0 ↦ hDv (hBM (by rw [h0, map_zero]))

/-! ## The generic fibre form -/

/-- **The derivation input to Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR).**

Let `A` be a Noetherian domain of characteristic `p` satisfying Stacks 07PH
(`HasDerivationDetectingNonPow`), let `𝔭 ⊆ A` be prime, `E` a model of `A_𝔭`,
`K = Frac E` and `M / K` a finite extension.  If `f ∈ M` is integral over `A` and is not a `p`-th
power in `M`, then the generic formal fibre `T = M ⊗_E E^∧` carries a derivation sending `f` to a
unit of `T`. -/
theorem exists_derivation_isUnit_tensor_localCompletion
    (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (hA : HasDerivationDetectingNonPow A p)
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (E : Type u) [CommRing E] [IsLocalRing E] [Algebra A E]
    [IsLocalization 𝔭.primeCompl E]
    (K : Type u) [Field K] [Algebra E K] [IsFractionRing E K]
    [Algebra A K] [IsScalarTower A E K]
    (M : Type u) [Field M] [Algebra E M] [Algebra K M] [IsScalarTower E K M]
    [Algebra A M] [IsScalarTower A E M]
    [Module.Finite K M]
    (f : M) (hint : IsIntegral A f) (hpow : ∀ u : M, u ^ p ≠ f) :
    ∃ Dt : Derivation ℤ (M ⊗[E] localCompletion E) (M ⊗[E] localCompletion E),
      IsUnit (Dt (algebraMap M (M ⊗[E] localCompletion E) f)) := by
  classical
  have : IsDomain A := NoZeroDivisors.to_isDomain _
  have hAE : Function.Injective (algebraMap A E) :=
    IsLocalization.injective E 𝔭.primeCompl_le_nonZeroDivisors
  have : IsDomain E :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := 𝔭.primeCompl) E
      𝔭.primeCompl_le_nonZeroDivisors
  have hEM : Function.Injective (algebraMap E M) := by
    rw [IsScalarTower.algebraMap_eq E K M]
    exact (algebraMap K M).injective.comp (IsFractionRing.injective E K)
  have hAM : Function.Injective (algebraMap A M) := by
    rw [IsScalarTower.algebraMap_eq A E M]
    exact hEM.comp hAE
  have hAK : IsFractionRing A K := by
    have h1 : IsLocalization ((nonZeroDivisors E).comap
        (algebraMap A E)) K :=
      IsLocalization.localization_localization_isLocalization_of_has_all_units
        𝔭.primeCompl (nonZeroDivisors E) K (fun x hx ↦
          mem_nonZeroDivisors_of_ne_zero (fun hxz ↦ by simp [hxz] at hx))
    have h2 : (nonZeroDivisors E).comap (algebraMap A E) =
        nonZeroDivisors A := by
      ext b
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, ne_eq,
        map_eq_zero_iff _ hAE]
    rwa [h2] at h1
  have : IsScalarTower A K M := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [IsScalarTower.algebraMap_eq A E K, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq E K M,
      ← IsScalarTower.algebraMap_eq A E M]
  have : CharP M p := charP_of_injective_ringHom hAM p
  have : IsNoetherianRing E := IsLocalization.isNoetherianRing 𝔭.primeCompl E inferInstance
  obtain ⟨B, hBfin, hBfrac, hfB⟩ :=
    exists_finite_subalgebra_isFractionRing (A := A) K (M := M) f hint
  have := hBfin
  have := hBfrac
  exact exists_derivation_isUnit_of_finite_subalgebra A p hA 𝔭 E M hEM ↥B (⟨f, hfB⟩ : ↥B) hpow

end DartLean
