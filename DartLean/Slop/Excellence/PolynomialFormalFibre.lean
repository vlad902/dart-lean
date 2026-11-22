module

public import DartLean.Slop.CommutativeAlgebra.TensorBaseRegular

@[expose] public section

namespace DartLean

universe u

open scoped TensorProduct nonZeroDivisors
open Polynomial

attribute [local instance] Polynomial.algebra

-- Force the canonical `ℤ`-algebra structure everywhere, so that the `Derivation ℤ _ _`
-- produced by one construction in this file is accepted by the next.
attribute [local instance 2000] Ring.toIntAlgebra


/-! # Stacks 15.51.9 ([07PU]): the char-`p`, `𝔯 ≠ (0)` formal fibre of `A[x]_𝔮`

Let `A` be a Noetherian **regular** domain of characteristic `p` over which Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH) holds (`HasDerivationDetectingNonPow`), let
`K = Frac A`, and let `𝔮 ⊆ A[x]` be a prime.  The main results are

* `DartLean.isRegularRing_tensorBase_polynomial` — the fibre of `A → A[x]_𝔮^∧` over `(0)` is
  **geometrically regular** over `K`, i.e. `L ⊗_A A[x]_𝔮^∧` is regular for every finite `L / K`;
* `DartLean.isRegularRing_tensor_polynomial_fibre` (and its `⊗_E` form
  `isRegularRing_tensorE_polynomial_fibre`) — **Stacks 15.51.9**: `A[x]_𝔮^∧ ⊗_{A[x]} L` is regular
  for every `A[x]`-algebra field `L` finite over `K`, i.e. `A[x]_𝔮^∧ ⊗_{A[x]} κ(𝔯)` is
  geometrically regular over `κ(𝔯)` for every prime `𝔯 ⊆ A[x]` lying over `(0) ⊆ A` with
  `𝔯 ≠ (0)`.

**Where this differs from Stacks.**  Stacks proves the first bullet by invoking Proposition
15.50.2 ([07PM]): a local homomorphism of Noetherian complete local rings is regular iff it is
formally smooth in the adic topology, applied to the formally smooth `A → A[x]_𝔮^∧`.  Mathlib has
no formal smoothness in the adic topology and none of Stacks §15.40–15.41, and Stacks itself
remarks that "the arguments of the proof of that proposition simplify significantly in this
particular case".  They do: in the only case Proposition 15.51.10 needs, `A` is a *power series
ring*, hence **regular**, and then

* the base case `L = K` is free — `K ⊗_A A[x]_𝔮^∧` is a localization of the regular local ring
  `A[x]_𝔮^∧`; and
* each purely inseparable degree-`p` step is the Jacobian criterion
  [07PG](https://stacks.math.columbia.edu/tag/07PG), with the derivation produced by 07PH + 07PE
  exactly as in Stacks 15.51.5 ([07PR]).

So the whole of 15.50.2 is bypassed.  The general-base half of the induction is
`DartLean.isRegularRing_tensorBase` (`DartLean/Slop/CommutativeAlgebra/TensorBaseRegular.lean`); this file supplies the
derivation input over a polynomial base and assembles 15.51.9.

The passage from "`L ⊗_A A[x]_𝔮^∧` is regular" to "`A[x]_𝔮^∧ ⊗_{A[x]} L` is regular" is Stacks'
own move: `𝔯 K[x] = (x - f)`, so the fibre is the hypersurface `x = f`, cut out by the single
element `1 ⊗ x - f ⊗ 1`, and `d/dx` sends that element to `1`.  The general form of the
identification `M ⊗_S N = (M ⊗_R N) ⧸ (1 ⊗ x - x ⊗ 1)` for `S = R[x]` is
`DartLean.quotTensorRelEquiv`.
-/

section Finite

/-- `B[X]` is module-finite over `A[X]` as soon as `B` is module-finite over `A`, because
`B[X] = A[X] ⊗_A B`. -/
theorem Module.Finite.polynomial (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] : Module.Finite A[X] B[X] := by
  have h : Module.Finite A[X] (A[X] ⊗[A] B) := Module.Finite.base_change A A[X] B
  exact Module.Finite.equiv (Algebra.IsPushout.equiv A A[X] B B[X]).toLinearEquiv

end Finite

/-! ## The 07PE core, with the full compatibility statement -/

/-- **The core 07PE bookkeeping, remembering the whole derivation.**  This is
`DartLean.exists_derivation_isUnit_tensor_localCompletion_core` with the conclusion strengthened
from "some element becomes a unit" to "the derivation restricts to `D₁` on `S`", which is what the
polynomial case needs (there the interesting element is `X`, and one also has to know that the
derivation *kills* the coefficient ring). -/
theorem exists_derivation_tensor_localCompletion_core
    (E : Type u) [CommRing E] [IsLocalRing E] [IsNoetherianRing E]
    (S : Type u) [CommRing S] [Algebra E S] [Module.Finite E S] (V : Submonoid S)
    (N : Type u) [CommRing N] [Algebra S N] [Algebra E N] [IsScalarTower E S N]
    [IsLocalization V N]
    (D₁ : Derivation ℤ S S) :
    ∃ Dt : Derivation ℤ (N ⊗[E] localCompletion E) (N ⊗[E] localCompletion E),
      ∀ s : S, Dt (algebraMap N (N ⊗[E] localCompletion E) (algebraMap S N s)) =
        algebraMap N (N ⊗[E] localCompletion E) (algebraMap S N (D₁ s)) := by
  classical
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
  have Φ : (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) ⊗[S] N ≃ₐ[S]
      N ⊗[E] localCompletion E :=
    (Algebra.TensorProduct.comm S _ N).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := N)) e₁.symm).trans
        (Algebra.TensorProduct.cancelBaseChange E S S N (localCompletion E)))
  refine ⟨derivCongr Φ.toRingEquiv
    (derivLocalization (derivAdicCompletion D₁ ((IsLocalRing.maximalIdeal E).map (algebraMap E S)))
      (Algebra.algebraMapSubmonoid
        (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) V)
      ((AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) ⊗[S] N)), ?_⟩
  have key : ∀ s : S,
      Φ.toRingEquiv (algebraMap
          (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S)
          ((AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) ⊗[S] N)
          (algebraMap S (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) s))
        = algebraMap N (N ⊗[E] localCompletion E) (algebraMap S N s) := by
    intro s
    change Φ _ = _
    rw [← IsScalarTower.algebraMap_apply S
      (AdicCompletion ((IsLocalRing.maximalIdeal E).map (algebraMap E S)) S) _, Φ.commutes,
      IsScalarTower.algebraMap_apply S N (N ⊗[E] localCompletion E)]
  intro s
  rw [← key s, derivCongr_apply_apply, ← key (D₁ s)]
  congr 1
  rw [derivLocalization_algebraMap, derivAdicCompletion_algebraMap]

/-! ## The polynomial base -/

section PolyDerivation

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (A : Type u) [CommRing A]
  (𝔮 : Ideal A[X]) [𝔮.IsPrime]
  (E : Type u) [CommRing E] [IsLocalRing E] [IsNoetherianRing E] [Algebra A[X] E]
    [IsLocalization 𝔮.primeCompl E] [Algebra A E] [IsScalarTower A A[X] E]
  (B : Type u) [CommRing B] [Algebra A B] [Module.Finite A B]
  (M : Type u) [CommRing M] [Algebra A M] [Algebra B M] [IsScalarTower A B M]
  [IsLocalization (nonZeroDivisors B) M]

/-- The canonical ring map `B[X] → M ⊗_A A[x]_𝔮^∧`: on constants it is `B → M`, and `X` goes to
the image of `X ∈ A[x]`. -/
noncomputable def polyToFibre : B[X] →+* M ⊗[A] localCompletion E :=
  Polynomial.eval₂RingHom
    ((algebraMap M (M ⊗[A] localCompletion E)).comp (algebraMap B M))
    ((1 : M) ⊗ₜ[A] algebraMap A[X] (localCompletion E) X)

omit [IsNoetherianRing E] [IsScalarTower A A[X] E] [Algebra A B] [Module.Finite A B] [IsScalarTower A B M] [IsLocalization B⁰ M] in
@[simp]
theorem polyToFibre_C (b : B) :
    polyToFibre A E B M (Polynomial.C b) =
      algebraMap M (M ⊗[A] localCompletion E) (algebraMap B M b) := by
  simp [polyToFibre]

omit [IsNoetherianRing E] [IsScalarTower A A[X] E] [Algebra A B] [Module.Finite A B] [IsScalarTower A B M] [IsLocalization B⁰ M] in
@[simp]
theorem polyToFibre_X :
    polyToFibre A E B M (X : B[X]) =
      (1 : M) ⊗ₜ[A] algebraMap A[X] (localCompletion E) X := by
  simp [polyToFibre]

section Setup

/-- The map `S = E ⊗_{A[x]} B[x] → N = E ⊗_{A[x]} M[x]`. -/
noncomputable instance algebraSN : Algebra (E ⊗[A[X]] B[X]) (E ⊗[A[X]] M[X]) :=
  (Algebra.TensorProduct.map (AlgHom.id A[X] E)
    (IsScalarTower.toAlgHom A[X] B[X] M[X])).toRingHom.toAlgebra

omit [IsLocalRing E] [IsNoetherianRing E] [Algebra A E] [IsScalarTower A A[X] E] [Module.Finite A B] [IsLocalization B⁰ M] in
theorem algebraMap_SN (x : E ⊗[A[X]] B[X]) :
    algebraMap (E ⊗[A[X]] B[X]) (E ⊗[A[X]] M[X]) x =
      Algebra.TensorProduct.map (AlgHom.id A[X] E)
        (IsScalarTower.toAlgHom A[X] B[X] M[X]) x := rfl

instance : IsScalarTower E (E ⊗[A[X]] B[X]) (E ⊗[A[X]] M[X]) :=
  IsScalarTower.of_algebraMap_eq (R := E) (S := E ⊗[A[X]] B[X]) (A := E ⊗[A[X]] M[X])
    fun e ↦ by
      rw [algebraMap_SN]
      simp [Algebra.TensorProduct.algebraMap_apply]

theorem isLocalization_polynomial_fractionRing :
    IsLocalization (Algebra.algebraMapSubmonoid B[X] (nonZeroDivisors B)) M[X] :=
  (Algebra.isLocalization_iff_isPushout (R := B) (nonZeroDivisors B) M
    (T := B[X]) (B := M[X])).mpr inferInstance

omit [IsLocalRing E] [IsNoetherianRing E] [Algebra A E] [IsScalarTower A A[X] E] [Module.Finite A B] in
theorem isLocalization_SN :
    IsLocalization ((Algebra.algebraMapSubmonoid B[X] (nonZeroDivisors B)).map
        (Algebra.TensorProduct.includeRight (R := A[X]) (A := E) (B := B[X])))
      (E ⊗[A[X]] M[X]) := by
  have := isLocalization_polynomial_fractionRing B M
  refine IsLocalization.tensorProduct_tensorProduct_right A[X] E
    (Algebra.algebraMapSubmonoid B[X] (nonZeroDivisors B)) M[X] ?_
  ext b
  · simp [algebraMap_SN]
  · rfl

/-- `(E ⊗_{A[x]} M[x]) ⊗_E A[x]_𝔮^∧ = M ⊗_A A[x]_𝔮^∧`. -/
noncomputable def fibreEquiv :
    (E ⊗[A[X]] M[X]) ⊗[E] localCompletion E ≃+* M ⊗[A] localCompletion E :=
  (Algebra.TensorProduct.comm E (E ⊗[A[X]] M[X]) (localCompletion E)).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange A[X] E E (localCompletion E) M[X]).toRingEquiv.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := A[X]) (A₁ := localCompletion E))
          (Algebra.IsPushout.equiv A A[X] M M[X]).symm).toRingEquiv.trans
        ((Algebra.TensorProduct.cancelBaseChange A A[X] A[X]
            (localCompletion E) M).toRingEquiv.trans
          (Algebra.TensorProduct.comm A (localCompletion E) M).toRingEquiv)))

/-- The map `B[x] → S → N → N ⊗_E Ê`. -/
noncomputable def toNCompl : B[X] →+* (E ⊗[A[X]] M[X]) ⊗[E] localCompletion E :=
  RingHom.comp (Algebra.TensorProduct.includeLeftRingHom (R := E) (A := E ⊗[A[X]] M[X])
      (B := localCompletion E))
    ((algebraMap (E ⊗[A[X]] B[X]) (E ⊗[A[X]] M[X])).comp
      (algebraMap B[X] (E ⊗[A[X]] B[X])))

omit [IsNoetherianRing E] [Module.Finite A B] [IsLocalization B⁰ M] in
/-- The composite `B[x] → S → N → N ⊗_E Ê ≃ M ⊗_A Ê` is `polyToFibre`. -/
theorem fibreEquiv_comp (b : B[X]) :
    fibreEquiv A E M (toNCompl A E B M b) = polyToFibre A E B M b := by
  have hC : ∀ b : B, fibreEquiv A E M (toNCompl A E B M (C b)) = polyToFibre A E B M (C b) := by
    intro b
    suffices h : (Algebra.TensorProduct.comm A (localCompletion E) M)
        ((Algebra.TensorProduct.cancelBaseChange A A[X] A[X] (localCompletion E) M)
          (1 ⊗ₜ[A[X]] (Algebra.IsPushout.equiv A A[X] M M[X]).symm (C ((algebraMap B M) b)))) =
        (algebraMap B M) b ⊗ₜ[A] 1 by
      simpa [toNCompl, fibreEquiv, algebraMap_SN, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.map_tmul] using h
    rw [show (C ((algebraMap B M) b) : M[X]) = algebraMap M M[X] ((algebraMap B M) b) from rfl,
      Algebra.IsPushout.equiv_symm_algebraMap_right]
    simp
  have hX : fibreEquiv A E M (toNCompl A E B M X) = polyToFibre A E B M X := by
    suffices h : (Algebra.TensorProduct.comm A (localCompletion E) M)
        ((Algebra.TensorProduct.cancelBaseChange A A[X] A[X] (localCompletion E) M)
          (1 ⊗ₜ[A[X]] (Algebra.IsPushout.equiv A A[X] M M[X]).symm (X : M[X]))) =
        1 ⊗ₜ[A] (algebraMap A[X] (localCompletion E)) X by
      simpa [toNCompl, fibreEquiv, algebraMap_SN, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.map_tmul] using h
    rw [show (X : M[X]) = algebraMap A[X] M[X] X from by simp,
      Algebra.IsPushout.equiv_symm_algebraMap_left]
    simp [Algebra.smul_def]
  induction b using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, hC, hX]

end Setup

include 𝔮 in
/-- **Extending a derivation of `B[x]` to `M ⊗_A A[x]_𝔮^∧`** (Stacks
[07PE](https://stacks.math.columbia.edu/tag/07PE), in the form the polynomial case of
15.51.9 needs).

`B` is a module-finite `A`-algebra with total fraction ring `M`, and `E` is a model of `A[x]_𝔮`.
Any derivation `D₀` of `B[x]` extends to a derivation of `M ⊗_A A[x]_𝔮^∧` compatibly with the
canonical map `polyToFibre : B[x] → M ⊗_A A[x]_𝔮^∧`.

The route: `S = E ⊗_{A[x]} B[x]` is the localization of `B[x]` at the image of `A[x] ∖ 𝔮`, a
module-finite `E`-algebra; `N = E ⊗_{A[x]} M[x]` is a further localization of `S`; and
`N ⊗_E E^∧ = M ⊗_A E^∧` (`fibreEquiv`).  So a single chain of 07PE extensions —
localization, completion, localization — carries `D₀` all the way up. -/
theorem exists_derivation_polyToFibre (D₀ : Derivation ℤ B[X] B[X]) :
    ∃ Dt : Derivation ℤ (M ⊗[A] localCompletion E) (M ⊗[A] localCompletion E),
      ∀ b : B[X], Dt (polyToFibre A E B M b) = polyToFibre A E B M (D₀ b) := by
  have hfin : Module.Finite A[X] B[X] := Module.Finite.polynomial A B
  have : Module.Finite E (E ⊗[A[X]] B[X]) := Module.Finite.base_change A[X] E B[X]
  have := isLocalization_SN A E B M
  set D₁ : Derivation ℤ (E ⊗[A[X]] B[X]) (E ⊗[A[X]] B[X]) :=
    derivLocalization D₀ (Algebra.algebraMapSubmonoid B[X] 𝔮.primeCompl)
      (E ⊗[A[X]] B[X]) with hD₁
  obtain ⟨Dt₀, hDt₀⟩ := exists_derivation_tensor_localCompletion_core E (E ⊗[A[X]] B[X])
    ((Algebra.algebraMapSubmonoid B[X] (nonZeroDivisors B)).map
      (Algebra.TensorProduct.includeRight (R := A[X]) (A := E) (B := B[X])))
    (E ⊗[A[X]] M[X]) D₁
  refine ⟨derivCongr (fibreEquiv (A := A) (E := E) (M := M)) Dt₀, fun b ↦ ?_⟩
  have hκ := fibreEquiv_comp A E B M b
  have hκ' := fibreEquiv_comp A E B M (D₀ b)
  rw [← hκ, ← hκ', derivCongr_apply_apply]
  have h1 : Dt₀ (toNCompl A E B M b) = toNCompl A E B M (D₀ b) := by
    have := hDt₀ (algebraMap B[X] (E ⊗[A[X]] B[X]) b)
    have e : D₁ (algebraMap B[X] (E ⊗[A[X]] B[X]) b) =
        algebraMap B[X] (E ⊗[A[X]] B[X]) (D₀ b) := by
      rw [hD₁, derivLocalization_algebraMap]
    rw [e] at this
    simpa [toNCompl, Algebra.TensorProduct.algebraMap_apply] using this
  rw [h1]

end PolyDerivation

/-! ## The derivation input for the polynomial base -/

section HasTensorDeriv

variable (A : Type u) [CommRing A] [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (𝔮 : Ideal A[X]) [𝔮.IsPrime]
  (E : Type u) [CommRing E] [IsLocalRing E] [IsNoetherianRing E] [Algebra A[X] E]
    [IsLocalization 𝔮.primeCompl E] [Algebra A E] [IsScalarTower A A[X] E]
  (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

omit [Fact (Nat.Prime p)] in
include 𝔮 in
/-- **Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) + [07PE](https://stacks.math.columbia.edu/tag/07PE)
for the ring `A[x]_𝔮^∧`.**  If `A` satisfies 07PH, then `M ⊗_A A[x]_𝔮^∧` carries, for every
`f ∈ M` integral over `A` and not a `p`-th power, a derivation sending `f` to a unit. -/
theorem hasTensorDerivation_polynomial (hA : HasDerivationDetectingNonPow A p) :
    HasTensorDerivation A p K (localCompletion E) := by
  intro M _ _ _ _ _ f hint hpow
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hAM : Function.Injective (algebraMap A M) := by
    rw [IsScalarTower.algebraMap_eq A K M]
    exact (algebraMap K M).injective.comp hAK
  have : CharP M p := charP_of_injective_ringHom hAM p
  obtain ⟨B, hBfin, hBfrac, hfB⟩ :=
    exists_finite_subalgebra_isFractionRing (A := A) K (M := M) f hint
  have := hBfin
  have := hBfrac
  have hBM : Function.Injective (algebraMap ↥B M) := IsFractionRing.injective ↥B M
  have : IsDomain ↥B := Function.Injective.isDomain (algebraMap ↥B M) hBM
  have hAB : Function.Injective (algebraMap A ↥B) := by
    intro x y hxy
    refine hAM ?_
    rw [IsScalarTower.algebraMap_apply A ↥B M, IsScalarTower.algebraMap_apply A ↥B M, hxy]
  set f₀ : ↥B := ⟨f, hfB⟩ with hf₀
  have hf₀M : algebraMap ↥B M f₀ = f := rfl
  obtain ⟨Dv, hDv⟩ := hA ↥B hAB M f₀ (by rw [hf₀M]; exact hpow)
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : Derivation ℤ (↥B)[X] (↥B)[X],
      ∀ b : ↥B, D₀ (Polynomial.C b) = Polynomial.C (Dv b) :=
    ⟨Dv.polyLift, fun b ↦ Derivation.polyLift_C Dv b⟩
  obtain ⟨Dt, hDt⟩ := exists_derivation_polyToFibre A 𝔮 E ↥B M D₀
  refine ⟨Dt, ?_⟩
  have h := hDt (Polynomial.C f₀)
  rw [polyToFibre_C, hf₀M, hD₀, polyToFibre_C] at h
  rw [h]
  refine IsUnit.map _ (isUnit_iff_ne_zero.2 fun h0 ↦ hDv ?_)
  exact hBM (by rw [h0, map_zero])

end HasTensorDeriv

/-! ## Geometric regularity of `A[x]_𝔮^∧` over `K = Frac A` -/

section Regular

variable (A : Type u) [CommRing A] [IsDomain A] [IsRegularRing A]
  (p : ℕ) [Fact p.Prime] [CharP A p]
  (𝔮 : Ideal A[X]) [𝔮.IsPrime]
  (E : Type u) [CommRing E] [IsLocalRing E] [Algebra A[X] E] [IsLocalization 𝔮.primeCompl E]
    [Algebra A E] [IsScalarTower A A[X] E]
  (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] [Algebra A E] [IsScalarTower A A[X] E] in
include 𝔮 in
/-- For `A` a regular Noetherian ring, `A[x]_𝔮^∧` is a regular local ring: `A[x]` is regular
(Algebra 10.163.10, in Mathlib), hence so is `A[x]_𝔮`, hence so is its completion (Stacks
[07NY](https://stacks.math.columbia.edu/tag/07NY)). -/
theorem isRegularLocalRing_localCompletion_polynomial :
    IsRegularLocalRing (localCompletion E) := by
  have : IsRegularLocalRing (Localization.AtPrime 𝔮) :=
    IsRegularRing.isRegularLocalRing_localization 𝔮
  have : IsRegularLocalRing E :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv 𝔮.primeCompl (Localization.AtPrime 𝔮) E).toRingEquiv
  exact isRegularLocalRing_localCompletion E

omit [IsDomain A] [IsScalarTower A A[X] E] in
include 𝔮 in
/-- The generic fibre `K ⊗_A A[x]_𝔮^∧` is a localization of the regular local ring `A[x]_𝔮^∧`,
hence regular. -/
theorem isRegularRing_tensorFractionRing_localCompletion :
    IsRegularRing (K ⊗[A] localCompletion E) := by
  have := isRegularLocalRing_localCompletion_polynomial A 𝔮 E
  have : IsRegularRing (localCompletion E) := isRegularRing_of_isRegularLocalRing _
  have : IsRegularRing (localCompletion E ⊗[A] K) :=
    TauCeti.IsRegularRing.of_isLocalization
      (Algebra.algebraMapSubmonoid (localCompletion E) (nonZeroDivisors A))
      (localCompletion E ⊗[A] K)
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.comm A (localCompletion E) K).toRingEquiv

include 𝔮 in
/-- **The engine of Stacks [07PU](https://stacks.math.columbia.edu/tag/07PU).**

Let `A` be a regular Noetherian domain of characteristic `p` satisfying Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH) (e.g. `A = k⟦x₁,…,x_n⟧`), let `K = Frac A`, and
let `𝔮 ⊆ A[x]` be a prime.  Then the fibre of `A → A[x]_𝔮^∧` over `(0)` is **geometrically
regular** over `K`: `L ⊗_A A[x]_𝔮^∧` is regular for every finite extension `L / K`.

This is what Stacks obtains from Proposition 15.50.2 ([07PM]) — regular ⟺ formally smooth in the
adic topology — applied to the formally smooth map `A → A[x]_𝔮^∧`.  Here it is obtained instead by
the derivation argument of 15.51.5: the base case `L = K` is a localization of the *regular* ring
`A[x]_𝔮^∧`, and each purely inseparable degree-`p` step is handled by the Jacobian criterion
[07PG] with a derivation supplied by `hasTensorDerivation_polynomial`.  This is exactly the
simplification Stacks alludes to when it says "the arguments of the proof of that proposition
simplify significantly in this particular case" — and it works because in the case 15.51.10 (step
6) actually needs, `A` is a power series ring, hence regular. -/
theorem isRegularRing_tensorBase_polynomial (hA : HasDerivationDetectingNonPow A p)
    (L : Type u) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [Module.Finite K L] :
    IsRegularRing (L ⊗[A] localCompletion E) := by
  have : IsNoetherianRing E := IsLocalization.isNoetherianRing 𝔮.primeCompl E inferInstance
  have : IsRegularRing (K ⊗[A] localCompletion E) :=
    isRegularRing_tensorFractionRing_localCompletion A 𝔮 E K
  exact isRegularRing_tensorBase A p K (localCompletion E)
    (hasTensorDerivation_polynomial A p 𝔮 E K hA) L

end Regular


/-! ## Base change along `R → S` as a hypersurface in the base change along `R` -/

section QuotTensor

variable (R : Type u) [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  (M : Type u) [CommRing M] [Algebra R M] [Algebra S M] [IsScalarTower R S M]
  (N : Type u) [CommRing N] [Algebra R N] [Algebra S N] [IsScalarTower R S N]

/-- The element `1 ⊗ x - x ⊗ 1` of `M ⊗_R N`, for `x : S` and `M`, `N` two `S`-algebras. -/
noncomputable def tensorRel (x : S) : M ⊗[R] N :=
  (1 : M) ⊗ₜ[R] algebraMap S N x - algebraMap M (M ⊗[R] N) (algebraMap S M x)

/-- **If `S` is generated over `R` by a single element `x`, then `M ⊗_S N` is the quotient of
`M ⊗_R N` by the single relation `1 ⊗ x = x ⊗ 1`.**

The hypothesis `hx` says exactly that two ring maps out of `S` agreeing on (the image of) `R` and
at `x` are equal — for `S = R[x]` it is `Polynomial.ringHom_ext`. -/
noncomputable def quotTensorRelEquiv (x : S)
    (hx : ∀ (T : Type u) [CommRing T] (f g : S →+* T),
      f.comp (algebraMap R S) = g.comp (algebraMap R S) → f x = g x → f = g) :
    ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x}) ≃+* (M ⊗[S] N) := by
  classical
  have hAlgL : ∀ s : S,
      algebraMap S ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x}) s =
        algebraMap M ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x}) (algebraMap S M s) :=
    fun s ↦ IsScalarTower.algebraMap_apply S M _ s
  have hmkL : ∀ m : M,
      algebraMap M ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x}) m =
        Ideal.Quotient.mk (Ideal.span {tensorRel R M N x}) (algebraMap M (M ⊗[R] N) m) :=
    fun _ ↦ rfl
  have hzero : Ideal.Quotient.mk (Ideal.span {tensorRel R M N x}) (tensorRel R M N x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  -- the map `N → (M ⊗_R N) ⧸ (rel)` is an `S`-algebra map
  have hAlgE : ((Ideal.Quotient.mk (Ideal.span {tensorRel R M N x})).comp
      ((Algebra.TensorProduct.includeRight (R := R) (A := M) (B := N)).toRingHom)).comp
        (algebraMap S N) =
      algebraMap S ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x}) := by
    refine hx _ _ _ ?_ ?_
    · ext r
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      rw [hAlgL, hmkL]
      congr 1
      rw [← IsScalarTower.algebraMap_apply R S N, ← IsScalarTower.algebraMap_apply R S M,
        ← Algebra.TensorProduct.algebraMap_apply' (R := R) (A := M) (B := N) r,
        ← IsScalarTower.algebraMap_apply R M (M ⊗[R] N)]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      rw [hAlgL, hmkL, ← sub_eq_zero, ← map_sub]
      exact hzero
  set fL : M →ₐ[S] ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x}) :=
    { __ := algebraMap M ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x})
      commutes' := fun s ↦ (hAlgL s).symm } with hfLdef
  set fE : N →ₐ[S] ((M ⊗[R] N) ⧸ Ideal.span {tensorRel R M N x}) :=
    { __ := (Ideal.Quotient.mk (Ideal.span {tensorRel R M N x})).comp
        ((Algebra.TensorProduct.includeRight (R := R) (A := M) (B := N)).toRingHom)
      commutes' := fun s ↦ congrFun (congrArg (fun f : S →+* _ ↦ (f : S → _)) hAlgE) s }
    with hfEdef
  set ψ := Algebra.TensorProduct.lift fL fE (fun _ _ ↦ Commute.all _ _) with hψdef
  have hψtmul : ∀ (m : M) (n : N), ψ (m ⊗ₜ[S] n) =
      Ideal.Quotient.mk (Ideal.span {tensorRel R M N x}) (m ⊗ₜ[R] n) := by
    intro m n
    rw [hψdef, Algebra.TensorProduct.lift_tmul, hfLdef, hfEdef]
    change (algebraMap M _ m) * (Ideal.Quotient.mk _ ((1 : M) ⊗ₜ[R] n)) = _
    rw [hmkL, ← map_mul]
    congr 1
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
    simp
  set Θ : (M ⊗[R] N) →ₐ[R] (M ⊗[S] N) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := S) (S := S) (A := M) (B := N)).restrictScalars R)
      ((Algebra.TensorProduct.includeRight (R := S) (A := M) (B := N)).restrictScalars R)
      (fun _ _ ↦ Commute.all _ _) with hΘdef
  have hΘtmul : ∀ (m : M) (n : N), Θ (m ⊗ₜ[R] n) = m ⊗ₜ[S] n := by
    intro m n
    rw [hΘdef, Algebra.TensorProduct.lift_tmul]
    change (Algebra.TensorProduct.includeLeft m) * (Algebra.TensorProduct.includeRight n) = _
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hker : Ideal.span {tensorRel R M N x} ≤ RingHom.ker (Θ : (M ⊗[R] N) →+* (M ⊗[S] N)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change Θ (tensorRel R M N x) = 0
    rw [tensorRel, map_sub,
      show algebraMap M (M ⊗[R] N) (algebraMap S M x) =
        (algebraMap S M x) ⊗ₜ[R] (1 : N) from Algebra.TensorProduct.algebraMap_apply _,
      hΘtmul, hΘtmul, sub_eq_zero,
      ← Algebra.TensorProduct.algebraMap_apply' (R := S) (A := M) (B := N) x]
    exact (Algebra.TensorProduct.algebraMap_apply x).symm
  set φ := Ideal.Quotient.lift (Ideal.span {tensorRel R M N x})
    (Θ : (M ⊗[R] N) →+* (M ⊗[S] N)) hker with hφdef
  have hφmk : ∀ t : M ⊗[R] N, φ (Ideal.Quotient.mk _ t) = Θ t := fun _ ↦ rfl
  refine RingEquiv.ofRingHom φ (ψ : _ →+* _) ?_ ?_
  · refine RingHom.ext fun y ↦ ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    induction y with
    | tmul m n =>
        change φ (ψ (m ⊗ₜ[S] n)) = _
        rw [hψtmul, hφmk, hΘtmul]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · refine RingHom.ext fun z ↦ ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction t with
    | tmul m n =>
        change ψ (φ (Ideal.Quotient.mk _ (m ⊗ₜ[R] n))) = _
        rw [hφmk, hΘtmul, hψtmul]
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

end QuotTensor

/-! ## Stacks 15.51.9 ([07PU]) for a regular base: the fibre over a prime lying over `(0)` -/

section Assembly

/-- Two ring maps out of `A[x]` agreeing on `A` and at `x` are equal. -/
theorem polynomial_ringHom_ext_algebraMap (A : Type u) [CommRing A] :
    ∀ (T : Type u) [CommRing T] (f g : A[X] →+* T),
      f.comp (algebraMap A A[X]) = g.comp (algebraMap A A[X]) → f X = g X → f = g := by
  intro T _ f g h₁ h₂
  refine Polynomial.ringHom_ext (fun a ↦ ?_) h₂
  have h := congrFun (congrArg (fun h : A →+* T ↦ (h : A → T)) h₁) a
  simpa using h

section General

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  (𝔮 : Ideal A[X]) [𝔮.IsPrime]
  (E : Type u) [CommRing E] [IsLocalRing E] [Algebra A[X] E] [IsLocalization 𝔮.primeCompl E]
    [Algebra A E] [IsScalarTower A A[X] E]
  (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
  (L : Type u) [Field L] [Algebra A[X] L] [Algebra A L] [IsScalarTower A A[X] L]
    [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]

omit [IsDomain A] [IsNoetherianRing A] in
theorem isScalarTower_localCompletion : IsScalarTower A A[X] (localCompletion E) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
      IsScalarTower.algebraMap_apply A A[X] E]

include 𝔮 K in
/-- **The hypersurface step of Stacks [07PU](https://stacks.math.columbia.edu/tag/07PU)**, with
the regularity of `L ⊗_A A[x]_𝔮^∧` taken as a hypothesis.

`𝔯 = ker(A[x] → L)` lies over `(0) ⊆ A`, so `𝔯 K[x] = (x - f)` for some `f ∈ L`, the fibre
`A[x]_𝔮^∧ ⊗_{A[x]} L` is the hypersurface `1 ⊗ x - f ⊗ 1 = 0` inside `L ⊗_A A[x]_𝔮^∧`, and
`d/dx` sends its equation to `1`, so Stacks [07PF] applies.

Which characteristic one is in enters *only* through `hreg`; see
`isRegularRing_tensor_polynomial_fibre` (characteristic `p`, via the derivation argument of
15.51.5) and `isRegularRing_tensor_polynomial_fibre_of_separable` (characteristic zero, where
`L / K` is separable and `K ⊗_A A[x]_𝔮^∧` is a localization of the regular ring
`A[x]_𝔮^∧`). -/
theorem isRegularRing_tensor_polynomial_fibre_of_regular
    (hreg : IsRegularRing (L ⊗[A] localCompletion E)) :
    IsRegularRing (L ⊗[A[X]] localCompletion E) := by
  classical
  have : IsScalarTower A A[X] (localCompletion E) := isScalarTower_localCompletion A E
  have : IsNoetherianRing E := IsLocalization.isNoetherianRing 𝔮.primeCompl E inferInstance
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp hAK
  -- a finite `A`-subalgebra of `L` with fraction field `L`
  obtain ⟨B, hBfin, hBfrac, -⟩ :=
    exists_finite_subalgebra_isFractionRing (A := A) K (M := L) 0 isIntegral_zero
  have := hBfin
  have := hBfrac
  have hBL : Function.Injective (algebraMap ↥B L) := IsFractionRing.injective ↥B L
  -- the derivation `d/dx` of `B[x]`
  obtain ⟨D₀, hD₀X, hD₀C⟩ : ∃ D₀ : Derivation ℤ (↥B)[X] (↥B)[X],
      D₀ X = 1 ∧ ∀ b : ↥B, D₀ (Polynomial.C b) = 0 :=
    ⟨(Polynomial.derivative' (R := ↥B)).restrictScalars ℤ, by simp [Polynomial.derivative'],
      fun b ↦ by simp [Polynomial.derivative']⟩
  obtain ⟨Dt, hDt⟩ := exists_derivation_polyToFibre A 𝔮 E ↥B L D₀
  -- `Dt` sends `x` to `1` and kills `L`
  have hX : Dt ((1 : L) ⊗ₜ[A] algebraMap A[X] (localCompletion E) X) = 1 := by
    have h := hDt (X : (↥B)[X])
    rw [polyToFibre_X, hD₀X, map_one] at h
    exact h
  have hC : ∀ b : ↥B, Dt (algebraMap L (L ⊗[A] localCompletion E) (algebraMap ↥B L b)) = 0 := by
    intro b
    have h := hDt (Polynomial.C b)
    rw [polyToFibre_C, hD₀C b, map_zero] at h
    exact h
  have hL : ∀ l : L, Dt (algebraMap L (L ⊗[A] localCompletion E) l) = 0 := by
    intro l
    obtain ⟨⟨b, b'⟩, hbb⟩ := IsLocalization.surj (nonZeroDivisors ↥B) l
    have hb'0 : algebraMap ↥B L (b' : ↥B) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero b'.property (hBL (by rw [h0, map_zero]))
    have hu : IsUnit (algebraMap L (L ⊗[A] localCompletion E) (algebraMap ↥B L (b' : ↥B))) :=
      (isUnit_iff_ne_zero.2 hb'0).map _
    have hmul : algebraMap L (L ⊗[A] localCompletion E) l *
        algebraMap L (L ⊗[A] localCompletion E) (algebraMap ↥B L (b' : ↥B)) =
        algebraMap L (L ⊗[A] localCompletion E) (algebraMap ↥B L b) := by
      rw [← map_mul]
      exact congrArg _ hbb
    have hd := congrArg Dt hmul
    rw [Derivation.leibniz, hC b, hC (b' : ↥B), smul_zero, zero_add, smul_eq_mul] at hd
    obtain ⟨v, hv⟩ := hu
    have : Dt (algebraMap L (L ⊗[A] localCompletion E) l) =
        (v⁻¹ : (L ⊗[A] localCompletion E)ˣ) *
          (algebraMap L (L ⊗[A] localCompletion E) (algebraMap ↥B L (b' : ↥B)) *
            Dt (algebraMap L (L ⊗[A] localCompletion E) l)) := by
      rw [← hv, ← mul_assoc]
      simp
    rw [this, hd, mul_zero]
  -- the equation of the fibre
  have hrel : Dt (tensorRel A L (localCompletion E) (X : A[X])) = 1 := by
    rw [tensorRel, map_sub, hX, hL, sub_zero]
  have hquot : IsRegularRing ((L ⊗[A] localCompletion E) ⧸
      Ideal.span {tensorRel A L (localCompletion E) (X : A[X])}) :=
    isRegularRing_quotient_span_singleton_of_derivation Dt _ (by rw [hrel]; simp)
  exact IsRegularRing.of_ringEquiv
    (quotTensorRelEquiv A L (localCompletion E) (X : A[X]) (polynomial_ringHom_ext_algebraMap A))

include 𝔮 K in
/-- The `⊗_E` form of `isRegularRing_tensor_polynomial_fibre_of_regular`. -/
theorem isRegularRing_tensorE_polynomial_fibre_of_regular [Algebra E L] [IsScalarTower A[X] E L]
    (hreg : IsRegularRing (L ⊗[A] localCompletion E)) :
    IsRegularRing (L ⊗[E] localCompletion E) := by
  have hreg' : IsRegularRing (L ⊗[A[X]] localCompletion E) :=
    isRegularRing_tensor_polynomial_fibre_of_regular A 𝔮 E K L hreg
  exact IsRegularRing.of_ringEquiv (R := L ⊗[A[X]] localCompletion E)
    (tensorLocalizationEquiv A[X] 𝔮.primeCompl E (localCompletion E) L).symm.toRingEquiv

include 𝔮 K in
/-- **The characteristic-zero case of Stacks [07PU](https://stacks.math.columbia.edu/tag/07PU).**
If `L / K` is separable — automatic in characteristic zero — then `L ⊗_A A[x]_𝔮^∧` is regular as
soon as `A[x]_𝔮^∧` is, because `K ⊗_A A[x]_𝔮^∧` is a localization of `A[x]_𝔮^∧`. -/
theorem isRegularRing_tensorE_polynomial_fibre_of_separable [Algebra E L] [IsScalarTower A[X] E L]
    [Algebra.IsSeparable K L] [IsRegularRing (localCompletion E)] :
    IsRegularRing (L ⊗[E] localCompletion E) := by
  have : IsScalarTower A A[X] (localCompletion E) := isScalarTower_localCompletion A E
  have h1 : IsRegularRing (localCompletion E ⊗[A] K) :=
    TauCeti.IsRegularRing.of_isLocalization
      (Algebra.algebraMapSubmonoid (localCompletion E) (nonZeroDivisors A))
      (localCompletion E ⊗[A] K)
  have h2 : IsRegularRing (K ⊗[A] localCompletion E) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm A (localCompletion E) K).toRingEquiv
  have h3 := isRegularRing_tensor_of_finite_separable (K := K) (L := L) (K ⊗[A] localCompletion E)
  have hreg : IsRegularRing (L ⊗[A] localCompletion E) :=
    IsRegularRing.of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange A K K L (localCompletion E)).toRingEquiv
  exact isRegularRing_tensorE_polynomial_fibre_of_regular A 𝔮 E K L hreg

end General

variable (A : Type u) [CommRing A] [IsDomain A] [IsRegularRing A]
  (p : ℕ) [Fact p.Prime] [CharP A p]
  (𝔮 : Ideal A[X]) [𝔮.IsPrime]
  (E : Type u) [CommRing E] [IsLocalRing E] [Algebra A[X] E] [IsLocalization 𝔮.primeCompl E]
    [Algebra A E] [IsScalarTower A A[X] E]
  (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
  (L : Type u) [Field L] [Algebra A[X] L] [Algebra A L] [IsScalarTower A A[X] L]
    [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]

include 𝔮 K in
/-- **Stacks [07PU](https://stacks.math.columbia.edu/tag/07PU) (Lemma 15.51.9) for a regular
base.**

Let `A` be a regular Noetherian domain of characteristic `p` satisfying Stacks
[07PH](https://stacks.math.columbia.edu/tag/07PH) — for instance `A = k⟦x₁,…,x_n⟧`, which is the
only case Stacks' Proposition 15.51.10 needs — with fraction field `K`, and let `𝔮 ⊆ A[x]` be a
prime.  Let `L` be an `A[x]`-algebra which is a field **finite over `K`**; equivalently, `L` is a
finite extension of the residue field `κ(𝔯)` of a prime `𝔯 = ker(A[x] → L)` which lies over
`(0) ⊆ A` and is *nonzero*.  Then `A[x]_𝔮^∧ ⊗_{A[x]} L` is regular.

Quantifying `L` over all finite extensions of `κ(𝔯)` says exactly that
`A[x]_𝔮^∧ ⊗_{A[x]} κ(𝔯)` is **geometrically regular** over `κ(𝔯)`, which is Stacks 15.51.9.

The proof is Stacks' — `𝔯 K[x] = (x - f)`, so the fibre is the hypersurface `x = f` inside
`L ⊗_A A[x]_𝔮^∧`, and `d/dx` sends its equation to `1` — with the one substantive change that the
regularity of `L ⊗_A A[x]_𝔮^∧` is obtained from `isRegularRing_tensorBase_polynomial` (the
derivation argument of 15.51.5) rather than from Proposition 15.50.2 ([07PM], regular ⟺ formally
smooth in the adic topology), which is not available. -/
@[stacks 07PU]
theorem isRegularRing_tensor_polynomial_fibre (hA : HasDerivationDetectingNonPow A p) :
    IsRegularRing (L ⊗[A[X]] localCompletion E) :=
  isRegularRing_tensor_polynomial_fibre_of_regular A 𝔮 E K L
    (isRegularRing_tensorBase_polynomial A p 𝔮 E K hA L)

include 𝔮 K in
/-- The same statement with the tensor product taken over `E = A[x]_𝔮` instead of over `A[x]`,
which is the shape `DartLean.IsGeomRegularFibre` consumes.  The two agree because `E` is a
localization of `A[x]` (`DartLean.tensorLocalizationEquiv`).

Quantified over all `A[x]`-algebra fields `L` finite over `K`, this says that
`A[x]_𝔮^∧ ⊗_{A[x]} κ(𝔯)` is geometrically regular over `κ(𝔯)` for every prime `𝔯 ⊆ A[x]` lying
over `(0) ⊆ A` with `𝔯 ≠ (0)` — Stacks 15.51.9. -/
@[stacks 07PU]
theorem isRegularRing_tensorE_polynomial_fibre (hA : HasDerivationDetectingNonPow A p)
    [Algebra E L] [IsScalarTower A[X] E L] :
    IsRegularRing (L ⊗[E] localCompletion E) := by
  have hreg : IsRegularRing (L ⊗[A[X]] localCompletion E) :=
    isRegularRing_tensor_polynomial_fibre A p 𝔮 E K L hA
  exact IsRegularRing.of_ringEquiv (R := L ⊗[A[X]] localCompletion E)
    (tensorLocalizationEquiv A[X] 𝔮.primeCompl E (localCompletion E) L).symm.toRingEquiv

end Assembly


end DartLean
