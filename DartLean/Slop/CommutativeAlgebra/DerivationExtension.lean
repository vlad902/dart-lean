module

public import DartLean.Slop.Completion.AdicCompletion
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.Derivation.Ideal
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Derivation.AdicCompletion

@[expose] public section

universe u v

namespace DartLean

-- Force the canonical `ℤ`-algebra structure everywhere, so that the `Derivation ℤ _ _`
-- produced by one construction in this file is accepted by the next.
attribute [local instance 2000] Ring.toIntAlgebra

/-! # Stacks 07PE: extending a derivation to a localization and to an adic completion

Stacks [07PE](https://stacks.math.columbia.edu/tag/07PE) (Lemma 15.49.1) states that a derivation
`D : R → R`

1. extends canonically to the `I`-adic completion `R^∧`, for any ideal `I ⊆ R`, and
2. extends uniquely to any localization `S⁻¹R`.

Both halves are supplied by TauCeti, as `Derivation.extendOfIsLocalization` and
`Derivation.adicCompletion`; this file specializes them to self-derivations of `R` over `ℤ`,
in the forms the proof of Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) consumes:
`derivLocalization` and `derivAdicCompletion`, each with a lemma computing it on the image of `R`.

A third, purely bookkeeping, ingredient is `derivCongr`: transport of a derivation along a ring
isomorphism.
-/

/-! ## Transport along a ring isomorphism -/

/-- **Transport of a derivation along a ring isomorphism.** -/
noncomputable def derivCongr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (D : Derivation ℤ R R) : Derivation ℤ S S :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      (((e : R →+* S).toAddMonoidHom.comp (D.toLinearMap.toAddMonoidHom)).comp
        (e.symm : S →+* R).toAddMonoidHom))
    (fun a b ↦ by
      change e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
      rw [map_mul, D.leibniz]
      simp [smul_eq_mul])

@[simp]
theorem derivCongr_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (D : Derivation ℤ R R) (s : S) :
    derivCongr e D s = e (D (e.symm s)) := rfl

theorem derivCongr_apply_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (D : Derivation ℤ R R) (r : R) :
    derivCongr e D (e r) = e (D r) := by simp

/-! ## 07PE(2): extension to a localization -/

section Localization

variable {R : Type u} [CommRing R] (D : Derivation ℤ R R) (W : Submonoid R)
  (S : Type u) [CommRing S] [Algebra R S] [IsLocalization W S]

/-- **Stacks [07PE](https://stacks.math.columbia.edu/tag/07PE)(2)**: a derivation `D : R → R`
extends to any localization `S = W⁻¹R` of `R`. -/
@[stacks 07PE "part (2)"]
noncomputable def derivLocalization : Derivation ℤ S S :=
  ((Algebra.linearMap R S).compDer D).extendOfIsLocalization W

@[simp]
theorem derivLocalization_apply (s : S) :
    derivLocalization D W S s =
      ((Algebra.linearMap R S).compDer D).extendOfIsLocalization W s := rfl

@[simp]
theorem derivLocalization_algebraMap (r : R) :
    derivLocalization D W S (algebraMap R S r) = algebraMap R S (D r) := by
  simp [derivLocalization]

/-- A derivation of a localization is determined by its values on the base ring. -/
theorem derivLocalization_unique {δ : Derivation ℤ S S}
    (h : ∀ r : R, δ (algebraMap R S r) = algebraMap R S (D r)) :
    δ = derivLocalization D W S := by
  refine Derivation.ext fun s ↦ congrFun (IsLocalization.eq_of_leibniz W
    (δ₁ := ⇑δ) (δ₂ := ⇑(derivLocalization D W S))
    (fun x y ↦ δ.leibniz x y)
    (fun x y ↦ (derivLocalization D W S).leibniz x y)
    fun r ↦ ?_) s
  rw [h r, derivLocalization_algebraMap]

end Localization

/-! ## 07PE(1): extension to an adic completion -/

section AdicCompletionDeriv

variable {R : Type u} [CommRing R] (D : Derivation ℤ R R) (I : Ideal R)

/-- **The Leibniz estimate `D (Iⁿ⁺¹) ⊆ Iⁿ`.** -/
theorem derivation_pow_succ_mem (n : ℕ) {x : R} (hx : x ∈ (I ^ (n + 1) : Ideal R)) :
    D x ∈ (I ^ n : Ideal R) := by
  simpa only [pow_smul_top_eq_pow] using
    D.apply_mem_pow_smul_top_of_mem_pow_succ (I := I) hx

/-- **Stacks [07PE](https://stacks.math.columbia.edu/tag/07PE)(1)**: a derivation `D : R → R`
extends to the `I`-adic completion of `R`, by `(D^∧ x)ₙ = D (x_{n+1})`. -/
@[stacks 07PE "part (1)"]
noncomputable def derivAdicCompletion :
    Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  D.adicCompletion I

/-- If `x` is represented by `a` modulo `I ^ (n + 1)`, then `D^∧ x` is represented by `D a`
modulo `I ^ n`. -/
theorem derivAdicCompletion_apply_val {x : AdicCompletion I R} {n : ℕ} {a : R}
    (ha : x.val (n + 1) = Submodule.Quotient.mk a) :
    (derivAdicCompletion D I x).val n = Submodule.Quotient.mk (D a) :=
  D.val_adicCompletion_apply I ha

@[simp]
theorem derivAdicCompletion_of (r : R) :
    derivAdicCompletion D I (AdicCompletion.of I R r) = AdicCompletion.of I R (D r) :=
  D.adicCompletion_of I r

theorem derivAdicCompletion_algebraMap (r : R) :
    derivAdicCompletion D I (algebraMap R (AdicCompletion I R) r) =
      algebraMap R (AdicCompletion I R) (D r) := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    derivAdicCompletion_of]
  simp

end AdicCompletionDeriv

end DartLean
