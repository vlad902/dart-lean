module

public import DartLean.Slop.CommutativeAlgebra.DerivationExistenceGeneral
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

universe u

namespace DartLean

open scoped nonZeroDivisors

/-! # A finite subalgebra with prescribed fraction field

Stacks [07PR](https://stacks.math.columbia.edu/tag/07PR) needs, at each step of its induction, a
*finite* `A`-subalgebra `B` of a finite extension `M` of `K = Frac A` with `Frac B = M` and with a
prescribed element `f ∈ B`.  This file builds it: take a finite `K`-module generating set of `M`,
clear denominators so that all generators become integral over `A`, and adjoin them together
with `f` (which must therefore be assumed integral over `A` — in 07PR this is arranged by
rescaling the `p`-th root being adjoined).

The identification `Frac B = M` uses the explicit "field of fractions of the image" construction
`DartLean.fracImage` from `DartLean/Slop/CommutativeAlgebra/DerivationExistenceGeneral.lean`.
-/

/-- **A finite subalgebra with the right fraction field.**  Let `A` be a domain with fraction
field `K` and let `M` be a finite extension of `K`.  Every element `f ∈ M` which is integral over
`A` lies in a subalgebra `B ⊆ M` which is finite over `A` and has `M` as its fraction field. -/
theorem exists_finite_subalgebra_isFractionRing
    {A : Type u} [CommRing A] [IsDomain A] (K : Type u) [Field K] [Algebra A K]
    [IsFractionRing A K] {M : Type u} [Field M] [Algebra A M] [Algebra K M]
    [IsScalarTower A K M] [Module.Finite K M] (f : M) (hf : IsIntegral A f) :
    ∃ B : Subalgebra A M, Module.Finite A ↥B ∧ IsFractionRing ↥B M ∧ f ∈ B := by
  classical
  have : Algebra.IsIntegral K M := Algebra.IsIntegral.of_finite K M
  have hAM : Function.Injective (algebraMap A M) := by
    rw [IsScalarTower.algebraMap_eq A K M]
    exact (algebraMap K M).injective.comp (IsFractionRing.injective A K)
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule K M).FG)
  have hmul : ∀ x : M, ∃ a : A⁰, IsIntegral A ((a : A) • x) := fun x ↦ by
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := K) A⁰ x
      (Algebra.IsIntegral.isIntegral x)
    exact ⟨m, hm⟩
  choose a ha using hmul
  set s : Finset M := insert f (t.image (fun x ↦ (a x : A) • x)) with hs
  have hsint : ∀ x ∈ (s : Set M), IsIntegral A x := by
    intro x hx
    simp only [hs, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe] at hx
    rcases hx with rfl | ⟨y, _, rfl⟩
    · exact hf
    · exact ha y
  set B : Subalgebra A M := Algebra.adjoin A (s : Set M) with hB
  have hfB : f ∈ B := Algebra.subset_adjoin (by simp [hs])
  have hfin : Module.Finite A ↥B :=
    Module.Finite.of_fg (N := Subalgebra.toSubmodule B)
      (_root_.fg_adjoin_of_finite s.finite_toSet hsint)
  -- the subfield of fractions of `B` inside `M`
  set φ : ↥B →+* M := algebraMap ↥B M with hφ
  set F : Subfield M := fracImage φ ⊤ with hF
  have hmemB : ∀ (x : M) (hx : x ∈ B), x ∈ F := by
    intro x hx
    have := mem_fracImage_of_mem φ ⊤ (a := (⟨x, hx⟩ : ↥B)) trivial
    exact this
  have hAF : ∀ x : A, algebraMap A M x ∈ F := by
    intro x
    exact hmemB _ (B.algebraMap_mem x)
  have hne : ∀ x : A, x ≠ 0 → algebraMap A M x ≠ 0 := by
    intro x hx h0
    exact hx (hAM (by rw [h0, map_zero]))
  have hKF : ∀ κ : K, algebraMap K M κ ∈ F := by
    intro κ
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) κ
    have hy0 : (y : A) ≠ 0 := nonZeroDivisors.ne_zero hy
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (hAF x) (hAF y)
  have htF : ∀ x ∈ t, x ∈ F := by
    intro x hx
    have h1 : (a x : A) • x ∈ B := Algebra.subset_adjoin (by
      simp only [hs, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
        Finset.mem_coe]
      exact Or.inr ⟨x, hx, rfl⟩)
    have h2 : (a x : A) • x ∈ F := hmemB _ h1
    have h3 : algebraMap A M (a x : A) ≠ 0 := hne _ (nonZeroDivisors.ne_zero (a x).property)
    have h4 : x = ((a x : A) • x) / algebraMap A M (a x : A) := by
      rw [Algebra.smul_def]
      field_simp
    rw [h4]
    exact div_mem h2 (hAF _)
  have hall : ∀ z : M, z ∈ F := by
    intro z
    have hz : z ∈ (⊤ : Submodule K M) := trivial
    rw [← ht] at hz
    induction hz using Submodule.span_induction with
    | mem y hy => exact htF y hy
    | zero => exact F.zero_mem
    | add u v _ _ ihu ihv => exact F.add_mem ihu ihv
    | smul κ u _ ih =>
        rw [Algebra.smul_def]
        exact F.mul_mem (hKF κ) ih
  -- `M` is the fraction field of `B`
  have hinjB : Function.Injective (algebraMap ↥B M) := Subtype.val_injective
  have hfrac : IsFractionRing ↥B M := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
      have hy0 : y = 0 := hinjB (by rw [h0, map_zero])
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hy) hy0
    · intro z
      obtain ⟨u, -, v, -, hv0, hz⟩ := hall z
      have hvne : v ≠ 0 := fun h ↦ hv0 (by rw [h, map_zero])
      exact ⟨⟨u, ⟨v, mem_nonZeroDivisors_iff_ne_zero.2 hvne⟩⟩, hz⟩
    · intro x y hxy
      exact ⟨1, by
        simp only [OneMemClass.coe_one, one_mul]
        exact hinjB hxy⟩
  exact ⟨B, hfin, hfrac, hfB⟩

end DartLean
