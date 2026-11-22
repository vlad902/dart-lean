module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

universe u

namespace DartLean

namespace MonoidAlgebraChain

open AddMonoidAlgebra

/-! # Monoid-algebra quotients with a nil augmentation ideal are chain rings

Both `RING_000047` (`ℚ[x^{1/2}, x^{1/4}, …]/(x)`) and `RING_000051` (`𝔽₂[ℝ≥0]/(X^g : g > 1)`)
are quotients `R = k[M]/I` of a monoid algebra over a **linearly ordered** exponent monoid `M`,
by an ideal supported in "large" exponents, and in both the image of the augmentation ideal
(elements with vanishing constant coefficient) is **nil**.

That is exactly what is needed to make `R` a chain ring:

* write a nonzero `z ∈ R` as `π f` with `f ≠ 0`, and let `a₀ = min (supp f)`;
* every exponent of `f` is `≥ a₀`, so `f = Xᵃ⁰ · g` for the shifted `g` — this uses only that
  `a ≥ a₀` implies `a = a₀ + d` for some `d ∈ M` (`hadd`), no subtraction and no cancellativity;
* `g` has constant coefficient `f a₀ ≠ 0`, hence `π g = (unit) + (nilpotent)` is a **unit**;
* so `z = π Xᵃ⁰ · unit`, and monomials are totally ordered for divisibility because `M` is.

The two hypotheses `hinv` ("nonzero scalars are units", i.e. `k` is a field) and `hnil` are
supplied per ring. -/

variable {k M R : Type u} [CommRing k] [AddCommMonoid M] [LinearOrder M] [CommRing R]

/-- **Every nonzero element of `R = k[M]/I` is a monomial times a unit.** -/
theorem exists_single_mul_unit (π : AddMonoidAlgebra k M →+* R)
    (hinv : ∀ c : k, c ≠ 0 → IsUnit c)
    (hadd : ∀ a b : M, a ≤ b → ∃ d : M, a + d = b)
    (hnil : ∀ g : AddMonoidAlgebra k M, g.coeff 0 = 0 → IsNilpotent (π g))
    (hπ : Function.Surjective π) (z : R) (hz : z ≠ 0) :
    ∃ (a₀ : M) (u : R), IsUnit u ∧ z = π (single a₀ 1) * u := by
  classical
  obtain ⟨f, rfl⟩ := hπ z
  have hf : f ≠ 0 := fun h => hz (by rw [h, map_zero])
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hf (coeffEquiv.injective (by simpa using h))
  set a₀ := f.coeff.support.min' hne with ha₀def
  have ha₀mem : a₀ ∈ f.coeff.support := Finset.min'_mem _ _
  have ha₀le : ∀ a ∈ f.coeff.support, a₀ ≤ a := fun a ha => Finset.min'_le _ _ ha
  -- the shift `a ↦ a - a₀`, chosen so that it sends `a₀` to `0` on the nose
  set σ : M → M := fun a => if a = a₀ then 0 else if h : a₀ ≤ a then (hadd a₀ a h).choose else 0
    with hσdef
  have hσspec : ∀ a, a₀ ≤ a → a₀ + σ a = a := by
    intro a h
    by_cases ha : a = a₀
    · rw [hσdef]; simp [ha]
    · have hσa : σ a = (hadd a₀ a h).choose := by
        simp only [hσdef]
        simp [ha, h]
      rw [hσa]
      exact (hadd a₀ a h).choose_spec
  have hσ0 : σ a₀ = 0 := by rw [hσdef]; simp
  have hσne : ∀ a ∈ f.coeff.support, a ≠ a₀ → σ a ≠ 0 := by
    intro a ha hane h0
    exact hane (by rw [← hσspec a (ha₀le a ha), h0, add_zero])
  set g : AddMonoidAlgebra k M := f.coeff.sum (fun a c => single (σ a) c) with hgdef
  -- `Xᵃ⁰ · g = f`
  have hfg : single a₀ (1 : k) * g = f := by
    have h1 : single a₀ (1 : k) * g = ∑ a ∈ f.coeff.support, single a (f.coeff a) := by
      rw [hgdef, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [single_mul_single, hσspec a (ha₀le a ha), one_mul]
    rw [h1]
    conv_rhs => rw [← sum_coeff_single f]
    rw [Finsupp.sum]
  -- the constant coefficient of `g` is the leading coefficient of `f`
  have hgc : g.coeff 0 = f.coeff a₀ := by
    have h1 : g.coeff 0 = ∑ a ∈ f.coeff.support, (if σ a = 0 then f.coeff a else 0) := by
      rw [hgdef, coeff_finsuppSum, Finsupp.sum]
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun a _ => by simp [coeff_single, Finsupp.single_apply]
    rw [h1, Finset.sum_eq_single a₀]
    · simp [hσ0]
    · intro a ha hane; simp [hσne a ha hane]
    · intro h; exact absurd ha₀mem h
  have hc0 : f.coeff a₀ ≠ 0 := Finsupp.mem_support_iff.mp ha₀mem
  -- `π g` is a unit: constant term a unit, the rest nilpotent
  have hunit1 : IsUnit (π (single (0 : M) (f.coeff a₀))) :=
    ((hinv _ hc0).map (singleZeroRingHom (R := k) (M := M))).map π
  have hz2 : (g - single (0 : M) (f.coeff a₀)).coeff 0 = 0 := by
    rw [coeff_sub]
    simp [hgc, coeff_single]
  have hgu : IsUnit (π g) := by
    have hsplit : π g = π (single (0 : M) (f.coeff a₀)) + π (g - single (0 : M) (f.coeff a₀)) := by
      rw [← map_add]; congr 1; ring
    rw [hsplit]
    exact (hnil _ hz2).isUnit_add_left_of_commute hunit1 (Commute.all _ _)
  exact ⟨a₀, π g, hgu, by rw [← map_mul, hfg]⟩

/-- **`k[M]/I` is a chain ring** when `M` is linearly ordered with `a ≤ b → ∃ d, a + d = b`,
nonzero scalars are units, and the augmentation ideal maps into the nilradical. -/
theorem preValuationRing_of_quotient (π : AddMonoidAlgebra k M →+* R)
    (hinv : ∀ c : k, c ≠ 0 → IsUnit c)
    (hadd : ∀ a b : M, a ≤ b → ∃ d : M, a + d = b)
    (hnil : ∀ g : AddMonoidAlgebra k M, g.coeff 0 = 0 → IsNilpotent (π g))
    (hπ : Function.Surjective π) : PreValuationRing R := by
  constructor
  intro a b
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, Or.inr (by simp)⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, Or.inl (by simp)⟩
  obtain ⟨p, u, hu, rfl⟩ := exists_single_mul_unit π hinv hadd hnil hπ a ha
  obtain ⟨q, v, hv, rfl⟩ := exists_single_mul_unit π hinv hadd hnil hπ b hb
  rcases le_total p q with h | h
  · obtain ⟨d, hd⟩ := hadd p q h
    obtain ⟨U, hU⟩ := hu
    refine ⟨(↑U⁻¹ : R) * (π (single d 1) * v), Or.inl ?_⟩
    have hmono : π (single p (1 : k)) * π (single d (1 : k)) = π (single q (1 : k)) := by
      rw [← map_mul, single_mul_single, hd, one_mul]
    have huU : u * (↑U⁻¹ : R) = 1 := by rw [← hU]; exact_mod_cast U.mul_inv
    calc π (single p (1 : k)) * u * ((↑U⁻¹ : R) * (π (single d 1) * v))
        = u * (↑U⁻¹ : R) * (π (single p (1 : k)) * π (single d (1 : k))) * v := by ring
      _ = π (single q (1 : k)) * v := by rw [huU, hmono, one_mul]
  · obtain ⟨d, hd⟩ := hadd q p h
    obtain ⟨V, hV⟩ := hv
    refine ⟨(↑V⁻¹ : R) * (π (single d 1) * u), Or.inr ?_⟩
    have hmono : π (single q (1 : k)) * π (single d (1 : k)) = π (single p (1 : k)) := by
      rw [← map_mul, single_mul_single, hd, one_mul]
    have hvV : v * (↑V⁻¹ : R) = 1 := by rw [← hV]; exact_mod_cast V.mul_inv
    calc π (single q (1 : k)) * v * ((↑V⁻¹ : R) * (π (single d 1) * u))
        = v * (↑V⁻¹ : R) * (π (single q (1 : k)) * π (single d (1 : k))) * u := by ring
      _ = π (single p (1 : k)) * u := by rw [hvV, hmono, one_mul]

end MonoidAlgebraChain

end DartLean
