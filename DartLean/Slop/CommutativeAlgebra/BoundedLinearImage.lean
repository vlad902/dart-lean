module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

/-! # Finite images under bounded coefficient projections -/

namespace DartLean.JapaneseCoherence

open scoped BigOperators

/-- A linear projection of a finite module over a finite-type algebra has finite image when
it vanishes on all multiples of a uniform positive power of each algebra generator. -/
theorem fg_map_of_bounded {R A M γ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Finite γ] (g : γ → A)
    (C : Submodule (Algebra.adjoin R (Set.range g)) A) (hC : C.FG)
    (L : A →ₗ[R] M) (N : ℕ) (hL : ∀ i w, L (g i ^ N * w) = 0) :
    ((C.restrictScalars R).map L).FG := by
  classical
  let := Fintype.ofFinite γ
  let B := Algebra.adjoin R (Set.range g)
  obtain ⟨n, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hC
  let t (i : (γ → Fin N) × Fin n) : M :=
    L ((∏ j, g j ^ (i.1 j : ℕ)) * w i.2)
  apply (Submodule.fg_iff_exists_finite_generating_family.mpr ⟨_, inferInstance, t, ?_⟩)
  let S := Submodule.span R (Set.range t)
  change S = (C.restrictScalars R).map L
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨e, i⟩, rfl⟩
    have hg : ∏ j, g j ^ (e j : ℕ) ∈ B :=
      B.prod_mem fun j _ => B.pow_mem (Algebra.subset_adjoin ⟨j, rfl⟩) _
    have hi : w i ∈ C := hw ▸ Submodule.subset_span (Set.mem_range_self i)
    exact ⟨_, C.smul_mem ⟨_, hg⟩ hi, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    change z ∈ C at hz
    rw [← hw] at hz
    have haux (b : B) (i : Fin n) : L ((b : A) * w i) ∈ S := by
      have hb : (b : A) ∈ (MvPolynomial.aeval (R := R) g).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.property
      obtain ⟨f, hf⟩ := hb
      change (MvPolynomial.aeval (R := R) g) f = (b : A) at hf
      rw [← hf]
      clear hf
      induction f using MvPolynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        rw [map_add, add_mul, map_add]
        exact S.add_mem h₁ h₂
      | monomial e r =>
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
        rw [mul_assoc, ← Algebra.smul_def, map_smul]
        apply S.smul_mem
        by_cases hbounded : ∀ j, e j < N
        · exact Submodule.subset_span ⟨⟨fun j => ⟨e j, hbounded j⟩, i⟩, rfl⟩
        · push Not at hbounded
          obtain ⟨j, hj⟩ := hbounded
          have heq : e j = N + (e j - N) := (Nat.add_sub_of_le hj).symm
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), heq, pow_add]
          rw [mul_assoc, mul_assoc, hL]
          exact S.zero_mem
    have hspan : ∀ x ∈ Submodule.span B (Set.range w), ∀ b : B, L ((b : A) * x) ∈ S := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rintro b
        obtain ⟨i, rfl⟩ := hx
        exact haux b i
      | zero => intro b; simp
      | add x y _ _ hx hy =>
        intro b
        rw [mul_add, map_add]
        exact S.add_mem (hx b) (hy b)
      | smul c x _ hx =>
        intro b
        change L ((b : A) * ((c : A) * x)) ∈ S
        rw [← mul_assoc]
        exact hx (b * c)
    simpa only [OneMemClass.coe_one, one_mul] using hspan z hz 1


end DartLean.JapaneseCoherence
