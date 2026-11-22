module

public import DartLean.Slop.Rings.R_103.Localizations
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

namespace DartLean

open Polynomial

/-! # Every prime quotient of `RING_000103` is a quotient of `ℚ[X]`

For a prime `𝔭` of `R = ℚ[M]` the two cases of
`R_103.localization_properties` give:

* **(a) a rational cut `c`**: every `f` is congruent mod `𝔭` to `σ_c (Ψ_c f)`
  (`R_103.ann_all`), so `ℚ[X] →σ_c R ↠ R ⧸ 𝔭` is onto;
* **(b) otherwise**: every basis element `[l]` is `≡ 0` or `≡ 1` mod `𝔭`, so `ℚ → R ⧸ 𝔭` is onto.

Hence `R ⧸ 𝔭` is a quotient of `ℚ[X]` (`exists_surjective_polynomial`), which gives Jacobson,
universal catenarity and universal Japaneseness of `R` through `PrimeQuotientCover`. -/

namespace R_103

open R_103.Reduced

/-- **Every prime quotient of `ℚ[M]` is a quotient of `ℚ[X]`.** -/
theorem exists_surjective_polynomial (P : Ideal (MonoidAlgebra ℚ M_103)) [hP : P.IsPrime] :
    ∃ f : ℚ[X] →+* MonoidAlgebra ℚ M_103 ⧸ P, Function.Surjective f := by
  classical
  by_cases hcut : ∃ c : ℚ, (∀ x : ℚ, x < c → t x ∈ P) ∧ (∀ y : ℚ, c < y → t y ∉ P)
  · obtain ⟨c, hlow, hhigh⟩ := hcut
    refine ⟨(Ideal.Quotient.mk P).comp ((sig c : ℚ[X] →ₐ[ℚ] _) : ℚ[X] →+* _), ?_⟩
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨u, hu, hu0⟩ := ann_all hlow hhigh g
    refine ⟨Psi c g, ?_⟩
    change Ideal.Quotient.mk P (sig c (Psi c g)) = Ideal.Quotient.mk P g
    rw [Ideal.Quotient.eq]
    have hmem : u * (g - sig c (Psi c g)) ∈ P := hu0 ▸ P.zero_mem
    rcases hP.mem_or_mem hmem with h | h
    · exact absurd h hu
    · rw [← neg_sub]; exact P.neg_mem h
  · have hb : ∀ x : ℚ, (∃ x' : ℚ, x' < x ∧ t x' ∉ P) ∨ (∃ y : ℚ, x < y ∧ t y ∈ P) := by
      intro x
      by_cases h1 : ∃ x' : ℚ, x' < x ∧ t x' ∉ P
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        refine hcut ⟨x, fun x'' hx'' => ?_, fun y hy hmem => h2 ⟨y, hy, hmem⟩⟩
        by_contra hmem
        exact h1 ⟨x'', hx'', hmem⟩
    have key : ∀ g : MonoidAlgebra ℚ M_103,
        ∃ a : ℚ, g - algebraMap ℚ (MonoidAlgebra ℚ M_103) a ∈ P := by
      intro g
      refine MonoidAlgebra.induction_on
        (motive := fun g => ∃ a : ℚ, g - algebraMap ℚ (MonoidAlgebra ℚ M_103) a ∈ P) g ?_ ?_ ?_
      · intro m
        rcases eq_one_or_coe m with rfl | ⟨l, rfl⟩
        · exact ⟨1, by simp⟩
        · change ∃ a : ℚ, E l - algebraMap ℚ (MonoidAlgebra ℚ M_103) a ∈ P
          rcases hb l.val with ⟨x', hx', hnm⟩ | ⟨y, hy, hm⟩
          · refine ⟨1, ?_⟩
            rw [map_one]
            have h0 : t x' * (E l - 1) ∈ P := by
              rw [mul_sub, mul_one, t_mul_E_of_lt hx', sub_self]; exact P.zero_mem
            exact (hP.mem_or_mem h0).resolve_left hnm
          · refine ⟨0, ?_⟩
            rw [map_zero, sub_zero]
            have h0 : (t y - 1) * E l ∈ P := by
              rw [sub_mul, one_mul, t_mul_E_of_gt hy, sub_self]; exact P.zero_mem
            refine (hP.mem_or_mem h0).resolve_left fun hmem => one_notMem (P := P) ?_
            simpa using sub_mem hm hmem
      · rintro f₁ f₂ ⟨a, ha⟩ ⟨b, hbb⟩
        exact ⟨a + b, by rw [map_add]; convert add_mem ha hbb using 1; ring⟩
      · rintro r f₁ ⟨a, ha⟩
        refine ⟨r * a, ?_⟩
        rw [map_mul, ← Algebra.smul_def, ← smul_sub]
        rw [Algebra.smul_def]; exact P.mul_mem_left _ ha
    refine ⟨(Ideal.Quotient.mk P).comp
      ((algebraMap ℚ (MonoidAlgebra ℚ M_103)).comp (Polynomial.evalRingHom 0)), ?_⟩
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := key g
    refine ⟨Polynomial.C a, ?_⟩
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [Ideal.Quotient.eq, ← neg_sub]
    exact P.neg_mem ha

/-- **Every localization of `ℚ[M]` at a prime is a regular local ring** (`ℚ`, or a localization
of the Dedekind domain `ℚ[X]`). -/
theorem isRegularLocalRing_localization (P : Ideal (MonoidAlgebra ℚ M_103)) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  rcases localization_equiv P with h | ⟨q, hq, h⟩
  · obtain ⟨e⟩ := h
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · obtain ⟨e⟩ := h
    exact IsRegularLocalRing.of_ringEquiv e.symm

end R_103

end DartLean
