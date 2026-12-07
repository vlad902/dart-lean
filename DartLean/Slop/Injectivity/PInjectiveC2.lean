module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.Injectivity.PInjective
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

universe u

namespace DartLean

/-! # A left P-injective ring satisfies C2

W. K. Nicholson and M. F. Yousif, *Principally injective rings*, J. Algebra 174 (1995), 77–93,
Theorem 1.2 (mirrored to the left-handed convention of this repo); also Nicholson–Yousif,
*Quasi-Frobenius Rings* (CUP 2003), Theorem 5.31 / Lemma 5.1.  Generalizes
`isC2Ring_of_injective` (self-injective ⟹ C2). -/

variable {R : Type u} [Ring R]

/-- **Left P-injective ⟹ C2.**  A left ideal `I ≅ R e` (`e` idempotent) is `R a` with `a` the image
of `e`; then `a = e a` and `l(a) = l(e)`, so P-injectivity gives `e = a c`, `f = c a` is an
idempotent and `R a = R f` is a summand. -/
theorem isC2Ring_of_P_95_left (hp : P_95.left R) : IsC2Ring R := by
  rintro I D ⟨D', hD⟩ ⟨φ⟩
  obtain ⟨e, he, hDe⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have heD : e ∈ D := hDe.ge (Ideal.mem_span_singleton_self e)
  set a : R := (φ.symm ⟨e, heD⟩ : R) with ha
  have haI : a ∈ I := (φ.symm ⟨e, heD⟩).property
  have hIa : I = (Ideal.span {a} : Ideal R) := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hxD : ((φ ⟨x, hx⟩ : D) : R) ∈ (Ideal.span {e} : Ideal R) := hDe.le (φ ⟨x, hx⟩).property
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hxD
      have key : (⟨x, hx⟩ : I) = r • φ.symm ⟨e, heD⟩ := by
        apply φ.injective
        rw [map_smul, φ.apply_symm_apply]
        exact Subtype.ext hr.symm
      refine Ideal.mem_span_singleton'.mpr ⟨r, ?_⟩
      have := congrArg (fun z : I => (z : R)) key
      simpa [ha] using this.symm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact haI
  -- `φ (x • a) = x • e`
  have hφ : ∀ x : R, ((φ (x • ⟨a, haI⟩) : D) : R) = x * e := by
    intro x
    rw [map_smul, show (⟨a, haI⟩ : I) = φ.symm ⟨e, heD⟩ from rfl, φ.apply_symm_apply]
    rfl
  -- `a = e a`
  have hea : e * a = a := by
    have h1 : (⟨e, heD⟩ : D) = e • (⟨e, heD⟩ : D) := Subtype.ext (by simp [smul_eq_mul, he.eq])
    have h2 := congrArg (fun z : D => ((φ.symm z : I) : R)) h1
    simp only [map_smul] at h2
    exact h2.symm
  -- `l(a) ⊆ l(e)`
  have hann : ∀ x : R, x * a = 0 → x * e = 0 := by
    intro x hx
    have h0 : x • (⟨a, haI⟩ : I) = 0 := Subtype.ext (by simpa [smul_eq_mul] using hx)
    rw [← hφ x, h0, map_zero]
    rfl
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hp a e hann
  have hf : IsIdempotentElem (c * a) := by
    change c * a * (c * a) = c * a
    rw [show c * a * (c * a) = c * ((a * c) * a) by noncomm_ring, ← hc, hea]
  have hspan : (Ideal.span {a} : Ideal R) = Ideal.span {c * a} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine Ideal.mem_span_singleton'.mpr ⟨a, ?_⟩
      rw [← mul_assoc, ← hc, hea]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩
  exact ⟨Ideal.span {1 - c * a}, by rw [hIa, hspan]; exact IsIdempotentElem.isCompl_span_singleton_one_sub hf⟩

end DartLean
