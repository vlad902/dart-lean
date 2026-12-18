module

public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective

@[expose] public section

universe u

namespace DartLean

/-! # Strong right boundedness of basic semiperfect right FPF rings

V. Camillo, *How injective is a semiperfect f.p.f ring?*, Comm. Algebra 17 (1989) 1951–1954,
**Theorem**, condition 5; C. Faith and S. Page, *FPF Ring Theory*, LMS Lecture Note Series 88
(1984), 1.3E (the trace argument).

Let `εᵢ` be complete orthogonal local idempotents, no two of whose rows `R εᵢ` are isomorphic
(a basic ring), and suppose `R` is right FPF (`P_79.left Rᵐᵒᵖ`).  Then for every `0 ≠ k = εᵦ k`
there is `y ≠ 0` such that `x y ∈ k R` for every `x`, that is `R y ⊆ k R`.

The proof is the one inside `SPFPF.exists_mul_of_le_span`, specialised to `T = univ` (so the
idempotent `e₀ = ∑ εₕ` is `1`): the right module `Rᵐᵒᵖ / k Rᵐᵒᵖ` is faithful if no such `y`
exists, so right FPF gives a trace relation `∑ αₗ xₗ = 1` with `αₗ k = 0`, which
`SPFPF.false_of_trace` rules out.
-/

namespace StrongBoundedFPF

open FaithPage MulOpposite

variable {R : Type u} [Ring R] {n : ℕ} {ε : Fin n → R}

/-- **Strong right boundedness.** In a basic semiperfect right FPF ring, every nonzero element
`k` of a row `εᵦ R` has a nonzero `y` with `R y ⊆ k R`. -/
theorem exists_ne_zero_mul_mem (hFPFr : P_79.{u}.left Rᵐᵒᵖ)
    (hc : CompleteOrthogonalIdempotents ε) (hloc : ∀ j, IsLocalIdempotent (ε j))
    (hnot : ∀ i j, i ≠ j →
      ¬ Nonempty (↥(Ideal.span ({ε i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({ε j} : Set R))))
    {b : Fin n} {k : R} (hk0 : k ≠ 0) (hkb : ε b * k = k) :
    ∃ y : R, y ≠ 0 ∧ ∀ x : R, ∃ r : R, x * y = k * r := by
  by_contra hno
  push Not at hno
  let L : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := Submodule.span Rᵐᵒᵖ {op k}
  have hLmem : ∀ x : Rᵐᵒᵖ, x ∈ L → ∃ r : R, unop x = k * r := by
    intro x hx
    obtain ⟨c, h⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨unop c, by rw [← h]; simp⟩
  have hkL : op k ∈ L := Submodule.subset_span (by simp)
  have hfaith : FaithfulSMul Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ L) := by
    refine ⟨fun {r₁ r₂} hr => ?_⟩
    by_contra hne
    obtain ⟨x, hx⟩ := hno (unop (r₁ - r₂)) (by simpa [sub_eq_zero] using hne)
    have := hr (Submodule.Quotient.mk (op x))
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at this
    obtain ⟨r, h⟩ := hLmem _ this
    apply hx r
    rw [← h]
    simp [mul_sub]
  obtain ⟨m, g, v, hgv⟩ := exists_trace_eq_one (hFPFr _ inferInstance hfaith)
  choose xs hxs using fun l => Submodule.Quotient.mk_surjective L (v l)
  set c : Fin m → Rᵐᵒᵖ := fun l => g l (Submodule.Quotient.mk 1)
  have hg : ∀ l (x : Rᵐᵒᵖ), g l (Submodule.Quotient.mk x) = x * c l := by
    intro l x
    rw [show (Submodule.Quotient.mk x : Rᵐᵒᵖ ⧸ L) = x • Submodule.Quotient.mk 1 by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have hzero : ∀ l (x : Rᵐᵒᵖ), x ∈ L → x * c l = 0 := by
    intro l x hx
    rw [← hg, (Submodule.Quotient.mk_eq_zero L).mpr hx, map_zero]
  refine SPFPF.false_of_trace (T := Finset.univ) hc hloc
    (fun h _ h' _ hne => hnot h h' hne) (Finset.mem_univ b) hk0 hkb
    (fun l => unop (c l)) (fun l => unop (xs l)) ?_ (fun l => ?_) (fun l => ?_)
  · have h1 : ∑ l, xs l * c l = 1 := by
      rw [← hgv]
      exact Finset.sum_congr rfl fun l _ => by rw [← hxs l, hg]
    have := congrArg unop h1
    simpa using this
  · have := congrArg unop (hzero l _ hkL)
    simpa using this
  · rw [hc.complete, mul_one]

end StrongBoundedFPF

end DartLean
