module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duals separate tensor products

`Dual V ⊗ Dual W → Dual (V ⊗ W)` is injective for arbitrary `V, W`.
-/

@[expose] public section

namespace DartLean

open TensorProduct Module

universe u v w

variable {K : Type u} [Field K]

/-- **A finite sub-family of a linearly independent family of linear forms has dual vectors.**
Given `d : ι → E →ₗ[K] K` linearly independent, a finite `S ⊆ ι` and `a₀ : ι`, there is a vector
killed by every `d a` with `a ∈ S \ {a₀}` and sent to `1` by `d a₀`. -/
theorem exists_eval_eq_one_of_linearIndependent {E ι : Type*} [AddCommGroup E] [Module K E]
    {d : ι → (E →ₗ[K] K)} (hd : LinearIndependent K d) (S : Finset ι) (a₀ : ι) :
    ∃ v : E, d a₀ v = 1 ∧ ∀ a ∈ S, a ≠ a₀ → d a v = 0 := by
  classical
  have hnot : d a₀ ∉ Submodule.span K (Set.range fun a : ↥(S.erase a₀) => d (a : ι)) := by
    have himg : (Set.range fun a : ↥(S.erase a₀) => d (a : ι)) = d '' ↑(S.erase a₀) :=
      (Set.image_eq_range d ↑(S.erase a₀)).symm
    rw [himg]
    exact hd.notMem_span_image (by simp)
  obtain ⟨v, hv0, hvne⟩ : ∃ v, (∀ a ∈ S.erase a₀, d a v = 0) ∧ d a₀ v ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hnot (mem_span_of_iInf_ker_le_ker (L := fun a : ↥(S.erase a₀) => d (a : ι)) ?_)
    intro u hu
    rw [LinearMap.mem_ker]
    refine hno u fun a ha => ?_
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu ⟨a, ha⟩)
  refine ⟨(d a₀ v)⁻¹ • v, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hvne]
  · intro a haS hane
    rw [map_smul, smul_eq_mul, hv0 a (Finset.mem_erase.mpr ⟨hane, haS⟩), mul_zero]

/-- **`Dual V ⊗ Dual W → Dual (V ⊗ W)` is injective over a field**, in the form actually used: a
nonzero element of `Dual K V ⊗ Dual K W` is nonzero on some pure tensor `v ⊗ w`.

(Mathlib proves `TensorProduct.dualDistribEquiv` only for finite projective modules; here `V` and
`W` are infinite-dimensional, and only injectivity — which holds for arbitrary vector spaces — is
needed.) -/
theorem exists_dualDistrib_ne_zero {V : Type v} {W : Type w} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {ξ : Dual K V ⊗[K] Dual K W} (hξ : ξ ≠ 0) :
    ∃ (v : V) (w : W), dualDistrib K V W ξ (v ⊗ₜ[K] w) ≠ 0 := by
  classical
  set b₁ := Module.Basis.ofVectorSpace K (Dual K V) with hb₁
  set b₂ := Module.Basis.ofVectorSpace K (Dual K W) with hb₂
  set bt := b₁.tensorProduct b₂ with hbt
  set c := bt.repr ξ with hc
  have hrep : c ≠ 0 := by
    rw [hc]
    simpa using hξ
  obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hrep (Finsupp.ext hno)
  obtain ⟨a₀, b₀⟩ := p
  have hmem : (a₀, b₀) ∈ c.support := Finsupp.mem_support_iff.mpr hp
  obtain ⟨v, hv1, hv0⟩ := exists_eval_eq_one_of_linearIndependent b₁.linearIndependent
    (c.support.image Prod.fst) a₀
  obtain ⟨w, hw1, hw0⟩ := exists_eval_eq_one_of_linearIndependent b₂.linearIndependent
    (c.support.image Prod.snd) b₀
  refine ⟨v, w, ?_⟩
  have hexp : ∑ q ∈ c.support, c q • bt q = ξ := by
    conv_rhs => rw [← bt.linearCombination_repr ξ]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← hc]
  have hval : dualDistrib K V W ξ (v ⊗ₜ[K] w)
      = ∑ q ∈ c.support, c q * (b₁ q.1 v * b₂ q.2 w) := by
    rw [← hexp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, LinearMap.smul_apply, Module.Basis.tensorProduct_apply', smul_eq_mul,
      dualDistrib_apply]
  rw [hval, Finset.sum_eq_single (a₀, b₀)]
  · rw [hv1, hw1, mul_one, mul_one]
    exact hp
  · intro q hq hqne
    by_cases h1 : q.1 = a₀
    · have h2 : q.2 ≠ b₀ := by
        intro h2
        exact hqne (Prod.ext h1 h2)
      rw [hw0 q.2 (Finset.mem_image.mpr ⟨q, hq, rfl⟩) h2, mul_zero, mul_zero]
    · rw [hv0 q.1 (Finset.mem_image.mpr ⟨q, hq, rfl⟩) h1, zero_mul, mul_zero]
  · intro hno
    exact absurd hmem hno

end DartLean
