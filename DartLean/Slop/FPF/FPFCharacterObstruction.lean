module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs

@[expose] public section

namespace DartLean

/-! # A character obstruction to being a generator

If a ring map `χ : S → K` (to a nontrivial ring) kills `g m` for every `S`-linear `g : M → S`,
then the trace ideal of `M` lies in `ker χ`, so no finite power `Mⁿ` surjects onto `S`: `M` is
not a generator.  Used to refute DART's `PROP_000079` (FPF). -/

/-- **No surjection `Mⁿ → S` when a character kills every functional on `M`.** -/
theorem not_surjective_of_character_kills_dual {S K : Type*} [Ring S] [Ring K] [Nontrivial K]
    {M : Type*} [AddCommGroup M] [Module S M] (χ : S →+* K)
    (h : ∀ (g : M →ₗ[S] S) (m : M), χ (g m) = 0) (n : ℕ) (f : (Fin n → M) →ₗ[S] S) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨v, hv⟩ := hf 1
  have hzero : χ (f v) = 0 := by
    rw [← Finset.univ_sum_single v, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := h (f ∘ₗ LinearMap.single S (fun _ : Fin n => M) i) (v i)
    simpa using this
  rw [hv, map_one] at hzero
  exact one_ne_zero hzero

/-- A functional on a cyclic module `S ⧸ L` is right multiplication by its value at `1`. -/
theorem quotient_dual_apply {S : Type*} [Ring S] (L : Submodule S S) (g : (S ⧸ L) →ₗ[S] S)
    (x : S) : g (Submodule.Quotient.mk x) = x * g (Submodule.Quotient.mk 1) := by
  rw [← smul_eq_mul x (g _), ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- ... and that value is killed by `L` from the left. -/
theorem quotient_dual_one_ann {S : Type*} [Ring S] (L : Submodule S S) (g : (S ⧸ L) →ₗ[S] S)
    {l : S} (hl : l ∈ L) : l * g (Submodule.Quotient.mk 1) = 0 := by
  rw [← quotient_dual_apply, (Submodule.Quotient.mk_eq_zero L).mpr hl, map_zero]

end DartLean
