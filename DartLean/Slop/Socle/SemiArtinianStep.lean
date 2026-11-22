module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

namespace DartLean

/-! # Two ways to produce the covering ideal required by `PROP_000177`

`P_177.left R` asks: every proper left ideal `N` has an ideal `M` covering it (`N < M` with
nothing strictly between).  Both routes below are pure lattice theory plus one ring fact, and both
apply verbatim to `Rᵐᵒᵖ`, so they serve the left and the right side of a chiral cell.

* `exists_covBy_of_isAtom` — if some **atom** `A` (a minimal left ideal) is not contained in `N`,
  then `N ⊔ A` covers `N`.  This is the modular law: for `N ≤ M' ≤ N ⊔ A`,
  `M' = (N ⊔ A) ⊓ M' = N ⊔ (A ⊓ M')` and `A ⊓ M'` is `⊥` or `A`.
* `exists_covBy_of_isMaximal` — if `N` is a maximal left ideal, `⊤` covers it. -/

section

variable {R : Type*} [Ring R]

/-- **An atom not inside `N` produces the covering ideal `N ⊔ A`.** -/
theorem exists_covBy_of_isAtom (N : Ideal R) {A : Ideal R} (hA : IsAtom A) (hAN : ¬ A ≤ N) :
    ∃ M : Ideal R, N ≤ M ∧ M ≠ N ∧
      ∀ M' : Ideal R, N ≤ M' → M' ≤ M → M' = N ∨ M' = M := by
  refine ⟨N ⊔ A, le_sup_left, ?_, ?_⟩
  · intro hc
    exact hAN (le_trans le_sup_right hc.le)
  · intro M' h1 h2
    have hmod : (N ⊔ A) ⊓ M' = N ⊔ A ⊓ M' := sup_inf_assoc_of_le A h1
    have hM' : M' = N ⊔ A ⊓ M' := by rw [← hmod, inf_eq_right.mpr h2]
    rcases (hA.le_iff (x := A ⊓ M')).mp inf_le_left with h | h
    · left; rw [hM', h, sup_bot_eq]
    · right; rw [hM', h]

/-- **If every element outside `N` generates `⊤` together with `N`, then `⊤` covers `N`.** -/
theorem exists_covBy_of_isMaximal (N : Ideal R) (hN : N ≠ ⊤)
    (hmax : ∀ x : R, x ∉ N → (1 : R) ∈ N ⊔ Ideal.span ({x} : Set R)) :
    ∃ M : Ideal R, N ≤ M ∧ M ≠ N ∧
      ∀ M' : Ideal R, N ≤ M' → M' ≤ M → M' = N ∨ M' = M := by
  refine ⟨⊤, le_top, fun hc => hN hc.symm, ?_⟩
  intro M' h1 _
  by_cases hle : M' ≤ N
  · exact Or.inl (le_antisymm hle h1)
  · refine Or.inr (Ideal.eq_top_iff_one _ |>.mpr ?_)
    obtain ⟨x, hxM, hxN⟩ := Set.not_subset.mp hle
    refine (sup_le h1 ?_ : N ⊔ Ideal.span ({x} : Set R) ≤ M') (hmax x hxN)
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hxM

end

end DartLean
