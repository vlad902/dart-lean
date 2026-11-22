module

public import DartLean.Slop.RingProperties.P_51.Def
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace DartLean

namespace P51

/-! # Refuting `PROP_000051` via a free subalgebra

A ring containing a *free* family satisfies no polynomial identity at all.  "Free" here is spelled
in the weakest usable way: the monomials `w ↦ FreeMonoid.lift r w` are `ℤ`-linearly independent,
i.e. `r` generates a copy of the free `ℤ`-algebra `ℤ⟨x₁,…,xₙ⟩` inside `R`.  Then evaluating a
*nonzero* `P ∈ ℤ⟨x₁,…,xₙ⟩` at `r` is a nonzero `ℤ`-combination of distinct free monomials, hence
nonzero — so `P` is not an identity.

This refutes the weak reading of `PROP_000051` ("some coefficient is `1`") as well as the monic
one `P_51` actually uses: only `P ≠ 0` is used, never the maximal-length clause.
-/

/-- Pushing a `FreeMonoid.lift` through a monoid hom. -/
theorem lift_map_hom {M N : Type*} [Monoid M] [Monoid N] {F : Type*} [FunLike F M N]
    [MonoidHomClass F M N] (g : F) {α : Type*} (r : α → M) (w : FreeMonoid α) :
    g (FreeMonoid.lift r w) = FreeMonoid.lift (fun i => g (r i)) w := by
  simp [FreeMonoid.lift_apply, map_list_prod, List.map_map, Function.comp_def]

/-- **A ring with a free family satisfies no polynomial identity.**  If for every arity `n` there
are `n` elements of `R` whose monomials `w ↦ r_{w₁} ⋯ r_{w_k}` are `ℤ`-linearly independent, then
`R` is not a PI ring. -/
theorem not_P_51_of_freeFamily {R : Type u} [Ring R]
    (h : ∀ n : ℕ, ∃ r : Fin n → R,
      LinearIndependent ℤ fun w : FreeMonoid (Fin n) => FreeMonoid.lift r w) :
    ¬ P_51 R := by
  rintro ⟨n, P, ⟨w₀, hw₀, -⟩, hid⟩
  obtain ⟨r, hr⟩ := h n
  have hlc : Finsupp.linearCombination ℤ
      (fun w : FreeMonoid (Fin n) => FreeMonoid.lift r w) P.coeff = 0 := by
    rw [Finsupp.linearCombination_apply, ← evalPI_apply r P]
    exact hid r
  have hz := linearIndependent_iff.mp hr _ hlc
  rw [hz] at hw₀
  simp at hw₀

end P51

end DartLean
