module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! # Free idempotent ideals

A two-sided ideal `I` of a ring `R` that is free as a left `R`-module and satisfies
`I ≤ I * I` is either `0` or all of `R`.

*Proof.*  Let `(e_j)` be a basis of `_R I`.  For `a, c ∈ I` write `c = Σ r_j e_j`; then
`a c = Σ (a r_j) e_j` with `a r_j ∈ I` since `I` is a right ideal.  So every element of `I * I` has
all its coordinates in `I`.  If `I ≠ 0` the basis is nonempty, and `e_j ∈ I ≤ I * I` has `j`-th
coordinate `1`, so `1 ∈ I`.

Only the left-module structure of `I` and the fact that `I` is a right ideal are used; no
invariant-basis-number hypothesis is needed.

Also: a nonzero left ideal that is free as a left module contains an element with zero left
annihilator (any basis vector), so a free nonzero two-sided ideal `I` has `I * I ≠ 0`.
-/

universe u

namespace DartLean

namespace FreeIdempotentIdeal

variable {R : Type u} [Ring R]

/-- Every element of `I * I` has all its coordinates (in a basis of `_R I`) in `I`. -/
theorem repr_mem_of_mem_mul {I : Ideal R} [I.IsTwoSided] {ι : Type*} (b : Module.Basis ι R I)
    {x : R} (hx : x ∈ I * I) (hxI : x ∈ I) (j : ι) : b.repr ⟨x, hxI⟩ j ∈ I := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha c hc =>
    have : (⟨a * c, hxI⟩ : I) = a • (⟨c, hc⟩ : I) := rfl
    rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ ha
  | add y hy z hz ihy ihz =>
    have hyI : y ∈ I := Ideal.mul_le_left hy
    have hzI : z ∈ I := Ideal.mul_le_left hz
    have : (⟨y + z, hxI⟩ : I) = ⟨y, hyI⟩ + ⟨z, hzI⟩ := rfl
    rw [this, map_add, Finsupp.add_apply]
    exact I.add_mem (ihy hyI) (ihz hzI)

/-- A two-sided ideal that is free as a left module and idempotent (`I ≤ I * I`) is
`⊥` or `⊤`. -/
theorem eq_bot_or_eq_top {I : Ideal R} [I.IsTwoSided] [Module.Free R I] (hI : I ≤ I * I) :
    I = ⊥ ∨ I = ⊤ := by
  classical
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  let b := Module.Free.chooseBasis R I
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hne : (⟨x, hxI⟩ : I) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨j⟩ : Nonempty (Module.Free.ChooseBasisIndex R I) := by
    by_contra hj
    rw [not_nonempty_iff] at hj
    exact hne (b.repr.injective (Subsingleton.elim _ _))
  have hj := repr_mem_of_mem_mul b (hI (b j).property) (b j).property j
  simp only [Subtype.coe_eta, Module.Basis.repr_self, Finsupp.single_eq_same] at hj
  exact (Ideal.eq_top_iff_one _).mpr hj

/-- A basis vector of a free left ideal has zero left annihilator. -/
theorem eq_zero_of_mul_basis_eq_zero {I : Ideal R} {ι : Type*} (b : Module.Basis ι R I) (j : ι)
    {r : R} (h : r * (b j : R) = 0) : r = 0 := by
  have h' : r • b j = 0 := Subtype.ext h
  simpa using congrArg (fun v => b.repr v j) h'

/-- A nonzero two-sided ideal that is free as a left module has nonzero square: `e * e ≠ 0` for a
basis vector `e`. -/
theorem mul_ne_bot {I : Ideal R} [I.IsTwoSided] [Module.Free R I] (hI : I ≠ ⊥) : I * I ≠ ⊥ := by
  classical
  let b := Module.Free.chooseBasis R I
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hne : (⟨x, hxI⟩ : I) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨j⟩ : Nonempty (Module.Free.ChooseBasisIndex R I) := by
    by_contra hj
    rw [not_nonempty_iff] at hj
    exact hne (b.repr.injective (Subsingleton.elim _ _))
  have : Nontrivial R := nontrivial_of_ne x 0 hx0
  intro h
  have hmem : (b j : R) * (b j : R) ∈ I * I := Ideal.mul_mem_mul (b j).property (b j).property
  rw [h, Submodule.mem_bot] at hmem
  have h0 : ((b j : R)) = 0 := eq_zero_of_mul_basis_eq_zero b j hmem
  have : b j = 0 := Subtype.ext h0
  exact b.ne_zero j this

end FreeIdempotentIdeal

end DartLean
