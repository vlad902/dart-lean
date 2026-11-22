module

public import DartLean.Slop.Rings.R_176.Def

/-! # Partial shifts in `R_176`

Namespace `R_176`: `shiftOn p` (partial shift `e_j ↦ e_{j-1}` on `p`), `sh p : R_176`, `sh_add_sh`,
`sh_mul_sh_eq_zero`, `shiftOn_pow_single`, `not_isNilpotent_sh_add`.
-/

@[expose] public section

namespace DartLean

open EndFinsupp

namespace R_176

/-- The partial shift `e_j ↦ e_{j-1}` on those `j ≥ 1` satisfying `p`, `e_j ↦ 0` otherwise. -/
noncomputable def shiftOn (p : ℕ → Prop) [DecidablePred p] : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.linearCombination ℚ
    (fun j : ℕ => if p j ∧ 0 < j then Finsupp.single (j - 1) (1 : ℚ) else 0)

theorem shiftOn_single (p : ℕ → Prop) [DecidablePred p] (j : ℕ) (c : ℚ) :
    shiftOn p (Finsupp.single j c) = if p j ∧ 0 < j then Finsupp.single (j - 1) c else 0 := by
  rw [shiftOn, Finsupp.linearCombination_single]
  split_ifs <;> simp

theorem shiftOn_mem (p : ℕ → Prop) [DecidablePred p] : shiftOn p ∈ R_176Sub := by
  intro i j hji
  rw [entry_def, shiftOn_single]
  split_ifs with h
  · exact Finsupp.single_eq_of_ne' (by omega)
  · rfl

/-- The partial shift as an element of `T_ω(ℚ)`. -/
noncomputable def sh (p : ℕ → Prop) [DecidablePred p] : R_176 := ⟨shiftOn p, shiftOn_mem p⟩

theorem toEnd_sh (p : ℕ → Prop) [DecidablePred p] : toEnd (sh p) = shiftOn p := rfl

theorem sh_add_sh (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ j, ¬ (p j ∧ q j)) :
    toEnd (sh p + sh q) = shiftOn (fun j => p j ∨ q j) := by
  rw [map_add, toEnd_sh, toEnd_sh]
  refine Finsupp.lhom_ext fun j c => ?_
  simp only [LinearMap.add_apply, shiftOn_single]
  by_cases hp : p j <;> by_cases hq : q j <;> by_cases hj : 0 < j <;> simp_all

theorem sh_mul_sh_eq_zero (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ j, 0 < j → q j → ¬ p (j - 1)) : sh p * sh q = 0 := by
  apply toEnd_injective
  rw [map_mul, map_zero, toEnd_sh, toEnd_sh]
  refine Finsupp.lhom_ext fun j c => ?_
  rw [mul_apply_eq_comp, LinearMap.zero_apply, shiftOn_single q]
  by_cases hq : q j ∧ 0 < j
  · rw [ite_eq_left hq, shiftOn_single, ite_eq_right]
    intro hh
    exact h j hq.2 hq.1 hh.1
  · rw [ite_eq_right hq, map_zero]

theorem shiftOn_pow_single {p : ℕ → Prop} [DecidablePred p] (hp : ∀ j, p j) (n : ℕ) :
    ∀ k ≤ n, (shiftOn p ^ k) (Finsupp.single n (1 : ℚ)) = Finsupp.single (n - k) 1 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [pow_succ', mul_apply_eq_comp, ih (by omega), shiftOn_single,
      ite_eq_left ⟨hp _, by omega⟩]
    congr 1

theorem not_isNilpotent_sh_add {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ j, ¬ (p j ∧ q j)) (hpq : ∀ j, p j ∨ q j) : ¬ IsNilpotent (sh p + sh q) := by
  rintro ⟨N, hN⟩
  have h0 : (toEnd (sh p + sh q)) ^ N = 0 := by rw [← map_pow, hN, map_zero]
  rw [sh_add_sh p q h] at h0
  have := congrArg (fun f => f (Finsupp.single N (1 : ℚ))) h0
  simp only [LinearMap.zero_apply] at this
  rw [shiftOn_pow_single (p := fun j => p j ∨ q j) hpq N N le_rfl, Nat.sub_self] at this
  exact Finsupp.single_ne_zero.mpr one_ne_zero this

end R_176

end DartLean
