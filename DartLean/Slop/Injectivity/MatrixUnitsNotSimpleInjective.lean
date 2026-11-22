module

public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

namespace DartLean

/-! # Infinite matrix units with a finite column: not simple-injective

Let `u i j` (`i j : ℕ`) be a system of matrix units in a ring `A`
(`u i j * u k l = if j = k then u i l else 0`, `u 0 0 ≠ 0`) such that `A u₀₀` is a minimal left
ideal and every `a : A` has only finitely many `i` with `u i i * a * u 0 0 ≠ 0` ("column `0` of
`a` is finite").  Then `A` is not left simple-injective: on the left ideal `L` of elements `x`
with `x = x (u₀₀ + ⋯ + u_{n-1,n-1})` for some `n`, the map `f(x) = x (u₀₀ + u₁₀ + ⋯ + u_{n-1,0})`
has simple image `A u₀₀`, and an extension `x ↦ x a` would force `u i i * a * u 0 0 = u i 0 ≠ 0`
for every `i`.  (Bergman's `RING_000070` and Šter's `RING_000067`.) -/

namespace MUNotSI

open IdealHomExtension

variable {A : Type*} [Ring A] (u : ℕ → ℕ → A)

/-- `u₀₀ + ⋯ + u_{n-1,n-1}`. -/
def pr (n : ℕ) : A := ∑ i ∈ Finset.range n, u i i

/-- `u₀₀ + u₁₀ + ⋯ + u_{n-1,0}`. -/
def col (n : ℕ) : A := ∑ i ∈ Finset.range n, u i 0

variable {u}
variable (hu : ∀ i j k l, u i j * u k l = if j = k then u i l else 0)
include hu

theorem pr_mul_col {n m : ℕ} (h : n ≤ m) : pr u n * col u m = col u n := by
  rw [pr, col, col, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [hu, ite_eq_left rfl]
  · intro k _ hk
    rw [hu, ite_eq_right (Ne.symm hk)]
  · intro hi'
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) h)) hi'

theorem pr_mul_pr {n m : ℕ} (h : n ≤ m) : pr u n * pr u m = pr u n := by
  rw [pr, pr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [hu, ite_eq_left rfl]
  · intro k _ hk
    rw [hu, ite_eq_right (Ne.symm hk)]
  · intro hi'
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) h)) hi'

theorem col_mul_u00 (n : ℕ) : col u n * u 0 0 = col u n := by
  rw [col, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu, ite_eq_left rfl]

/-- The left ideal `L`. -/
def L : Ideal A where
  carrier := {x | ∃ n, x * pr u n = x}
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, ?_⟩
    rw [add_mul, ← hn, mul_assoc, pr_mul_pr hu (le_max_left n m), ← hm, mul_assoc,
      pr_mul_pr hu (le_max_right n m)]
  zero_mem' := ⟨0, zero_mul _⟩
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn]⟩

theorem mem_L {x : A} (hx : x ∈ L hu) : ∃ n, x * pr u n = x := hx

theorem mul_col_stable {x : A} {n m : ℕ} (hn : x * pr u n = x) (h : n ≤ m) :
    x * col u m = x * col u n := by
  rw [← hn, mul_assoc, pr_mul_col hu h, hn]

theorem mul_col_eq {x : A} {n m : ℕ} (hn : x * pr u n = x) (hm : x * pr u m = x) :
    x * col u n = x * col u m := by
  rw [← mul_col_stable hu hn (le_max_left n m), ← mul_col_stable hu hm (le_max_right n m)]

/-- The function underlying `f`. -/
noncomputable def fFun (x : L hu) : A := x.val * col u (mem_L hu x.property).choose

theorem fFun_eq (x : L hu) {n : ℕ} (hn : x.val * pr u n = x.val) : fFun hu x = x.val * col u n :=
  mul_col_eq hu (mem_L hu x.property).choose_spec hn

/-- The map `f`. -/
noncomputable def f : L hu →ₗ[A] A where
  toFun := fFun hu
  map_add' x y := by
    obtain ⟨n, hn⟩ := mem_L hu x.property
    obtain ⟨m, hm⟩ := mem_L hu y.property
    have hn' : x.val * pr u (max n m) = x.val := by
      rw [← hn, mul_assoc, pr_mul_pr hu (le_max_left n m)]
    have hm' : y.val * pr u (max n m) = y.val := by
      rw [← hm, mul_assoc, pr_mul_pr hu (le_max_right n m)]
    have hxy : (x + y).val * pr u (max n m) = (x + y).val := by
      change (x.val + y.val) * _ = x.val + y.val
      rw [add_mul, hn', hm']
    rw [fFun_eq hu _ hxy, fFun_eq hu _ hn', fFun_eq hu _ hm']
    exact add_mul _ _ _
  map_smul' c x := by
    obtain ⟨n, hn⟩ := mem_L hu x.property
    have hcx : (c • x).val * pr u n = (c • x).val := by
      change c * x.val * _ = c * x.val
      rw [mul_assoc, hn]
    rw [fFun_eq hu _ hcx, fFun_eq hu _ hn]
    change c * x.val * _ = c * (x.val * _)
    rw [mul_assoc]

theorem u_mul_pr (i : ℕ) : u i i * pr u (i + 1) = u i i := by
  rw [pr, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [hu, ite_eq_left rfl]
  · intro k _ hk
    rw [hu, ite_eq_right (Ne.symm hk)]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi

theorem u_mul_col (i : ℕ) : u i i * col u (i + 1) = u i 0 := by
  rw [col, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [hu, ite_eq_left rfl]
  · intro k _ hk
    rw [hu, ite_eq_right (Ne.symm hk)]
  · intro hi
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi

theorem not_P_107_left (h00 : u 0 0 ≠ 0) (hatom : IsAtom (Ideal.span ({u 0 0} : Set A)))
    (hfin : ∀ a : A, ∃ n, ∀ i, n ≤ i → u i i * a * u 0 0 = 0) : ¬ P_107.left A := by
  intro hP
  have hmemL : ∀ i, u i i ∈ L hu := fun i => ⟨i + 1, u_mul_pr hu i⟩
  have hfu : ∀ i, f hu ⟨u i i, hmemL i⟩ = u i 0 := fun i => by
    change fFun hu _ = _
    rw [fFun_eq hu (n := i + 1) _ (u_mul_pr hu i), u_mul_col hu i]
  have hrange : LinearMap.range (f hu) = Ideal.span ({u 0 0} : Set A) := by
    have hle : LinearMap.range (f hu) ≤ Ideal.span ({u 0 0} : Set A) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := mem_L hu x.property
      change fFun hu x ∈ _
      rw [fFun_eq hu x hn, ← col_mul_u00 hu n, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    rcases hatom.le_iff.mp hle with h | h
    · exfalso
      have hmem : f hu ⟨u 0 0, hmemL 0⟩ ∈ LinearMap.range (f hu) := ⟨_, rfl⟩
      rw [h, hfu 0] at hmem
      exact h00 ((Submodule.mem_bot A).mp hmem)
    · exact h
  have hsimple : IsSimpleModule A (LinearMap.range (f hu)) := by
    rw [isSimpleModule_iff_isAtom, hrange]
    exact hatom
  obtain ⟨g, hg⟩ := hP (L hu) (f hu) hsimple
  set a := g 1
  have hga : ∀ x, g x = x * a := fun x => by
    have := g.map_smul x 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  obtain ⟨n, hn⟩ := hfin a
  have hi0 : u n n * a * u 0 0 = u n 0 := by
    rw [← hga, hg _ (hmemL n), hfu n, hu, ite_eq_left rfl]
  have hne : u n 0 ≠ 0 := fun h => h00 (by
    have := hu 0 n n 0
    rw [ite_eq_left rfl, h, mul_zero] at this
    exact this.symm)
  exact hne (hi0.symm.trans (hn n le_rfl))

/-- The mirror statement, for right ideals (apply `not_P_107_left` in `Aᵐᵒᵖ`). -/
theorem not_P_107_right (h00 : u 0 0 ≠ 0)
    (hatom : IsAtom (Ideal.span ({MulOpposite.op (u 0 0)} : Set Aᵐᵒᵖ)))
    (hfin : ∀ a : A, ∃ n, ∀ i, n ≤ i → u 0 0 * a * u i i = 0) : ¬ P_107.right A := by
  have hu' : ∀ i j k l, MulOpposite.op (u j i) * MulOpposite.op (u l k) =
      if j = k then MulOpposite.op (u l i) else 0 := by
    intro i j k l
    rw [← MulOpposite.op_mul, hu]
    by_cases h : k = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), MulOpposite.op_zero]
  exact not_P_107_left (u := fun i j => MulOpposite.op (u j i)) hu'
    (by simpa using h00) hatom fun a => by
      obtain ⟨n, hn⟩ := hfin a.unop
      exact ⟨n, fun i hi => MulOpposite.unop_injective (by
        simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
        rw [← mul_assoc]
        exact hn i hi)⟩

end MUNotSI

end DartLean
