module

public import DartLean.Slop.Rings.R_101715.Def
public import DartLean.Slop.Rings.R_101715.Ideals
public import DartLean.Slop.Rings.R_101715.Absorption
public import DartLean.Slop.Injectivity.BoundedRing
public import DartLean.Slop.RingTheorems.T_57
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.RingProperties.P_3.Def

@[expose] public section

/-! # R_101715: ring properties

Generic over a `StepData` `S`, then specialized to `R_101715 = Tower.R weylStep`:

* `P_17` (fully prime): by `Tower.eq_bot_or_eq_top_or_eq_P` every proper two-sided ideal is `⊥`
  (prime since `R` is a domain) or some `Pⱼ = ker (π j)` with `π j : R →+* Rⱼ` onto a domain.
* `¬ P_3` (not simple): `P S 0` (`P₁` in the description's indexing) is a nonzero proper
  two-sided ideal.
* `P_9` (prime): `R` is a domain.
* `P_69.left` (left Ore domain), `P_86.left` (left Goldie, via `T_57`), `IsLeftBounded`: every
  nonzero left ideal contains some `Pⱼ` (`Absorption.lean`). Mirrored onto `R_101715ᵐᵒᵖ` as
  `P_69.right`, `P_86.right`, `IsRightBounded`.
-/

namespace DartLean

namespace R_101715.Tower

variable (S : StepData)

/-- The tower ring `R S` is fully prime. -/
theorem P_17_R : P_17 (R S) := by
  intro I hI
  rw [prime_quotient_iff]
  intro a b hab
  rcases eq_bot_or_eq_top_or_eq_P S I with rfl | rfl | ⟨j, rfl⟩
  · have := hab 1
    simp only [TwoSidedIdeal.mem_bot, mul_one] at this ⊢
    exact mul_eq_zero.mp this
  · exact absurd rfl hI
  · have := hab 1
    simp only [mem_P, mul_one, map_mul] at this ⊢
    exact mul_eq_zero.mp this

/-- The tower ring `R S` is not simple. -/
theorem not_P_3_R : ¬ P_3 (R S) := by
  intro h
  have : IsSimpleRing (R S) := h
  rcases IsSimpleOrder.eq_bot_or_eq_top (P S 0) with h0 | h0
  · exact P_zero_ne_bot S h0
  · exact P_ne_top S 0 h0

/-- The tower ring `R S` is prime (it is a domain). -/
theorem P_9_R : P_9 (R S) := fun a b hab => mul_eq_zero.mp (by simpa using hab 1)

/-- The tower ring `R S` is a left Ore domain. -/
theorem P_69_left_R : P_69.left (R S) := ⟨inferInstance, nonempty_oreSet S⟩

/-- The tower ring `R S` is left Goldie. -/
theorem P_86_left_R : P_86.left (R S) := T_57 (P_69_left_R S)

/-- The tower ring `R S` is left bounded (indeed every nonzero left ideal contains some `Pⱼ`). -/
theorem isLeftBounded_R : IsLeftBounded (R S) :=
  IsLeftBounded.of_forall_ne_bot (P_9_R S) fun _ hL => exists_twoSidedIdeal_le_of_ne_bot S hL

end R_101715.Tower

/-- `R_101715` is fully prime. -/
theorem P_17_R_101715 : P_17 R_101715 := R_101715.Tower.P_17_R _

/-- `R_101715` is not simple. -/
theorem not_P_3_R_101715 : ¬ P_3 R_101715 := R_101715.Tower.not_P_3_R _

/-- `R_101715` is prime. -/
theorem P_9_R_101715 : P_9 R_101715 := R_101715.Tower.P_9_R _

/-- `R_101715` is a left Ore domain. -/
theorem P_69_left_R_101715 : P_69.left R_101715 := R_101715.Tower.P_69_left_R _

/-- `R_101715` is left Goldie. -/
theorem P_86_left_R_101715 : P_86.left R_101715 := R_101715.Tower.P_86_left_R _

/-- `R_101715` has finite left uniform dimension. -/
theorem P_85_left_R_101715 : P_85.left R_101715 := P_86_left_R_101715.1

/-- `R_101715` is left bounded. -/
theorem isLeftBounded_R_101715 : IsLeftBounded R_101715 := R_101715.Tower.isLeftBounded_R _

/-- Every nonzero left ideal of `R_101715` contains a nonzero two-sided ideal. -/
theorem R_101715.exists_twoSidedIdeal_le_of_ne_bot {L : Ideal R_101715} (hL : L ≠ ⊥) :
    ∃ T : TwoSidedIdeal R_101715, T ≠ ⊥ ∧ T.asIdeal ≤ L :=
  R_101715.Tower.exists_twoSidedIdeal_le_of_ne_bot _ hL

/-- Every nonzero left ideal of `R_101715` is essential. -/
theorem R_101715.isEssential_of_ne_bot {L : Ideal R_101715} (hL : L ≠ ⊥) : IsEssential L :=
  R_101715.Tower.isEssential_of_ne_bot _ hL

/-! ### The opposite ring `R_101715ᵐᵒᵖ` -/

/-- `R_101715ᵐᵒᵖ` is a right Ore domain. -/
theorem P_69_right_R_101715_op : P_69.right R_101715ᵐᵒᵖ :=
  RingProperty.right_op_of_left _ P_69_left_R_101715

/-- `R_101715ᵐᵒᵖ` is right Goldie. -/
theorem P_86_right_R_101715_op : P_86.right R_101715ᵐᵒᵖ :=
  RingProperty.right_op_of_left _ P_86_left_R_101715

/-- `R_101715ᵐᵒᵖ` is right bounded. -/
theorem isRightBounded_R_101715_op : IsRightBounded R_101715ᵐᵒᵖ :=
  (isRightBounded_op_iff _).2 isLeftBounded_R_101715

end DartLean
