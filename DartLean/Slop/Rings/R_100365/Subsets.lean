module

public import TauCeti.RingTheory.Jacobson.MulOpposite
public import DartLean.Slop.Rings.R_100365.Def
public import DartLean.Slop.Rings.R_100365.DubrovinChain.Properties
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-! # `R_100365`: the elements `x̄`, `ā`, the Jacobson radical, `Z_r` and `Qʳ_max`

In `T = R_100365 prm`:
* `ā` (the class of `t`) is killed on the right by every nonunit: `ā c = 0` for `c ∈ J(T)`
  (`abar_mul_eq_zero_of_not_isUnit`); so every left regular element is a unit
  (`isUnit_of_mul_eq_zero_imp`);
* `x̄ = ē₋₁ ∈ J(T)` (`xbar_mem_jacobson`) has zero right annihilator (`eq_zero_of_xbar_mul_eq_zero`)
  but `ā x̄ = 0` (`abar_mul_xbar`): it is right regular and not left regular;
* hence `x̄ ∉ Z_r(T)` (`xbar_notMem_rightSingularIdeal`) and `J(T) ≠ Z_r(T)`;
* `T` is its own maximal right quotient ring (`ofRing_surjective`), since `T` is right Kasch;
  so `ofRing x̄ ∈ J(Qʳ_max(T))` (`ofRing_xbar_mem_jacobson`).

The right singular ideal `Z_r(T)` is the left singular ideal of `Tᵐᵒᵖ`, `singularIdeal Tᵐᵒᵖ`.
-/

namespace DartLean

universe u

open MulOpposite

namespace R_100365

variable (prm : R_100365.Param.{u})

/-- `ā ∈ R_100365 prm`, the class of `t`. -/
noncomputable def abar : R_100365 prm := op (R_100365.data prm.K).abar

/-- `x̄ = ē₋₁ ∈ R_100365 prm`. -/
noncomputable def xbar : R_100365 prm := op (R_100365.data prm.K).xbar

variable {prm}

theorem abar_ne_zero : abar prm ≠ 0 := fun h => (R_100365.data prm.K).abar_ne_zero (op_injective h)

theorem isUnit_unop_iff (c : R_100365 prm) :
    IsUnit (unop c : R_100365.Data.A (R_100365.data prm.K)) ↔ IsUnit c := by
  change IsUnit (unop c) ↔ IsUnit (op (unop c))
  rw [isUnit_op]

/-- Every nonunit of `T` kills `ā` from the right. -/
theorem abar_mul_eq_zero_of_not_isUnit {c : R_100365 prm} (hc : ¬ IsUnit c) : abar prm * c = 0 := by
  have := (R_100365.data prm.K).mul_abar_eq_zero_of_not_isUnit (a := unop c)
    (by rwa [isUnit_unop_iff])
  change op (R_100365.data prm.K).abar * op (unop c) = 0
  rw [← op_mul, this, op_zero]

/-- **A left regular element of `T` is a unit.** -/
theorem isUnit_of_mul_eq_zero_imp {c : R_100365 prm} (hc : ∀ r : R_100365 prm, r * c = 0 → r = 0) :
    IsUnit c := by
  by_contra h
  exact abar_ne_zero (hc _ (abar_mul_eq_zero_of_not_isUnit h))

/-- **`x̄` has zero right annihilator.** -/
theorem eq_zero_of_xbar_mul_eq_zero {t : R_100365 prm} (h : xbar prm * t = 0) : t = 0 := by
  have h' : unop t * (R_100365.data prm.K).xbar = 0 := by
    exact op_injective h
  have := (R_100365.data prm.K).eq_zero_of_mul_xbar_eq_zero h'
  exact unop_injective (by simpa using this)

/-- **`ā x̄ = 0`**: `x̄` is not left regular. -/
theorem abar_mul_xbar : abar prm * xbar prm = 0 := by
  change op _ * op _ = (0 : (R_100365.Data.A (R_100365.data prm.K))ᵐᵒᵖ)
  rw [← op_mul, (R_100365.data prm.K).xbar_mul_abar, op_zero]

theorem xbar_not_isUnit : ¬ IsUnit (xbar prm) := by
  rw [← isUnit_unop_iff]; exact (R_100365.data prm.K).xbar_not_isUnit

/-- **`x̄ ∈ J(T)`.** -/
theorem xbar_mem_jacobson : xbar prm ∈ Ring.jacobson (R_100365 prm) :=
  TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr (R_100365.data prm.K).xbar_mem_jacobson

/-- **`x̄ ∉ Z_r(T)`**: its right annihilator is `0`, which is not essential. -/
theorem xbar_notMem_rightSingularIdeal : op (xbar prm) ∉ singularIdeal (R_100365 prm)ᵐᵒᵖ := by
  rw [mem_singularIdeal]
  intro h
  have h1 := h ⊤ (by simp)
  apply h1
  rw [eq_bot_iff]
  rintro z ⟨hz, _⟩
  rw [SetLike.mem_coe, mem_leftAnnihilator_singleton] at hz
  have : xbar prm * unop z = 0 := by
    have := congrArg unop hz
    rwa [unop_mul, unop_op, unop_zero] at this
  rw [Submodule.mem_bot]
  exact unop_injective (by simpa using eq_zero_of_xbar_mul_eq_zero this)

/-- **`J(T) ≠ Z_r(T)`** (as subsets of `T`). -/
theorem exists_mem_jacobson_notMem_rightSingularIdeal :
    ∃ x : R_100365 prm, x ∈ Ring.jacobson (R_100365 prm) ∧ op x ∉ singularIdeal (R_100365 prm)ᵐᵒᵖ :=
  ⟨xbar prm, xbar_mem_jacobson, xbar_notMem_rightSingularIdeal⟩

/-- **`T` is its own maximal right quotient ring**: `Qʳ_max(T) = T`. -/
theorem ofRing_surjective :
    Function.Surjective
      (MaxRightQuotientRing.ofRing : R_100365 prm →+* MaxRightQuotientRing (R_100365 prm)) := by
  have hy0 : (op (abar prm) : (R_100365 prm)ᵐᵒᵖ) ≠ 0 := fun h => abar_ne_zero (op_injective h)
  have hsurj := MaxLeftQuotientRing.ofRing_surjective_of_mul_eq_zero hy0 fun b hb => by
    have hb' : ¬ IsUnit (unop b) := fun h => hb (by simpa using h.op)
    have := abar_mul_eq_zero_of_not_isUnit hb'
    rw [← op_unop b, ← op_mul, this, op_zero]
  intro q
  obtain ⟨b, hb⟩ := hsurj (unop (show (MaxLeftQuotientRing (R_100365 prm)ᵐᵒᵖ)ᵐᵒᵖ from q))
  refine ⟨unop b, ?_⟩
  change op (MaxLeftQuotientRing.ofRing (op (unop b))) = q
  rw [op_unop, hb]
  rfl

/-- **`ofRing x̄ ∈ J(Qʳ_max(T))`**: `Qʳ_max(T) = T` and `x̄ ∈ J(T)`. -/
theorem ofRing_xbar_mem_jacobson :
    MaxRightQuotientRing.ofRing (xbar prm) ∈ Ring.jacobson (MaxRightQuotientRing (R_100365 prm)) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro q
  obtain ⟨t, rfl⟩ := ofRing_surjective q
  rw [← map_mul, ← map_one MaxRightQuotientRing.ofRing, ← map_add]
  exact (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp xbar_mem_jacobson t).map _

end R_100365

end DartLean
