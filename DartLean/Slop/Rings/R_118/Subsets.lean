module

public import DartLean.Slop.Rings.R_118.Properties
public import DartLean.Slop.Rings.R_118.Def
public import DartLean.Slop.Socle.SocleNotDivisionRing
public import DartLean.Slop.Radicals.PrimitiveJacobson
public import DartLean.Slop.RingTheorems.T_18
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Ring
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # The subsets of `RING_000118`

DaRT derives all of these from properties: `R_118` is a simple domain that is not a division ring
(the variable `t` is a nonzero non-unit), so its Jacobson radical, nilpotents, zero divisors,
singular ideals and socles are `{0}`, and its idempotents are `{0, 1}`. -/

namespace DartLean

universe u

namespace R_118

variable (prm : Param.{u})

/-- **`t ≠ 0` in `R = K[t; α, δ]`** — the general `OrePoly.X_ne_zero`. -/
theorem X_ne_zero : X prm ≠ 0 := OrePoly.X_ne_zero prm.δ

/-- **`t` is not a unit of `R = K[t; α, δ]`** — the general `OrePoly.not_isUnit_X`. -/
theorem not_isUnit_X : ¬ IsUnit (X prm) := OrePoly.not_isUnit_X prm.δ prm.alpha_injective

end R_118

/-- `SUBSET_000001`: `J(R_118) = 0`, since a simple ring is (left) primitive (`T_18`). -/
@[dart_ring_fact]
theorem R_118_jacobson_eq : Ring.jacobson R_118 = ⊥ :=
  PrimitiveRing.jacobson_eq_bot_of_left (T_18 P_3_R_118).1

/-- `SUBSET_000003`: a domain has no nonzero nilpotents. -/
@[dart_ring_fact]
theorem R_118_nilpotents_eq : nilpotents R_118 = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

/-- `SUBSET_000004`: a domain has only the trivial idempotents. -/
@[dart_ring_fact]
theorem R_118_idempotents_eq : idempotents R_118 = {0, 1} := by
  dsimp [idempotents]
  ext r
  simp only [IsIdempotentElem, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h2 : r * (r - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

/-- `SUBSET_000005`: the right singular ideal is `{0}` (a domain is reduced, hence nonsingular). -/
@[dart_ring_fact]
theorem R_118_singularIdeal_op_eq : singularIdeal R_118ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- `SUBSET_000006`: the left singular ideal is `{0}`. -/
@[dart_ring_fact]
theorem R_118_singularIdeal_eq : singularIdeal R_118 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- `SUBSET_000007`: the right socle is `{0}`: `t` is a nonzero non-unit of the domain. -/
@[dart_ring_fact]
theorem R_118_socle_op_eq : Ring.socle R_118ᵐᵒᵖ = ⊥ :=
  socle_op_eq_bot_of_not_isUnit (R := R_118) (R_118.X_ne_zero R_118.Param.cohnOp)
    (R_118.not_isUnit_X R_118.Param.cohnOp)

/-- `SUBSET_000008`: the left socle is `{0}`. -/
@[dart_ring_fact]
theorem R_118_socle_eq : Ring.socle R_118 = ⊥ :=
  socle_eq_bot_of_not_isUnit (R := R_118) (R_118.X_ne_zero R_118.Param.cohnOp)
    (R_118.not_isUnit_X R_118.Param.cohnOp)

/-- `SUBSET_000009`: a domain has no nonzero zero divisors. -/
@[dart_ring_fact]
theorem R_118_zeroDivisors_eq : zeroDivisors R_118 = {0} := by
  dsimp [zeroDivisors]
  ext r
  simp [mem_nonZeroDivisors_iff_ne_zero]

end DartLean
