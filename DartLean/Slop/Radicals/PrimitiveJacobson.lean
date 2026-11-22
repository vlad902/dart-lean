module

public import DartLean.Slop.RingProperties.P_74.Def
public import TauCeti.RingTheory.Ideal.Primitive
public import TauCeti.RingTheory.Jacobson.MulOpposite

@[expose] public section

universe u

namespace DartLean

namespace PrimitiveRing

variable {R : Type u} [Ring R]

/-! # A primitive ring is semiprimitive

`J(R)` annihilates every simple module, so a *faithful* simple module forces `J(R) = 0`.  This is
what settles DART's `SUBSET_000001` (Jacobson radical) `= {0}` for the primitive rings in the
table; combined with the left-right symmetry of `J` (TauCeti's
`op_mem_jacobson_mulOpposite_iff`) it settles them from primitivity on **either** side, which is
what a right-but-not-left primitive ring such as Bergman's `RING_000073` needs. -/

/-- **A left primitive ring has zero Jacobson radical**: the annihilator `⊥` of a faithful simple
module is a primitive ideal, and primitive ideals contain `J(R)` (`Ideal.IsPrimitive.jacobson_le`). -/
theorem jacobson_eq_bot_of_left (h : P_74.left R) : Ring.jacobson R = ⊥ := by
  obtain ⟨M, _, _, _, hf⟩ := h
  have hP := Ideal.isPrimitive_annihilator (R := R) M
  rw [Module.annihilator_eq_bot.mpr hf] at hP
  exact le_bot_iff.mp hP.jacobson_le

/-- **A right primitive ring has zero Jacobson radical**, by left-right symmetry of `J`. -/
theorem jacobson_eq_bot_of_right (h : P_74.right R) : Ring.jacobson R = ⊥ := by
  have hop : Ring.jacobson Rᵐᵒᵖ = ⊥ := jacobson_eq_bot_of_left (R := Rᵐᵒᵖ) h
  refine (Submodule.eq_bot_iff _).mpr fun j hj => ?_
  have : MulOpposite.op j ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  rw [hop, Ideal.mem_bot] at this
  exact MulOpposite.op_injective (by rw [this, MulOpposite.op_zero])

end PrimitiveRing

end DartLean
