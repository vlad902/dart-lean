module

public import DartLean.Slop.RingTheorems.T_100761
public import DartLean.Slop.RingProperties.P_83.Def
public import Mathlib.Algebra.Group.Units.Opposite

@[expose] public section

universe u

namespace DartLean

/-! # `T_100780` — reversible ∧ co-Hopfian (L) ⟹ co-Hopfian (R)

**Proof.**  In a reversible ring (`P_35`: `a b = 0 ⟹ b a = 0`) the left annihilator
`l(x) = {y | y x = 0}` and the right annihilator `r(x) = {y | x y = 0}` of every element coincide
(the same argument as `T_100761`).  co-Hopfian (L) says `l(x) = 0 ⟹ x` is a unit, co-Hopfian (R)
says `r(x) = 0 ⟹ x` is a unit; the hypotheses are the same.  Elementary; a search of DaRT's
publications found no source stating it.

**Strengthening.**  The proof gives the equivalence `P_83.left R ↔ P_83.right R`
(`T_100780_iff`) for every reversible ring; no `Nontrivial` hypothesis is used.
-/

namespace ReversibleCoHopfian

open ReversibleAnnihilator

variable {R : Type u} [Ring R]

/-- **Core of T_100780.**  In a reversible ring, co-Hopfian (L) gives co-Hopfian (L) for `Rᵐᵒᵖ`, i.e.
co-Hopfian (R) for `R`. -/
theorem P_83_op (hrev : ∀ a b : R, a * b = 0 → b * a = 0) (h : P_83.toPred R) :
    P_83.toPred Rᵐᵒᵖ := by
  intro x hx
  have hu : IsUnit x.unop := h x.unop fun y hy ↦ by
    have h1 : MulOpposite.op y * x = 0 := by
      rw [← MulOpposite.unop_injective.eq_iff, MulOpposite.unop_mul, MulOpposite.unop_op,
        MulOpposite.unop_zero]
      exact hrev _ _ hy
    simpa using hx _ h1
  exact isUnit_unop.mp hu

end ReversibleCoHopfian

open ReversibleAnnihilator ReversibleCoHopfian

variable {R : Type u} [Ring R]

/-- **T_100780, the equivalence**: in a reversible ring, co-Hopfian (L) ⟺ co-Hopfian (R). -/
theorem T_100780_iff (hrev : P_35 R) : P_83.left R ↔ P_83.right R := by
  refine ⟨fun h ↦ P_83_op hrev h, fun h ↦ ?_⟩
  exact P_83.well_defined (RingEquiv.opOp R).symm (P_83_op (rev_op hrev) h)

/-- **T_100780** (matching `T_100780/LOG.yaml`, side codes `0:35 ∧ 2:83 ⟹ 3:83`): *reversible ∧
co-Hopfian on the left ⟹ co-Hopfian on the right.* -/
@[dart_ring_theorem]
theorem T_100780 : P_35 R ∧ P_83.left R → P_83.right R :=
  fun ⟨hrev, h⟩ ↦ (T_100780_iff hrev).mp h

/-- **T_100780, mirror** (side codes `0:35 ∧ 3:83 ⟹ 2:83`). -/
theorem T_100780_right : P_35 R ∧ P_83.right R → P_83.left R :=
  fun ⟨hrev, h⟩ ↦ (T_100780_iff hrev).mpr h

end DartLean
