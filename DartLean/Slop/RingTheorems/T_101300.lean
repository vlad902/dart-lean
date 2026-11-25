module

public import DartLean.Slop.RingTheorems.T_101298.PeirceIdeal
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingTheorems.T_116

@[expose] public section

namespace DartLean

open BezoutSemilocal MulOpposite

/-! # Compressibility from right ACC on annihilators -/

/-- **T_101300**. Left Bézout, semilocal and right ACC on annihilators imply compressible. -/
@[dart_ring_theorem]
theorem T_101300 {R : Type*} [Ring R] :
    P_67.left R ∧ P_24 R ∧ P_89.right R → P_144 R := by
  rintro ⟨h67, h24, h89⟩
  have : IsBezout R := h67
  refine p144_of_lift h24 fun {e} he c hcen _ hc hec => ?_
  obtain ⟨a, _, hstep, hπa⟩ := exists_left_identity_chain h24 he c hcen hc hec
  let A := fun n => {x : Rᵐᵒᵖ | x * op (1 - a n) = 0}
  have hmem (n : ℕ) (x : Rᵐᵒᵖ) : x ∈ A n ↔ a n * x.unop = x.unop := by
    change x * op (1 - a n) = 0 ↔ _
    rw [← unop_inj]
    change (1 - a n) * x.unop = 0 ↔ _
    rw [sub_mul, one_mul, sub_eq_zero, eq_comm]
  obtain ⟨n, hn⟩ := h89 A (fun n => ⟨{op (1 - a n)}, by ext x; simp [A]⟩) (by
    intro n x hx
    rw [hmem] at hx ⊢
    calc
      a (n + 1) * x.unop = a (n + 1) * (a n * x.unop) := congrArg (a (n + 1) * ·) hx.symm
      _ = x.unop := by rw [← mul_assoc, hstep, hx])
  refine ⟨a n, ?_, hπa n⟩
  exact (hmem n (op (a n))).mp (hn ((hmem (n + 1) (op (a n))).mpr (hstep n)))

/-- The right Goldie specialization of `T_101300`. -/
theorem T_101300_of_goldie {R : Type*} [Ring R] :
    P_67.left R ∧ P_24 R ∧ P_86.right R → P_144 R :=
  fun ⟨h67, h24, h86⟩ => T_101300 ⟨h67, h24, (T_116.mp h86).1⟩

/-- The opposite-ring form of `T_101300`. -/
theorem T_101300_right {R : Type*} [Ring R] :
    P_67.right R ∧ P_24 R ∧ P_89.left R → P_144 R :=
  fun ⟨h67, h24, hacc⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101300 (R := Rᵐᵒᵖ) ⟨h67, P_24.symmetric h24, (RingProperty.left_iff_right_op R).mp hacc⟩)

end DartLean
