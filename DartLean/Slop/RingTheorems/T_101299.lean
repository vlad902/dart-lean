module

public import DartLean.Slop.RingTheorems.T_101298.PeirceIdeal
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

namespace DartLean

open BezoutSemilocal MulOpposite

/-! # Compressibility from right ACC on principal ideals -/

/-- **T_101299**. Left Bézout, semilocal and right ACC on principal ideals imply compressible. -/
@[dart_ring_theorem]
theorem T_101299 {R : Type*} [Ring R] :
    P_67.left R ∧ P_24 R ∧ P_88.right R → P_144 R := by
  rintro ⟨h67, h24, h88⟩
  have : IsBezout R := h67
  have : WellFoundedGT {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} := h88
  refine p144_of_lift h24 fun {e} he c hcen _ hc hec => ?_
  obtain ⟨a, _, hstep, hπa⟩ := exists_left_identity_chain h24 he c hcen hc hec
  let I : ℕ → {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
    fun n => ⟨Ideal.span {op (a n)}, ⟨⟨op (a n), rfl⟩⟩⟩
  have hmono : Monotone I := monotone_nat_of_le_succ fun n => by
    change Ideal.span _ ≤ Ideal.span _
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op (a n), congrArg op (hstep n)⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (⟨I, hmono⟩ : ℕ →o _)
  have hEq : Ideal.span ({op (a n)} : Set Rᵐᵒᵖ) = Ideal.span {op (a (n + 1))} :=
    congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))
  have hmem : op (a (n + 1)) ∈ Ideal.span ({op (a n)} : Set Rᵐᵒᵖ) := by
    rw [hEq]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hr' : a n * r.unop = a (n + 1) := congrArg unop hr
  refine ⟨a (n + 1), ?_, hπa (n + 1)⟩
  change a (n + 1) * a (n + 1) = a (n + 1)
  calc
    a (n + 1) * a (n + 1) = a (n + 1) * (a n * r.unop) := congrArg (a (n + 1) * ·) hr'.symm
    _ = a (n + 1) := by rw [← mul_assoc, hstep, hr']

/-- The opposite-ring form of `T_101299`. -/
theorem T_101299_right {R : Type*} [Ring R] :
    P_67.right R ∧ P_24 R ∧ P_88.left R → P_144 R :=
  fun ⟨h67, h24, hacc⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101299 (R := Rᵐᵒᵖ) ⟨h67, P_24.symmetric h24, (RingProperty.left_iff_right_op R).mp hacc⟩)

end DartLean
