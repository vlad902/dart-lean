module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingTheorems.T_101293.BezoutMcCoyCorners

@[expose] public section

namespace DartLean

/-! # `T_101294` — left Bézout, left McCoy, and right ACC principal imply Abelian

The shared Peirce argument gives a chain in which each element is a right multiple
of its successor, and a left annihilator distinguishes them. Thus the principal
right ideals strictly increase, contradicting right ACC principal.

This is the project's own proof. A search for the stated chain-condition implication
found no literature source.
-/

open MulOpposite

variable {R : Type*} [Ring R]

/-- Left Bézout and left McCoy with ACC on principal right ideals imply Abelian. -/
@[dart_ring_theorem]
theorem T_101294 : P_67.left R ∧ P_156.left R ∧ P_88.right R → P_40 R := by
  rintro ⟨hb, hm, ha⟩
  have : IsBezout R := hb
  by_contra hn
  obtain ⟨f, hf⟩ := BezoutMcCoyCorners.exists_chain hm hn
  let I (n : ℕ) : {J : Ideal Rᵐᵒᵖ // J.IsPrincipal} :=
    ⟨Ideal.span {op (f n)}, ⟨op (f n), rfl⟩⟩
  apply @not_strictMono_of_wellFoundedGT _ _ _ ha _ _ _ I
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨⟨c, hc⟩, z, hz, hnz⟩ := hf n
  apply lt_of_le_not_ge
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton'.mpr ⟨op c, by rw [← op_mul, hc]⟩))
  · intro h
    have hmem : op (f (n + 1)) ∈ (I n).val := h (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmem
    have hmul : f n * unop d = f (n + 1) := congrArg unop hd
    exact hnz (by rw [← hmul, ← mul_assoc, hz, zero_mul])

/-- Mirror of `T_101294`. -/
theorem T_101294_mirror : P_67.right R ∧ P_156.right R ∧ P_88.left R → P_40 R := by
  rintro ⟨hb, hm, ha⟩
  exact (SymmetricRingProperty.symmetric_iff R P_40).mpr
    (T_101294 (R := Rᵐᵒᵖ) ⟨hb, hm, RingProperty.right_op_of_left R ha⟩)

end DartLean
