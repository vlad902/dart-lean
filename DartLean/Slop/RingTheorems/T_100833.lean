module

public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100833` — reversible ∧ left duo ∧ right IN ⟹ left IN

**Proof.**  Elementary; no literature source is known.  In a reversible ring
`a b = 0 ⟺ b a = 0`, so `l(X) = r(X)` for every subset `X`.  Left ideals `A`, `B` are two-sided
(left duo), hence right ideals, and right IN gives `l(A ∩ B) = l(A) + l(B)`; so
`r(A ∩ B) = l(A ∩ B) = l(A) + l(B) = r(A) + r(B)`.
-/

variable {R : Type u} [Ring R]

namespace ReversibleDuoIN

/-- A two-sided left ideal of `R`, seen as a left ideal of `Rᵐᵒᵖ`. -/
def toOp (B : Ideal R) [B.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {z | z.unop ∈ B}
  add_mem' ha hb := B.add_mem ha hb
  zero_mem' := B.zero_mem
  smul_mem' r z hz := by
    change z.unop * r.unop ∈ B
    exact Ideal.mul_mem_right _ _ hz

theorem mem_toOp {B : Ideal R} [B.IsTwoSided] {z : Rᵐᵒᵖ} : z ∈ toOp B ↔ z.unop ∈ B := Iff.rfl

end ReversibleDuoIN

open ReversibleDuoIN MulOpposite in
/-- **T_100833** (matching `T_100833/LOG.yaml`, side codes `2:84 ∧ 3:106 ∧ 0:35 ⟹ 2:106`): *a
reversible, left duo, right IN ring is left IN.* -/
@[dart_ring_theorem]
theorem T_100833 : P_84.left R ∧ P_106.right R ∧ P_35 R → P_106.left R := by
  rintro ⟨h84, h106, h35⟩ B C a
  have : B.IsTwoSided := h84 B
  have : C.IsTwoSided := h84 C
  have h35' : ∀ x y : R, x * y = 0 → y * x = 0 := h35
  constructor
  · intro ha
    have hop : ∀ z ∈ toOp B ⊓ toOp C, z * op a = 0 := by
      rintro z ⟨hzB, hzC⟩
      apply unop_injective
      rw [unop_mul, unop_op, unop_zero]
      exact h35' _ _ (ha z.unop ⟨hzB, hzC⟩)
    obtain ⟨b, c, hb, hc, habc⟩ := (h106 (toOp B) (toOp C) (op a)).mp hop
    refine ⟨b.unop, c.unop, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · have := congrArg unop (hb (op x) (mem_toOp.mpr hx))
      exact h35' _ _ (by simpa using this)
    · have := congrArg unop (hc (op x) (mem_toOp.mpr hx))
      exact h35' _ _ (by simpa using this)
    · rw [← unop_add, ← habc, unop_op]
  · rintro ⟨b, c, hb, hc, rfl⟩ x ⟨hxB, hxC⟩
    rw [mul_add, hb x hxB, hc x hxC, add_zero]

/-- **T_100833, mirror** (`3:84 ∧ 2:106 ∧ 0:35 ⟹ 3:106`), applied to `Rᵐᵒᵖ`. -/
theorem T_100833_right : P_84.right R ∧ P_106.left R ∧ P_35 R → P_106.right R := fun ⟨h84, h106, h35⟩ =>
  T_100833 (R := Rᵐᵒᵖ) ⟨h84, (RingProperty.left_iff_right_op (P := P_106) R).mp h106,
    (SymmetricRingProperty.symmetric_iff R P_35).mp h35⟩

end DartLean
