module

public import DartLean.Slop.RingTheorems.T_101638

@[expose] public section

/-! # Directly finite two-sided Bézout rings are Ore on both sides

Essential principal ideals on either side make both factors of a regular product
regular. The cyclic syzygy coefficient has no right annihilator, so it generates
an essential right ideal. Its idempotent left annihilator generator must vanish,
since its right ideal is disjoint from that essential right ideal.
No published source for this implication was found.
-/

namespace DartLean

open DedekindFiniteBezoutOre

variable {R : Type*} [Ring R]

private theorem leftOre_of_two_sided_bezout [IsBezout R] [IsBezout Rᵐᵒᵖ]
    [IsDedekindFiniteMonoid R] : P_94.left R := by
  apply leftOre_of_syzygy
  · intro y d h
    exact unop_mem_nonZeroDivisors (regular_right_factor (R := Rᵐᵒᵖ)
      (op_mem_nonZeroDivisors h))
  · intro x y α β c q p r hy hq hp hpq hr hrq
    have hc (w : R) (hw : c * w = 0) : w = 0 := by
      have hα : α * w = 0 := (mem_nonZeroDivisors_iff.mp hy).1 _ (by
        simpa [add_mul, mul_assoc, hw] using congrArg (· * w) hr)
      calc
        w = (p * c + x * α) * w := by rw [hp, one_mul]
        _ = 0 := by rw [add_mul, mul_assoc, mul_assoc, hw, hα, mul_zero, mul_zero, add_zero]
    let g := c * p + q * r
    have hgc : g * c = c := by
      calc
        g * c = c * (p * c + x * α) + q * (r * c + y * α) - (c * x + q * y) * α := by
          dsimp [g]
          noncomm_ring
        _ = c := by simp [hp, hr, hq]
    have hgq : g * q = q := by
      calc
        g * q = c * (p * q + x * β) + q * (r * q + y * β) - (c * x + q * y) * β := by
          dsimp [g]
          noncomm_ring
        _ = q := by simp [hpq, hrq, hq]
    let e := 1 - g
    have hec : e * c = 0 := by dsimp [e]; rw [sub_mul, one_mul, hgc, sub_self]
    have heq : e * q = 0 := by dsimp [e]; rw [sub_mul, one_mul, hgq, sub_self]
    have heg : e * g = 0 := by
      dsimp [g]
      rw [mul_add, ← mul_assoc, ← mul_assoc, hec, heq, zero_mul, zero_mul, add_zero]
    have he : e * e = e := by
      change e * (1 - g) = e
      rw [mul_sub, mul_one, heg, sub_zero]
    have he0 : e = 0 := by
      by_contra he0
      have hco (z : Rᵐᵒᵖ) (hz : z * MulOpposite.op c = 0) : z = 0 :=
        MulOpposite.unop_injective (hc _ (congrArg MulOpposite.unop hz))
      have hne : (Ideal.span {MulOpposite.op c} ⊓ Ideal.span {MulOpposite.op e} :
          Ideal Rᵐᵒᵖ) ≠ ⊥ :=
        BezoutMcCoyCorners.isEssential_span_of_left_regular hco _ (by simpa using he0)
      obtain ⟨z, ⟨hzc, hze⟩, hz⟩ := (Submodule.ne_bot_iff _).mp hne
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hzc
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hze
      have hcu := congrArg MulOpposite.unop hu
      have hev := congrArg MulOpposite.unop hv
      change c * u.unop = z.unop at hcu
      change e * v.unop = z.unop at hev
      have hzero : z.unop = 0 := calc
        z.unop = e * z.unop := by rw [← hev, ← mul_assoc, he]
        _ = 0 := by rw [← hcu, ← mul_assoc, hec, zero_mul]
      exact hz (MulOpposite.unop_injective hzero)
    have hg : g = 1 := (sub_eq_zero.mp he0).symm
    refine mem_nonZeroDivisors_iff.mpr ⟨hc, fun w hw => ?_⟩
    have hwq : w * q = 0 := (mem_nonZeroDivisors_iff.mp hy).2 _ (by
      simpa [mul_add, ← mul_assoc, hw] using congrArg (w * ·) hq)
    calc
      w = w * g := by rw [hg, mul_one]
      _ = 0 := by
        dsimp [g]
        rw [mul_add, ← mul_assoc, ← mul_assoc, hw, hwq, zero_mul, zero_mul, add_zero]

/-- A directly finite two-sided Bézout ring is Ore on both sides. -/
@[dart_ring_theorem]
theorem T_101782 :
    P_67.left R ∧ P_67.right R ∧ P_41 R → P_94.left R ∧ P_94.right R := by
  rintro ⟨hl, hr, hdf⟩
  let : IsBezout R := hl
  let : IsBezout Rᵐᵒᵖ := hr
  let : IsBezout Rᵐᵒᵖᵐᵒᵖ := (RingProperty.left_iff_right_op (P := P_67) R).mp hl
  let : IsDedekindFiniteMonoid R := hdf
  exact ⟨leftOre_of_two_sided_bezout, leftOre_of_two_sided_bezout (R := Rᵐᵒᵖ)⟩

end DartLean
