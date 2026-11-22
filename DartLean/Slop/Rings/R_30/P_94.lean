module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Rings.R_30.Socle
public import DartLean.Slop.Rings.R_30.ToInt
public import DartLean.Slop.Localization.OreCentralMultiple

@[expose] public section

namespace DartLean

namespace R_30

/-- **The non-zero-divisors of `RING_000030` are the matrices `[[a,n],[0,1]]` with `a` odd.**
This half: a non-zero-divisor has odd `ℤ`-entry and `(2,2)`-entry `1`.  Indeed
`[[a,n],[0,b]] · [[0,1],[0,0]] = [[0, a mod 2],[0,0]]` and
`[[0,0],[0,1]] · [[a,n],[0,b]] = [[0,0],[0,b]]`. -/
theorem nonZeroDivisors_spec {s : R_30} (hs : s ∈ nonZeroDivisors R_30) :
    (s.fst.1 : ZMod 2) = 1 ∧ s.fst.2 = 1 := by
  obtain ⟨hL, hR⟩ := Submonoid.mem_inf.mp hs
  have hoff : s * mk 0 0 1 = mk 0 0 (s.fst.1 : ZMod 2) := by
    rw [mul_mk]
    exact mk_eq_mk_iff.mpr ⟨by rw [mul_zero], by rw [mul_zero], by rw [mul_one, mul_zero, add_zero]⟩
  have hdiag : mk 0 1 0 * s = mk 0 s.fst.2 0 := by
    rw [mk_mul]
    refine mk_eq_mk_iff.mpr ⟨by rw [zero_mul], by rw [one_mul], ?_⟩
    rw [Int.cast_zero, zero_mul, zero_mul, add_zero]
  have hq : ∀ q : ZMod 2, q ≠ 0 → q = 1 := by decide
  constructor
  · refine hq _ fun hc => ?_
    have h0 : s * mk 0 0 1 = 0 := by rw [hoff, hc, mk_zero]
    have := hL _ h0
    rw [← mk_zero] at this
    exact absurd (mk_eq_mk_iff.mp this).2.2 (by decide)
  · refine hq _ fun hc => ?_
    have h0 : mk 0 1 0 * s = 0 := by rw [hdiag, hc, mk_zero]
    have := hR _ h0
    rw [← mk_zero] at this
    exact absurd (mk_eq_mk_iff.mp this).2.1 (by decide)

/-- The other half: `[[σ,0],[0,1]]` with `σ` odd is a (two-sided) non-zero-divisor. -/
theorem mk_mem_nonZeroDivisors {σ : ℤ} (h : (σ : ZMod 2) = 1) :
    mk σ 1 0 ∈ nonZeroDivisors R_30 := by
  have hσ : σ ≠ 0 := by
    intro hc
    rw [hc, Int.cast_zero] at h
    exact absurd h (by decide)
  refine Submonoid.mem_inf.mpr ⟨?_, ?_⟩
  · intro y hy
    rw [mk_mul, h, one_mul, one_mul, zero_mul, add_zero, ← mk_zero] at hy
    obtain ⟨h1, h2, h3⟩ := mk_eq_mk_iff.mp hy
    conv_lhs => rw [← mk_fst_entry y]
    rw [← mk_zero]
    refine mk_eq_mk_iff.mpr ⟨?_, h2, h3⟩
    rcases mul_eq_zero.mp h1 with hc | hc
    · exact absurd hc hσ
    · exact hc
  · intro y hy
    rw [mul_mk, mul_zero, zero_add, mul_one, mul_one, ← mk_zero] at hy
    obtain ⟨h1, h2, h3⟩ := mk_eq_mk_iff.mp hy
    conv_lhs => rw [← mk_fst_entry y]
    rw [← mk_zero]
    refine mk_eq_mk_iff.mpr ⟨?_, h2, h3⟩
    rcases mul_eq_zero.mp h1 with hc | hc
    · exact hc
    · exact absurd hc hσ

end R_30

/-! # `RING_000030` is an Ore ring on both sides (`PROP_000094`)

DART cites *Right_not_left_nonsingular_ring.pdf*.

The non-zero-divisors are exactly the matrices `s = [[σ,ν],[0,1]]` with `σ` odd
(`R_30.nonZeroDivisors_spec`, `R_30.mk_mem_nonZeroDivisors`).  Both Ore conditions are solved by
the *same* denominator `s' = [[σ,0],[0,1]]`, because the diagonal `ℤ × ℤ/(2)` is commutative and
the off-diagonal entry can be corrected freely:

* left: `[[σ,0],[0,1]] · r = r' · s` with `r' = [[r₁₁, r₁₂ - (r₁₁ mod 2) ν], [0, r₂₂]]`;
* right: `r · [[σ,0],[0,1]] = s · r'` with `r' = [[r₁₁, r₁₂ - ν r₂₂], [0, r₂₂]]`.

The cancellation clause of `OreLocalization.nonempty_oreSet_iff` is free: a non-zero-divisor is
cancellable, so `s' = 1` works. -/

/-- **`RING_000030` is a left Ore ring.** -/
@[dart_ring_property]
theorem P_94_left_R_30 : P_94.left R_30 := by
  refine OreLocalization.nonempty_oreSet_iff.mpr ⟨fun r₁ r₂ s hrs => ⟨1, ?_⟩, fun r s => ?_⟩
  · have h : (r₁ - r₂) * (s : R_30) = 0 := by rw [sub_mul, hrs, sub_self]
    have := (Submonoid.mem_inf.mp s.property).2 _ h
    rw [Submonoid.coe_one, one_mul, one_mul, ← sub_eq_zero]
    exact this
  · obtain ⟨hσ, hβ⟩ := R_30.nonZeroDivisors_spec s.property
    refine ⟨R_30.mk r.fst.1 r.fst.2 (r.entry - (r.fst.1 : ZMod 2) * (s : R_30).entry),
      ⟨R_30.mk (s : R_30).fst.1 1 0, R_30.mk_mem_nonZeroDivisors hσ⟩, ?_⟩
    rw [R_30.mk_mul, R_30.mk_mul, hσ, hβ]
    exact R_30.mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

/-- **`RING_000030` is a right Ore ring.** -/
@[dart_ring_property]
theorem P_94_right_R_30 : P_94.right R_30 := by
  refine OreLocalization.nonempty_oreSet_iff.mpr ⟨fun R₁ R₂ S hRS => ⟨1, ?_⟩, fun R S => ?_⟩
  · have h : (R₁ - R₂) * (S : R_30ᵐᵒᵖ) = 0 := by rw [sub_mul, hRS, sub_self]
    have := (Submonoid.mem_inf.mp S.property).2 _ h
    rw [Submonoid.coe_one, one_mul, one_mul, ← sub_eq_zero]
    exact this
  · obtain ⟨r, hr⟩ : ∃ r : R_30, R = MulOpposite.op r := ⟨R.unop, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : R_30, (S : R_30ᵐᵒᵖ) = MulOpposite.op s := ⟨(S : R_30ᵐᵒᵖ).unop, rfl⟩
    have hsmem : s ∈ nonZeroDivisors R_30 := by
      have := DartLean.OreCentralMultiple.unop_mem_nonZeroDivisors S.property
      rwa [hs, MulOpposite.unop_op] at this
    obtain ⟨hσ, hβ⟩ := R_30.nonZeroDivisors_spec hsmem
    refine ⟨MulOpposite.op (R_30.mk r.fst.1 r.fst.2 (r.entry - s.entry * r.fst.2)),
      ⟨MulOpposite.op (R_30.mk s.fst.1 1 0),
        DartLean.OreCentralMultiple.op_mem_nonZeroDivisors (R_30.mk_mem_nonZeroDivisors hσ)⟩, ?_⟩
    rw [hr, hs]
    change MulOpposite.op (R_30.mk s.fst.1 1 0) * MulOpposite.op r
      = MulOpposite.op (R_30.mk r.fst.1 r.fst.2 (r.entry - s.entry * r.fst.2))
        * MulOpposite.op s
    rw [R_30.op_mul_op, R_30.op_mul_op, MulOpposite.op_inj, R_30.mul_mk, R_30.mul_mk, hσ, hβ]
    exact R_30.mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩

end DartLean
