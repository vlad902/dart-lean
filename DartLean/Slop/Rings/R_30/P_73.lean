module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Rings.R_30.Socle

@[expose] public section

namespace DartLean

namespace R_30

/-- `[[c,m],[0,d]] · [[0,1],[0,0]] = [[0, c mod 2], [0,0]]`: the left annihilator of the
off-diagonal unit is `[[2ℤ, ℤ/(2)], [0, ℤ/(2)]]`. -/
theorem mul_off_one (y : R_30) : y * mk 0 0 1 = mk 0 0 (y.fst.1 : ZMod 2) := by
  conv_lhs => rw [← mk_fst_entry y]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by rw [mul_zero], by rw [mul_zero], by rw [mul_one, mul_zero, add_zero]⟩

/-- `[[a,n],[0,b]] · [[0,0],[0,d]] = [[0, n d], [0, b d]]`. -/
theorem mul_diag (y : R_30) (d : ZMod 2) :
    y * mk 0 d 0 = mk 0 (y.fst.2 * d) (y.entry * d) := by
  conv_lhs => rw [← mk_fst_entry y]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by rw [mul_zero], rfl, by rw [mul_zero, zero_add]⟩

end R_30

/-! # `RING_000030` is right but not left nonsingular (`PROP_000073`)

This is the ring's defining feature (DART: *Right-not-left nonsingular ring*, Lam, *Lectures on
Modules and Rings*, p. 248). -/

/-- **`RING_000030` is not left nonsingular.**  The left annihilator of `[[0,1],[0,0]] ≠ 0` is
`[[2ℤ, ℤ/(2)], [0, ℤ/(2)]]`, and it is essential — any nonzero `y` either already lies in it (its
`ℤ`-entry being even) or has `[[2,0],[0,0]] · y ≠ 0` inside it. -/
@[dart_ring_property]
theorem not_P_73_left_R_30 : ¬ P_73.left R_30 := by
  intro h
  have hx0 : R_30.mk 0 0 1 ≠ 0 := by
    rw [← R_30.mk_zero]
    intro hc
    exact absurd (R_30.mk_eq_mk_iff.mp hc).2.2 (by decide)
  refine hx0 (h (R_30.mk 0 0 1) ?_)
  intro K hK hinf
  obtain ⟨y, hyK, hy0⟩ : ∃ y ∈ K, y ≠ (0 : R_30) := by
    by_contra hc
    push Not at hc
    exact hK (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot _).mpr (hc y hy))
  by_cases hpar : ((y.fst.1 : ℤ) : ZMod 2) = 0
  · have hmem : y ∈ leftAnnihilator {R_30.mk 0 0 1} ⊓ K := by
      refine Submodule.mem_inf.mpr ⟨?_, hyK⟩
      rintro z rfl
      rw [R_30.mul_off_one, hpar, R_30.mk_zero]
    rw [hinf, Submodule.mem_bot] at hmem
    exact hy0 hmem
  · have hy1 : y.fst.1 ≠ 0 := by
      intro hc; rw [hc] at hpar; exact hpar (by norm_num)
    set z : R_30 := R_30.mk 2 0 0 * y with hz
    have hzval : z = R_30.mk (2 * y.fst.1) 0 0 := by
      rw [hz, R_30.mk_zero_zero_mul]
      refine R_30.mk_eq_mk_iff.mpr ⟨rfl, rfl, ?_⟩
      have : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [this, zero_mul]
    have hmem : z ∈ leftAnnihilator {R_30.mk 0 0 1} ⊓ K := by
      refine Submodule.mem_inf.mpr ⟨?_, Ideal.mul_mem_left K _ hyK⟩
      rintro w rfl
      rw [hzval, R_30.mul_off_one, R_30.fst_mk]
      have h2z : ((2 * y.fst.1 : ℤ) : ZMod 2) = 0 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      rw [h2z, R_30.mk_zero]
    rw [hinf, Submodule.mem_bot, hzval, ← R_30.mk_zero] at hmem
    obtain ⟨h1, -, -⟩ := R_30.mk_eq_mk_iff.mp hmem
    omega

/-- **`RING_000030` is right nonsingular.**  For `x = [[a,n],[0,b]] ≠ 0`, one of the two right
ideals `[[2ℤ,0],[0,0]]` (when `a ≠ 0`) and `[[0,0],[0,ℤ/(2)]]` (when `a = 0`) meets the right
annihilator of `x` trivially. -/
@[dart_ring_property]
theorem P_73_right_R_30 : P_73.right R_30 := by
  intro X hX
  by_contra hX0
  obtain ⟨x, rfl⟩ : ∃ x : R_30, X = MulOpposite.op x := ⟨X.unop, rfl⟩
  have hxne : x ≠ 0 := fun hc => hX0 (by rw [hc, MulOpposite.op_zero])
  by_cases ha : x.fst.1 = 0
  · -- `x = [[0,n],[0,b]]` with `(n,b) ≠ 0`; use the right ideal `[[0,0],[0,ℤ/(2)]]`
    refine hX (Ideal.span {MulOpposite.op (R_30.mk 0 1 0)}) ?_ ?_
    · intro hbot
      have hmem : MulOpposite.op (R_30.mk 0 1 0)
          ∈ Ideal.span ({MulOpposite.op (R_30.mk 0 1 0)} : Set R_30ᵐᵒᵖ) := Ideal.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact R_30.op_mk_ne_zero_iff.mpr (by decide) hmem
    · refine eq_bot_iff.mpr fun Y hY => ?_
      obtain ⟨hY1, hY2⟩ := Submodule.mem_inf.mp hY
      obtain ⟨P, hP⟩ := Submodule.mem_span_singleton.mp hY2
      obtain ⟨p, rfl⟩ : ∃ p : R_30, P = MulOpposite.op p := ⟨P.unop, rfl⟩
      rw [smul_eq_mul, R_30.op_mul_op, R_30.diag_one_mul] at hP
      have hYval : Y = MulOpposite.op (R_30.mk 0 p.fst.2 0) := hP.symm
      have hann : x * R_30.mk 0 p.fst.2 0 = 0 := by
        have := mem_leftAnnihilator.mp hY1 (MulOpposite.op x) rfl
        rw [hYval] at this
        rw [R_30.op_mul_op] at this
        exact MulOpposite.op_injective (by rw [this, MulOpposite.op_zero])
      rw [R_30.mul_diag, ← R_30.mk_zero] at hann
      obtain ⟨-, hb, hn⟩ := R_30.mk_eq_mk_iff.mp hann
      rw [Submodule.mem_bot, hYval]
      by_cases hd : p.fst.2 = 0
      · rw [hd, R_30.mk_zero, MulOpposite.op_zero]
      · exfalso
        have hd1 : p.fst.2 = 1 := by
          have hq : ∀ q : ZMod 2, q ≠ 0 → q = 1 := by decide
          exact hq _ hd
        rw [hd1, mul_one] at hb hn
        refine hxne ?_
        conv_lhs => rw [← R_30.mk_fst_entry x]
        rw [ha, hb, hn, R_30.mk_zero]
  · -- `x₁₁ ≠ 0`; use the right ideal `[[2ℤ,0],[0,0]]`
    refine hX (Ideal.span {MulOpposite.op (R_30.mk 2 0 0)}) ?_ ?_
    · intro hbot
      have hmem : MulOpposite.op (R_30.mk 2 0 0)
          ∈ Ideal.span ({MulOpposite.op (R_30.mk 2 0 0)} : Set R_30ᵐᵒᵖ) := Ideal.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact R_30.op_mk_ne_zero_iff.mpr (by decide) hmem
    · refine eq_bot_iff.mpr fun Y hY => ?_
      obtain ⟨hY1, hY2⟩ := Submodule.mem_inf.mp hY
      obtain ⟨P, hP⟩ := Submodule.mem_span_singleton.mp hY2
      obtain ⟨p, rfl⟩ : ∃ p : R_30, P = MulOpposite.op p := ⟨P.unop, rfl⟩
      rw [smul_eq_mul, R_30.op_mul_op, R_30.mk_zero_zero_mul] at hP
      have h20 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h20, zero_mul] at hP
      have hYval : Y = MulOpposite.op (R_30.mk (2 * p.fst.1) 0 0) := hP.symm
      have hann : x * R_30.mk (2 * p.fst.1) 0 0 = 0 := by
        have := mem_leftAnnihilator.mp hY1 (MulOpposite.op x) rfl
        rw [hYval] at this
        rw [R_30.op_mul_op] at this
        exact MulOpposite.op_injective (by rw [this, MulOpposite.op_zero])
      rw [R_30.mul_mk_zero, mul_zero, ← R_30.mk_zero] at hann
      obtain ⟨h1, -, -⟩ := R_30.mk_eq_mk_iff.mp hann
      have hp0 : p.fst.1 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h ha
        · omega
      rw [Submodule.mem_bot, hYval, hp0, mul_zero, R_30.mk_zero, MulOpposite.op_zero]

end DartLean
