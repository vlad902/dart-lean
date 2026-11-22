module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Rings.R_113.NormalForm
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean

/-! # The right socle of `RING_000113`

`W' = {w | f₀ = g = f₁ = f₂ = h = 0}` (spanned by `b₁`, `a₂ᵏb₀`, `a₂ᵏa₁b₀`, `a₂ᵏa₃b₀`) satisfies
`w v = f₀(v) w`, so each nonzero `w ∈ W'` spans a minimal right ideal `F₂ w`.  Conversely every
`y ∉ W'` has `y b₀ ≠ 0` or `y b₁ ≠ 0`, both in `W'`.  Hence the right socle is `W'`, which is
essential and infinite-dimensional.  Right ideals of `Coord` are left ideals of `Coordᵐᵒᵖ`. -/

namespace R_113

open Polynomial Coord MulOpposite

/-- Membership in `W'`. -/
def IsW (w : Coord) : Prop := w.f0 = 0 ∧ w.g = 0 ∧ w.f1 = 0 ∧ w.f2 = 0 ∧ w.h = 0

theorem IsW.mul {w : Coord} (hw : IsW w) (v : Coord) : w * v = v.f0 • w := by
  obtain ⟨h0, hg, h1, h2, hh⟩ := hw
  ext : 1 <;> simp [qq, h0, hg, h1, h2, hh, smul_eq_C_mul]

theorem IsW.smul {w : Coord} (hw : IsW w) (c : ZMod 2) : IsW (c • w) := by
  obtain ⟨h0, hg, h1, h2, hh⟩ := hw
  exact ⟨by simp [h0], by simp [hg], by simp [h1], by simp [h2], by simp [hh]⟩

theorem isW_mul_gen4 (y : Coord) : IsW (y * gen 4) := by
  rw [mul_gen4]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem isW_mul_gen5 (y : Coord) : IsW (y * gen 5) := by
  rw [mul_gen5]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem isW_of_mul_gen {y : Coord} (h4 : y * gen 4 = 0) (h5 : y * gen 5 = 0) : IsW y := by
  rw [mul_gen4] at h4
  rw [mul_gen5] at h5
  have a := congrArg Coord.n0 h4
  have b := congrArg Coord.n1 h4
  have c := congrArg Coord.n3 h4
  have d := congrArg Coord.n1 h5
  simp only [zero_n0, zero_n1, zero_n3] at a b c d
  have hf0 : y.f0 = 0 := by
    have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) a
    simpa [mul_coeff_zero] using this
  rw [hf0, map_zero, zero_add] at a
  exact ⟨hf0, d, b, (mul_eq_zero.mp a).resolve_left X_ne_zero, c⟩

/-- For `w ∈ W'` nonzero, the right ideal `w R = F₂ w` is minimal. -/
theorem isAtom_span_op {w : Coord} (hw : IsW w) (h0 : w ≠ 0) :
    IsAtom (Submodule.span Coordᵐᵒᵖ {op w}) := by
  have hmem : ∀ Y ∈ Submodule.span Coordᵐᵒᵖ {op w}, Y = 0 ∨ Y = op w := by
    intro Y hY
    obtain ⟨R, rfl⟩ := Submodule.mem_span_singleton.mp hY
    rcases DartLean.SemiArtinianCompletion.zmod2_cases (unop R).f0 with h | h
    · left
      apply unop_injective
      rw [smul_eq_mul, unop_mul, unop_op, hw.mul, h, zero_smul, unop_zero]
    · right
      apply unop_injective
      rw [smul_eq_mul, unop_mul, unop_op, hw.mul, h, one_smul]
  refine ⟨?_, fun L hL => ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact fun h => h0 (op_injective (h.trans op_zero.symm))
  · by_contra hL0
    obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).mp hL0
    rcases hmem Y (hL.le hY) with h | h
    · exact hY0 h
    · apply hL.ne
      apply le_antisymm hL.le
      rw [Submodule.span_le, Set.singleton_subset_iff, ← h]
      exact hY

theorem mem_socle_op {w : Coord} (hw : IsW w) (h0 : w ≠ 0) : op w ∈ Ring.socle Coordᵐᵒᵖ := by
  rw [socle_eq_sSup_atoms]
  exact (le_sSup (show Submodule.span Coordᵐᵒᵖ {op w} ∈ {p : Ideal Coordᵐᵒᵖ | IsAtom p} from
    isAtom_span_op hw h0)) (Submodule.mem_span_singleton_self _)

/-- A right ideal containing an element outside `W'` contains a nonzero element of `W'`. -/
theorem exists_W_of_not (K : Submodule Coordᵐᵒᵖ Coordᵐᵒᵖ) {Y : Coordᵐᵒᵖ} (hY : Y ∈ K)
    (hW : ¬ IsW (unop Y)) : ∃ Z ∈ K, IsW (unop Z) ∧ Z ≠ 0 := by
  by_cases h4 : unop Y * gen 4 = 0
  · have h5 : unop Y * gen 5 ≠ 0 := fun h5 => hW (isW_of_mul_gen h4 h5)
    refine ⟨op (gen 5) * Y, K.smul_mem _ hY, ?_, fun h => h5 ?_⟩
    · rw [unop_mul, unop_op]; exact isW_mul_gen5 _
    · simpa using congrArg unop h
  · refine ⟨op (gen 4) * Y, K.smul_mem _ hY, ?_, fun h => h4 ?_⟩
    · rw [unop_mul, unop_op]; exact isW_mul_gen4 _
    · simpa using congrArg unop h

/-- `W'` as a right ideal of `Coord`. -/
def WIdeal : Ideal Coordᵐᵒᵖ where
  carrier := {Y | IsW (unop Y)}
  add_mem' := by
    rintro a b ⟨a0, a1, a2, a3, a4⟩ ⟨b0, b1, b2, b3, b4⟩
    exact ⟨by simp [a0, b0], by simp [a1, b1], by simp [a2, b2], by simp [a3, b3],
      by simp [a4, b4]⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' := by
    intro R Y hY
    change IsW (unop (R * Y))
    rw [unop_mul, IsW.mul hY]
    exact hY.smul _

/-- The right socle is contained in `W'`. -/
theorem socle_op_le_WIdeal : Ring.socle Coordᵐᵒᵖ ≤ WIdeal := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun p hp Y hY => ?_
  by_contra hW
  obtain ⟨Z, hZp, hZW, hZ0⟩ := exists_W_of_not p hY hW
  have hspan : Submodule.span Coordᵐᵒᵖ {Z} = p := by
    rcases (hp : IsAtom p).le_iff.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr hZp) with
      h | h
    · exact absurd (Submodule.span_singleton_eq_bot.mp h) hZ0
    · exact h
  have hY' : Y ∈ Submodule.span Coordᵐᵒᵖ {Z} := hspan ▸ hY
  obtain ⟨R, rfl⟩ := Submodule.mem_span_singleton.mp hY'
  apply hW
  change IsW (unop (R * Z))
  rw [unop_mul, IsW.mul hZW]
  exact hZW.smul _

end R_113

end DartLean
