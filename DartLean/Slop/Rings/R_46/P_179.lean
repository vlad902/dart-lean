module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.Injectivity.MininjectiveArtinian
public import DartLean.Slop.Rings.R_46.P_107

@[expose] public section

namespace DartLean

open MulOpposite

namespace R_46

theorem isAtom_L2 : IsAtom L2 := by
  refine isAtom_span_singleton_of_regenerates (fun h => ?_) ?_
  · exact absurd (R_46.Op.mk_eq_zero_iff.mp h).2.2 (by decide)
  · intro z hz hz0
    obtain ⟨c, rfl⟩ := mem_L2 hz
    rcases DartLean.SemiArtinianCompletion.zmod2_cases c with rfl | rfl
    · exact absurd R_46.mk_zero hz0
    · exact Submodule.mem_span_singleton_self _

end R_46

/-- `R_46` is not left mininjective: `Re₁₂` is a minimal left ideal, `l(e₁₂) = l(e₁₁)`, but
`e₁₁ ∉ e₁₂ R` (every element of `e₁₂R` has zero `(1,1)`-entry). -/
@[dart_ring_property]
theorem not_P_179_left_R_46 : ¬ P_179.left R_46 := by
  intro h
  obtain ⟨c, hc⟩ := exists_eq_mul_of_P_179 h (R_46.mk 0 0 1) (R_46.mk 1 0 0) R_46.isAtom_L2
    (fun x hx => by
      obtain ⟨a, b, n, rfl⟩ := R_46.exists_mk x
      rw [R_46.mk_mul_mk] at hx
      have ha : a = 0 := by simpa using (R_46.Op.mk_eq_zero_iff.mp hx).2.2
      subst ha
      rw [R_46.mk_mul_mk]; simp [R_46.mk_zero])
  obtain ⟨α, β, ν, rfl⟩ := R_46.exists_mk c
  rw [R_46.mk_mul_mk] at hc
  have := (R_46.mk_eq_mk_iff.mp hc).1
  simp at this

/-- `R_46` is right mininjective: the only minimal right ideal is `N = e₁₂R`, and if
`r(e₁₂) ⊆ r(y)` then `y = (0,0,y₃) = (y₃ e₁₁) e₁₂ ∈ R e₁₂`. -/
@[dart_ring_property]
theorem P_179_right_R_46 : P_179.right R_46 := by
  refine P_179_left_iff_elementwise.2 fun a ha b hb => ?_
  have hN := R_46.Op.eq_N_of_isAtom ha
  have haN : a ∈ R_46.Op.N := hN ▸ Ideal.mem_span_singleton_self a
  obtain ⟨a0, rfl⟩ : ∃ a0 : R_46, op a0 = a := ⟨a.unop, rfl⟩
  obtain ⟨b0, rfl⟩ : ∃ b0 : R_46, op b0 = b := ⟨b.unop, rfl⟩
  obtain ⟨q, rfl⟩ := R_46.Op.mem_N_iff.mp haN
  have hq : q = 1 := by
    rcases DartLean.SemiArtinianCompletion.zmod2_cases q with rfl | rfl
    · exfalso
      exact ha.1 (by rw [R_46.mk_zero, op_zero]; exact Ideal.span_singleton_eq_bot.mpr rfl)
    · rfl
  subst hq
  obtain ⟨y1, y2, y3, rfl⟩ := R_46.exists_mk b0
  have h1 := hb (op (R_46.mk 1 0 0)) (by
    rw [← op_mul, R_46.mk_mul_mk]; simp [R_46.mk_zero])
  have h2 := hb (op (R_46.mk 0 2 0)) (by
    rw [← op_mul, R_46.mk_mul_mk, R_46.Op.residue_two]; simp [R_46.mk_zero])
  rw [← op_mul, R_46.mk_mul_mk] at h1 h2
  have e1 := R_46.Op.mk_eq_zero_iff.mp (op_injective h1)
  have e2 := R_46.Op.mk_eq_zero_iff.mp (op_injective h2)
  refine ⟨op (R_46.mk y3 0 0), ?_⟩
  rw [← op_mul, R_46.mk_mul_mk]
  refine congrArg op ((R_46.mk_eq_mk_iff).2 ⟨?_, ?_, ?_⟩)
  · simpa using e1.1
  · simpa [R_69_two_ne_zero] using e2.2.1
  · simp

end DartLean
