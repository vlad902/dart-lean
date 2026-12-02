module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Socle.DuoSocleMirror

@[expose] public section

/-! # Semi-Noetherianity in a two-sided duo ring

The identification of left and right ideals preserves the maximal proper ideals inside each
nonzero ideal. No published source for this rule was found.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101546 : P_84.left R ∧ P_84.right R ∧ P_176.left R → P_176.right R := by
  rintro ⟨hl, hr, hsn⟩ N hN
  let e := DuoSocle.opIdealOrderIso hl hr
  have hN' : e.symm N ≠ ⊥ := fun h => hN (by simpa using congrArg e h)
  obtain ⟨M, hMN, hMne, hmax⟩ := hsn (e.symm N) hN'
  refine ⟨e M, e.le_symm_apply.mp hMN, ?_, ?_⟩
  · exact fun h => hMne (e.injective (h.trans (e.apply_symm_apply N).symm))
  · intro M' h₁ h₂
    rcases hmax (e.symm M') (e.le_symm_apply.mpr h₁) (e.symm.monotone h₂)
      with h | h
    · exact Or.inl (by simpa using congrArg e h)
    · exact Or.inr (e.symm.injective h)

/-- The opposite-ring form of `T_101546`. -/
theorem T_101546_left : P_84.left R ∧ P_84.right R ∧ P_176.right R → P_176.left R :=
  fun ⟨hl, hr, hsn⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101546 (R := Rᵐᵒᵖ) ⟨hr, (RingProperty.left_iff_right_op R).mp hl, hsn⟩)

end DartLean
