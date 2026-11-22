module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_77.Def

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000026`: "ring is semisimple ===> ring is serial on the left and right".

Per this repo's left-handed convention `P_77` is *left* serial; the right-handed statement
follows by instantiating this theorem at `Rᵐᵒᵖ` (which is semisimple whenever `R` is, since
`P_5` is a `SymmetricRingProperty`).

A semisimple ring decomposes as an internal direct sum of *simple* left ideals
(`IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top`), and a simple module is
trivially uniserial: its only submodules are `⊥` and itself, which are comparable. -/
@[dart_ring_theorem]
theorem T_26 : P_5 R → P_77.left R ∧ P_77.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_5, P_77, RingProperty.left]
  intro _
  obtain ⟨s, hindep, hsup, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R R
  refine ⟨↥s, Subtype.val, (sSupIndep_iff s).mp hindep, ?_, ?_⟩
  · rw [← sSup_eq_iSup']; exact hsup
  · rintro ⟨p, hp⟩ J K hJ hK
    have hatom : IsAtom p := isSimpleModule_iff_isAtom.mp (hsimple p hp)
    -- `J` and `K` are each either `⊥` or all of `p`, hence comparable.
    rcases eq_or_lt_of_le hJ with rfl | hJlt
    · exact Or.inr hK
    · exact Or.inl ((hatom.2 J hJlt).symm ▸ bot_le)

end DartLean
