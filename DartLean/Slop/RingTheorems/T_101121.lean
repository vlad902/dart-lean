module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.Socle.MaxRingFreeIdeal
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101121` — free ideal ring (right) ∧ max ring (left) ⟹ simple

**Proof** (`DartLean/Slop/Socle/MaxRingFreeIdeal.lean`): the cross-side case of `T_101120`.  The
lemma of `MaxRingFreeIdeal.lean` (max on either side ⟹ for an ideal `I` and `a ∈ I`,
`a ^ k ∈ I ^ (k + 1)` for some `k`) is side-free in its conclusion, and a basis vector `a` of a
nonzero proper ideal that is free as a right module has `a ^ k ∉ I ^ (k + 1)` for all `k`.
So `R` is simple.

**Strengthening.**  As for `T_101120`: only freeness of the two-sided ideals is used (IBN only for
`Nontrivial R`).  No literature source was found; this project's own proof.

The mirror `T_101121_mirror` is `2:93 ∧ 3:148 ⟹ 0:3`.
-/

variable {R : Type u} [Ring R]

/-- **T_101121** (matching `T_101121/LOG.yaml`, side codes `3:93 ∧ 2:148 ⟹ 0:3`):
*free ideal ring on the right ∧ max ring on the left ⟹ simple.* -/
@[dart_ring_theorem]
theorem T_101121 : P_93.right R ∧ P_148.left R → P_3 R := by
  rintro ⟨⟨hfree, hibn⟩, hmax⟩
  have : InvariantBasisNumber Rᵐᵒᵖ := hibn
  have : Nontrivial R := (MulOpposite.unop_injective (α := R)).nontrivial
  exact MaxRingPRU.isSimpleRing_of_free_right (fun J => hfree J.asIdeal) (Or.inl hmax)

/-- **T_101121, mirror** (`2:93 ∧ 3:148 ⟹ 0:3`):
*free ideal ring on the left ∧ max ring on the right ⟹ simple.* -/
theorem T_101121_mirror : P_93.left R ∧ P_148.right R → P_3 R := by
  rintro ⟨⟨hfree, hibn⟩, hmax⟩
  have : InvariantBasisNumber R := hibn
  exact MaxRingPRU.isSimpleRing_of_free_left (fun J => hfree J.asIdeal) (Or.inr hmax)

end DartLean
