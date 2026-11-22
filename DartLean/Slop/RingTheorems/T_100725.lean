module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100725` — uniform ∧ nonzero socle ⟹ finitely cogenerated (same side)

**Proof.**  This project's own argument (it is the
standard fact that a uniform module with nonzero socle has simple essential socle).  A nonzero
socle contains a minimal left ideal `S`.  In a uniform ring every nonzero left ideal `I` meets
`S`, so `S ≤ I` by minimality.  Hence if a family of left ideals has zero intersection, one of
its members is already `0` (otherwise `S` would lie in the intersection): a one-element
subfamily suffices.  The mirror `T_100725_right` is the same statement for `Rᵐᵒᵖ`.
-/

variable {R : Type u} [Ring R]

/-- In a left uniform ring with nonzero left socle, some minimal left ideal lies in every nonzero
left ideal. -/
theorem exists_isAtom_le_of_P_105_of_P_100 (h105 : P_105.toPred R) (h100 : P_100.toPred R) :
    ∃ S : Ideal R, IsAtom S ∧ ∀ I : Ideal R, I ≠ ⊥ → S ≤ I := by
  obtain ⟨-, hu⟩ := h105
  have h100' : Ring.socle R ≠ ⊥ := h100
  rw [socle_eq_sSup_atoms] at h100'
  obtain ⟨S, hS, -⟩ : ∃ S ∈ {p : Ideal R | IsAtom p}, S ≠ ⊥ := by
    by_contra! h
    exact h100' (sSup_eq_bot.mpr h)
  refine ⟨S, hS, fun I hI => ?_⟩
  rcases hS.le_iff.mp (inf_le_left : S ⊓ I ≤ S) with h | h
  · exact absurd h (hu S I hS.1 hI)
  · exact h ▸ inf_le_right

/-- **T_100725** (matching `T_100725/LOG.yaml`, side codes `2:105 ∧ 2:100 ⟹ 2:103`):
*left uniform ∧ nonzero left socle ⟹ left finitely cogenerated.* -/
@[dart_ring_theorem]
theorem T_100725 : P_105.left R ∧ P_100.left R → P_103.left R := by
  rintro ⟨h105, h100⟩ ι N hN
  obtain ⟨S, hS, hle⟩ := exists_isAtom_le_of_P_105_of_P_100 h105 h100
  by_cases h : ∃ i, N i = ⊥
  · obtain ⟨i, hi⟩ := h
    exact ⟨{i}, by simpa using hi⟩
  · push Not at h
    exact absurd (eq_bot_iff.mpr (hN ▸ le_iInf fun i => hle (N i) (h i))) hS.1

/-- **T_100725, mirror** (side codes `3:105 ∧ 3:100 ⟹ 3:103`). -/
theorem T_100725_right : P_105.right R ∧ P_100.right R → P_103.right R :=
  T_100725 (R := Rᵐᵒᵖ)

end DartLean
