module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_178.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100763` — subdirectly irreducible ∧ left duo ⟹ simple left socle ∧ left finitely cogenerated

**Proof.**  Elementary; no literature source is known.  Let `H` be the least nonzero two-sided ideal (the monolith, `P_178`).  In a left duo
ring (`P_84`) every left ideal is two-sided, so every nonzero left ideal contains `H`.  Hence `H`
is a minimal left ideal, every minimal left ideal equals `H`, and `soc(_R R) = H` is simple.  If
a family of left ideals has zero intersection then one of them is zero (otherwise `H` lies in all
of them), so `R` is left finitely cogenerated.

The hypothesis "left duo" cannot be weakened to "left quasi-duo" (DaRT's `RING_000013`). -/

namespace SIDuo

variable {R : Type u} [Ring R]

/-- In a subdirectly irreducible left duo ring there is a nonzero left ideal `H` contained in
every nonzero left ideal. -/
theorem exists_le_of_P_178_of_P_84 (h178 : P_178 R) (h84 : P_84.left R) :
    ∃ H : Ideal R, H ≠ ⊥ ∧ ∀ L : Ideal R, L ≠ ⊥ → H ≤ L := by
  obtain ⟨I, hI, hmin⟩ := h178
  refine ⟨I.asIdeal, fun h => hI ?_, fun L hL => ?_⟩
  · ext x
    have : x ∈ I.asIdeal ↔ x ∈ (⊥ : Ideal R) := by rw [h]
    simpa using this
  · have := h84 L
    have hL' : L.toTwoSided ≠ ⊥ := by
      intro h
      apply hL
      ext x
      have : x ∈ L.toTwoSided ↔ x ∈ (⊥ : TwoSidedIdeal R) := by rw [h]
      simpa using this
    intro x hx
    have hx' : x ∈ I := by simpa using hx
    exact Ideal.mem_toTwoSided.mp (hmin _ hL' hx')

/-- The left-handed core: simple left socle and left finite cogeneration. -/
theorem P_98_and_P_103_of_le {H : Ideal R} (hH : H ≠ ⊥) (hle : ∀ L : Ideal R, L ≠ ⊥ → H ≤ L) :
    P_98.left R ∧ P_103.left R := by
  have hatom : IsAtom H :=
    ⟨hH, fun K hK => by
      by_contra hK0
      exact (lt_irrefl H) (lt_of_le_of_lt (hle K hK0) hK)⟩
  have hsoc : Ring.socle R = H := by
    apply le_antisymm
    · refine TauCeti.socle_le fun m hm => ?_
      have hm' : IsAtom m := (isSimpleModule_iff_isAtom).mp hm
      rcases hm'.le_iff.mp (hle m hm'.1) with h | h
      · exact absurd h hH
      · exact h.symm.le
    · exact TauCeti.le_socle ((isSimpleModule_iff_isAtom).mpr hatom)
  refine ⟨?_, ?_⟩
  · change IsSimpleModule R (Ring.socle R)
    rw [isSimpleModule_iff_isAtom, hsoc]
    exact hatom
  · intro ι N hN
    by_contra hne
    push Not at hne
    have hall : ∀ i, N i ≠ ⊥ := fun i hi => hne {i} (by simpa using hi)
    exact hH (le_bot_iff.mp (hN ▸ le_iInf fun i => hle _ (hall i)))

end SIDuo

/-- **T_100763** (matching `T_100763/LOG.yaml`, side codes `0 ∧ 2 ⟹ 2 ∧ 2`). -/
@[dart_ring_theorem]
theorem T_100763 {R : Type u} [Ring R] :
    P_178 R ∧ P_84.left R → P_98.left R ∧ P_103.left R := fun ⟨h178, h84⟩ => by
  obtain ⟨H, hH, hle⟩ := SIDuo.exists_le_of_P_178_of_P_84 h178 h84
  exact SIDuo.P_98_and_P_103_of_le hH hle

/-- **T_100763, mirror** (side codes `0 ∧ 3 ⟹ 3 ∧ 3`): *subdirectly irreducible ∧ right duo ⟹ simple
right socle ∧ right finitely cogenerated*. -/
theorem T_100763_right {R : Type u} [Ring R] :
    P_178 R ∧ P_84.right R → P_98.right R ∧ P_103.right R := fun ⟨h178, h84⟩ =>
  DartLean.T_100763 (R := Rᵐᵒᵖ) ⟨P_178.symmetric h178, h84⟩

end DartLean
