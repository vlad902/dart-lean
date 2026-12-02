module

public import DartLean.RingProperties.P_4.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Regular.BaerRegularDedekindFiniteHelpers
public import Mathlib.RingTheory.SimpleRing.Field

@[expose] public section

/-! # Regularity and Baer annihilators in simple Artinian rings -/

namespace DartLean.BaerRegularDF

variable {R : Type*} [Ring R]

theorem of_P_4 (h4 : P_4 R) : P_38 R ∧ P_14 R ∧ P_7 R ∧ P_41 R ∧ P_100.left R := by
  obtain ⟨hs, ha⟩ := h4
  have : IsSemisimpleRing R := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr ha
  refine ⟨?_, isVonNeumannRegular_of_isSemisimpleRing R, fun X => exists_isCompl _,
    (inferInstance : IsDedekindFiniteMonoid R), ?_⟩
  · intro e he hcen
    let : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
    have hc : e ∈ Subring.center R := Subring.mem_center_iff.mpr fun g => (hcen g).symm
    have hmul : (⟨e, hc⟩ : Subring.center R) * (1 - ⟨e, hc⟩) = 0 := by
      apply Subtype.ext
      change e * (1 - e) = 0
      rw [mul_sub, mul_one, he.eq, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · left; exact congrArg Subtype.val h
    · right
      have := congrArg Subtype.val (sub_eq_zero.mp h)
      exact this.symm
  · change Ring.socle R ≠ ⊥
    rw [(socle_eq_top_iff_isSemisimpleRing R).mpr this]
    exact top_ne_bot

end DartLean.BaerRegularDF
