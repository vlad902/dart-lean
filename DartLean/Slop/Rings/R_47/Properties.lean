module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_47.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_47.Dimension
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Divisibility.ChainRingBezout
public import DartLean.Slop.Rings.R_47.Structure
public import DartLean.Slop.Divisibility.BezoutCoherent

@[expose] public section

/-! # `R_47`: ring-property facts

Proofs of `P_m` facts about `R_47` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_47 : P_1 R_47 := by
  dsimp [P_1, R_47]
  infer_instance

end

section

/-- An element of `R_47` with nonzero residue is a unit: it is a unit scalar plus a nilpotent. -/
theorem isUnit_of_ε_47_ne_zero {z : R_47} (hz : ε_47 z ≠ 0) : IsUnit z := by
  have hcu : IsUnit (π_47 (AddMonoidAlgebra.single 0 (ε_47 z))) := by
    refine IsUnit.of_mul_eq_one (π_47 (AddMonoidAlgebra.single 0 (ε_47 z)⁻¹)) ?_
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, mul_inv_cancel₀ hz,
      ← AddMonoidAlgebra.one_def, map_one]
  have hn : IsNilpotent (z - π_47 (AddMonoidAlgebra.single 0 (ε_47 z))) := by
    refine R_47_isNilpotent_of_ε_eq_zero ?_
    rw [map_sub, ε_47_π, ε_S_single]
    simp
  have := hn.isUnit_add_left_of_commute hcu (Commute.all _ _)
  simpa using this

@[dart_ring_property]
theorem P_23_R_47 : P_23 R_47 := by
  dsimp [P_23]
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases h : ε_47 a = 0
  · refine Or.inr (isUnit_of_ε_47_ne_zero ?_)
    rw [map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl (isUnit_of_ε_47_ne_zero h)

end

section

/-! ### `RING_000047` is coherent (`PROP_000087`, recorded **true** on the left)

DART's reason: *"The f.g. ideals are principal, and `ann(T^q) = (T^{1-q})` is also principal."*
Both halves are available: `R_47` is a chain ring, hence Bézout
(`isBezout_of_preValuationRing`), and `ann_x47` computes every element-annihilator as the
principal ideal `(x^{1-a})` (`fg_ann_R_47`).  `coherent_of_isBezout_of_fg_annihilator` is exactly
that reason as a lemma. -/

@[dart_ring_property]
theorem P_87_left_R_47 : P_87.left R_47 := by
  have := preValuationRing_R_47
  have := isBezout_of_preValuationRing (R := R_47)
  exact coherent_of_isBezout_of_fg_annihilator fg_ann_R_47

end

section

@[dart_ring_property]
theorem P_149_R_47 : P_149 R_47 := by
  dsimp [P_149]
  rw [← Cardinal.mk_le_aleph0_iff, R_47_card_eq]

end

end DartLean
