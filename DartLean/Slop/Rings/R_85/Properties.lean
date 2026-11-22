module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_85.Def
public import DartLean.Slop.Rings.R_85.Dimension
public import DartLean.Slop.Fields.OrderedFieldProperties
public import DartLean.RingProperties.P_60.Def

@[expose] public section

/-! # `R_85`: ring-property facts

Proofs of `P_m` facts about `R_85` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℚ_[2]` is not quadratically closed: `2` has no square root, since a root `z` would satisfy
`2 * z.valuation = (2 : ℚ_[2]).valuation = 1`, impossible for an integer valuation.  (This is
DART's own reason: "$p$ cannot have a square root, because it would have $p$-adic valuation
$1/2$".) -/
@[dart_ring_property]
theorem not_P_57_R_85 : ¬ P_57 R_85 := by
  refine not_P_57_of_ne_mul_self (R := R_85) (2 : R_85) fun z hz => ?_
  have hz' : (z : ℚ_[2]) ^ 2 = (2 : ℚ_[2]) := by rw [sq]; exact hz.symm
  have h1 : z.valuation * 2 = 1 := by
    have := congrArg Padic.valuation hz'
    rw [Padic.valuation_pow] at this
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.valuation_natCast] at this
    simp at this
    omega
  omega

end

section

@[dart_ring_property]
theorem P_60_R_85 : P_60 R_85 := by
  dsimp [P_60, R_85]
  exact ⟨Field.toIsField R_85, inferInstance⟩

end

section

@[dart_ring_property]
theorem not_P_149_R_85 : ¬ P_149 R_85 := by
  dsimp [P_149]
  intro h
  have := Cardinal.mk_le_aleph0_iff.mpr h
  rw [R_85_card_eq] at this
  exact absurd this (not_le.mpr Cardinal.aleph0_lt_continuum)

end

end DartLean
