module

public import DartLean.Slop.Rings.R_228.DorrohProperties
public import DartLean.Slop.Rings.R_229.Def
public import DartLean.Slop.Rings.R_229.Subsets
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_139.Meta

@[expose] public section

/-! # `R_229`: ring-property facts

Most of these are the case `D = ℚ` of the results on `R_221.DorrohExt D` in
`DartLean/Slop/Rings/R_228/DorrohProperties.lean`. -/

namespace DartLean

open R_221

/-- `RING_000229` is Bézout (`PROP_000067`). -/
@[dart_ring_property]
theorem P_67_left_R_229 : P_67.left R_229 := DorrohExt.isBezout (D := ℚ)

/-- `RING_000229` is semihereditary (`PROP_000071`). -/
@[dart_ring_property]
theorem P_71_left_R_229 : P_71.left R_229 := DorrohExt.P_71_left (D := ℚ)

/-- `RING_000229` is not hereditary (`PROP_000070`). -/
@[dart_ring_property]
theorem not_P_70_left_R_229 : ¬ P_70.left R_229 := DorrohExt.not_P_70_left (D := ℚ)

/-- `RING_000229` is a Jacobson ring (`PROP_000125`). -/
@[dart_ring_property]
theorem P_125_R_229 : P_125 R_229 := DorrohExt.P_125_of_isJacobsonRing (D := ℚ)

/-- `RING_000229` is universally Japanese (`PROP_000139`). -/
@[dart_ring_property]
theorem P_139_R_229 : P_139 R_229 :=
  DorrohExt.P_139_of_P_139 (P_139_of_field ℚ)

/-- `RING_000229` is J-1 (`PROP_000141`): every localization at a prime is regular. -/
@[dart_ring_property]
theorem P_141_R_229 : P_141 R_229 := DorrohExt.P_141_of_isPrincipalIdealRing (D := ℚ)

/-- `RING_000229` has essential socle (`PROP_000101`): if `x i ≠ 0` then multiplying `x` by the
`i`-th coordinate idempotent gives a nonzero element of `⊕ ℚ`. -/
@[dart_ring_property]
theorem P_101_left_R_229 : P_101.left R_229 := by
  intro K hK hcon
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨i, hi⟩ := DorrohExt.exists_ev_ne_zero (D := ℚ) hx0
  have hK' : DorrohExt.single i (DorrohExt.ev i x * 1) ∈ K := by
    rw [← DorrohExt.mul_single]
    exact Ideal.mul_mem_right _ K hxK
  have hS : DorrohExt.single i (DorrohExt.ev i x * 1) ∈ Ring.socle R_229 := by
    rw [← SetLike.mem_coe, R_229_socle_eq]
    exact ⟨_, rfl⟩
  have hmem : DorrohExt.single i (DorrohExt.ev i x * 1) ∈ Ring.socle R_229 ⊓ K := ⟨hS, hK'⟩
  rw [hcon, Submodule.mem_bot, mul_one] at hmem
  exact hi (DorrohExt.single_eq_zero_iff.mp hmem)

end DartLean
