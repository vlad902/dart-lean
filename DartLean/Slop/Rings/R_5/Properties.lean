module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_5.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_5.Dimension
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.PI.PIModuleFinite
public import DartLean.RingProperties.P_2.Def

@[expose] public section

/-! # `R_5`: ring-property facts

Proofs of `P_m` facts about `R_5` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem not_P_1_R_5 : ¬ P_1 R_5 := by
  dsimp [P_1, R_5]
  intro h
  have := h.is_comm.comm (⟨0,1,0,0⟩ : Quaternion ℝ) (⟨0,0,1,0⟩ : Quaternion ℝ)
  change (⟨0,1,0,0⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) * ⟨0,0,1,0⟩
      = (⟨0,0,1,0⟩ : QuaternionAlgebra ℝ (-1) 0 (-1)) * ⟨0,1,0,0⟩ at this
  simp [QuaternionAlgebra.ext_iff] at this
  norm_num at this

end

section

/-- **`PROP_000051` (polynomial identity) holds for `RING_000005`** (Hamilton's quaternions `ℍ`),
DART's `has_on_left = true` (a symmetric property).

DART's reason cites Kaplansky and guesses the identity `z(xy-yx)^2 = (xy-yx)^2 z`.  Nothing that
specific is needed: `ℍ` is `4`-dimensional over its centre `ℝ`, and a ring that is module-finite
over a central commutative subring satisfies the standard identity `s_{k+1}` for `k` the size of a
generating set (`P51.P_51_of_moduleFinite`, i.e. `P51.P_51_of_span`). -/
@[dart_ring_property]
theorem P_51_R_5 : P_51 R_5 := P51.P_51_of_moduleFinite ℝ (Quaternion ℝ)

end

section

@[dart_ring_property]
theorem not_P_149_R_5 : ¬ P_149 R_5 := by
  dsimp [P_149]
  rw [← Cardinal.mk_le_aleph0_iff, R_5_card_eq]
  exact not_le.mpr Cardinal.aleph0_lt_continuum

end

section

@[dart_ring_property]
theorem P_163_R_5 : P_163 R_5 := by
  dsimp [P_163, R_5]
  exact ⟨inferInstance⟩

end

/-- **`PROP_000002` (division ring) for `RING_000005`**. -/
@[dart_ring_property]
theorem P_2_R_5 : P_2 R_5 :=
  ⟨inferInstance, fun _ h => isUnit_iff_ne_zero.mpr h⟩

end DartLean
