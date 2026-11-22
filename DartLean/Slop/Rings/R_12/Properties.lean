module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_12.Dimension
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_12.Def
public import DartLean.RingProperties.P_2.Def

@[expose] public section

/-! # `R_12`: ring-property facts

Proofs of `P_m` facts about `R_12` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000002` (division ring) fails for `RING_000012`**: `Mₙ(ℚ)`, `n > 1`, has the nonzero
square-zero matrix unit `E_{12}`, which cannot be a unit (a unit `a` with `a * a = 0` forces
`a = 0` by left-cancelling). -/
@[dart_ring_property]
theorem not_P_2_R_12 (prm : R_12.Param) : ¬ P_2 (R_12 prm) := by
  dsimp [P_2, R_12, IsDivisionRing]
  rintro ⟨-, h⟩
  set i0 : Fin prm.n := ⟨0, by have := prm.one_lt_n; omega⟩ with hi0
  set i1 : Fin prm.n := ⟨1, by have := prm.one_lt_n; omega⟩ with hi1
  have hne : i1 ≠ i0 := by
    intro heq
    have hval : (i1 : ℕ) = (i0 : ℕ) := congrArg Fin.val heq
    simp [hi0, hi1] at hval
  set e01 : Matrix (Fin prm.n) (Fin prm.n) ℚ := Matrix.single i0 i1 1 with he01
  have h0101 : e01 * e01 = 0 := by rw [he01]; exact Matrix.single_mul_single_of_ne _ _ _ _ hne _
  have hne0 : e01 ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 i0) i1
    simp [he01] at this
  exact hne0 ((h e01 hne0).mul_left_cancel (h0101.trans (mul_zero e01).symm))

end

section

/-- **`RING_000012` is countable (`PROP_000149`).** -/
@[dart_ring_property]
theorem P_149_R_12 (prm : R_12.Param) : P_149 (R_12 prm) := by
  dsimp [P_149]
  rw [← Cardinal.mk_le_aleph0_iff, R_12_card_eq]

end

section

/-- **`RING_000012` is involutive (`PROP_000163`)**: transposition.  `ℚ`'s trivial `StarRing`
structure (`Rat.instStarRing`) makes `Matrix.conjTranspose` coincide with plain transpose, and
`Matrix`'s own `StarRing` instance (built from `conjTranspose`) witnesses the anti-automorphism. -/
@[dart_ring_property]
theorem P_163_R_12 (prm : R_12.Param) : P_163 (R_12 prm) := by
  change Nonempty (StarRing (Matrix (Fin prm.n) (Fin prm.n) ℚ))
  exact ⟨inferInstance⟩

end

end DartLean
