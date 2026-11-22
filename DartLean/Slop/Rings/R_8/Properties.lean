module

public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.Rings.R_8.Def
public import DartLean.Slop.Fields.OrderedFieldProperties
public import Mathlib.FieldTheory.Finite.Basic
public import DartLean.RingProperties.P_2.Def

@[expose] public section

/-! # `R_8`: ring-property facts

Proofs of `P_m` facts about `R_8` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`RING_000008` is finite (`PROP_000043`).**  `ℤ/(p)` for a prime `p`. -/
@[dart_ring_property]
theorem P_43_R_8 (prm : R_8.Param) : P_43 (R_8 prm) := by
  dsimp [P_43, R_8]
  infer_instance

end

section

/-- `R_8 = ZMod p` is **not** quadratically closed (`PROP_000057`): since `p` is odd,
`FiniteField.exists_nonsquare` produces an element that is not a square. -/
@[dart_ring_property]
theorem not_P_57_R_8 (prm : R_8.Param) : ¬ P_57 (R_8 prm) := by
  have : NeZero prm.p := ⟨prm.prime.pos.ne'⟩
  have hfin : Finite (R_8 prm) := inferInstanceAs (Finite (ZMod prm.p))
  have hchar : ringChar (R_8 prm) ≠ 2 := by
    change ringChar (ZMod prm.p) ≠ 2
    rw [ZMod.ringChar_zmod_n]
    intro h
    obtain ⟨k, hk⟩ := prm.odd
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := R_8 prm) hchar
  exact not_P_57_of_ne_mul_self a fun y hy => ha ⟨y, hy⟩

end

/-- **`PROP_000002` (division ring) for `RING_000008`**. -/
@[dart_ring_property]
theorem P_2_R_8 (prm : R_8.Param) : P_2 (R_8 prm) :=
  ⟨inferInstance, fun _ h => isUnit_iff_ne_zero.mpr h⟩

end DartLean
