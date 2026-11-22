module

public import DartLean.RingProperties.P_151.Def
public import DartLean.Slop.Rings.R_11.Def
public import DartLean.RingProperties.P_3.Def
public import Mathlib.RingTheory.SimpleRing.Matrix
public import DartLean.RingProperties.P_43.Def

@[expose] public section

/-! # `R_11`: ring-property facts

Proofs of `P_m` facts about `R_11` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000003` (simple) holds for `RING_000011`**: `Mₙ(F₂)` is a simple ring, `F₂` being a
field (`DivisionRing.isSimpleRing`) and matrix rings over a simple ring being simple
(`IsSimpleRing.matrix`). `P_3` is a `SymmetricRingProperty`, so this covers both recorded sides.
-/
@[dart_ring_property]
theorem P_3_R_11 (prm : R_11.Param) : P_3 (R_11 prm) :=
  (inferInstance : IsSimpleRing (Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)))

end

section

/-- **`RING_000011` is finite (`PROP_000043`).**  `M_n(F_2)` is a Pi type of `ZMod 2`s. -/
@[dart_ring_property]
theorem P_43_R_11 (prm : R_11.Param) : P_43 (R_11 prm) := by
  dsimp [P_43, R_11]
  infer_instance

end

section

/-- `M_n(F₂)` (`n ≥ 2`) is not periodic (`PROP_000151`): the matrix unit `E₀₁` is a nonzero
square-zero element, so `E₀₁ ^ k = 0 ≠ E₀₁` for every `k > 1`. -/
@[dart_ring_property]
theorem not_P_151_R_11 (prm : R_11.Param) : ¬ P_151 (R_11 prm) := by
  have h1 := prm.one_lt_n
  let i0 : Fin prm.n := ⟨0, by omega⟩
  let i1 : Fin prm.n := ⟨1, h1⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  intro h
  obtain ⟨k, hk, heq⟩ := h (Matrix.single i0 i1 (1 : ZMod 2) : R_11 prm)
  have hsq : (Matrix.single i0 i1 (1 : ZMod 2)) * Matrix.single i0 i1 (1 : ZMod 2) = 0 :=
    Matrix.single_mul_single_of_ne (h := hne) ..
  have hk' : k = 2 + (k - 2) := by omega
  have hzero : (Matrix.single i0 i1 (1 : ZMod 2) : R_11 prm) ^ k = 0 := by
    rw [hk', pow_add, pow_two]
    change (Matrix.single i0 i1 (1 : ZMod 2) * Matrix.single i0 i1 (1 : ZMod 2) : R_11 prm) * _ = 0
    rw [hsq, zero_mul]
  rw [hzero] at heq
  have := congrFun (congrFun heq i0) i1
  simp at this

end

end DartLean
