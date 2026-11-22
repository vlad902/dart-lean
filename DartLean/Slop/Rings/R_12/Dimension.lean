module

public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Slop.Matrix.MatrixColumnLength
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.Rings.R_12.P_generated
public import DartLean.Slop.RingTheorems.T_545

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `ℵ₀` for `RING_000012`.**  `M_n(ℚ)` is countable (`ℚ` is,
`Fin n` finite) and infinite (embed `ℚ` into a fixed diagonal entry). -/
@[dart_ring_fact]
theorem R_12_card_eq (prm : R_12.Param) : Cardinal.mk (R_12 prm) = Cardinal.aleph0 := by
  have hc : Countable (R_12 prm) := by
    change Countable (Fin prm.n → Fin prm.n → ℚ)
    infer_instance
  have hi : Infinite (R_12 prm) := by
    change Infinite (Matrix (Fin prm.n) (Fin prm.n) ℚ)
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin prm.n))
    refine Infinite.of_injective
      (fun q : ℚ => Matrix.of (fun a b => if a = i ∧ b = i then q else 0)) ?_
    intro q q' h
    simpa using congrFun (congrFun h i) i
  exact Cardinal.mk_eq_aleph0 _

/-- **DART's recorded (left) composition length `n` for `RING_000012`.**  `M_n(ℚ)` is a matrix
ring over the field `ℚ`, so `length_matrix_eq_of_field` (`DartLean/Slop/Matrix/MatrixColumnLength.lean`)
applies directly. -/
@[dart_ring_fact]
theorem R_12_length_eq (prm : R_12.Param) : Module.length (R_12 prm) (R_12 prm) = prm.n := by
  have : NeZero prm.n := ⟨by have := prm.one_lt_n; omega⟩
  change Module.length (Matrix (Fin prm.n) (Fin prm.n) ℚ) (Matrix (Fin prm.n) (Fin prm.n) ℚ)
    = prm.n
  exact length_matrix_eq_of_field

/-- **DART's recorded right composition length `n` for `RING_000012`.** -/
@[dart_ring_fact]
theorem R_12_length_op_eq (prm : R_12.Param) :
    Module.length (R_12 prm)ᵐᵒᵖ (R_12 prm)ᵐᵒᵖ = prm.n := by
  have : NeZero prm.n := ⟨by have := prm.one_lt_n; omega⟩
  change Module.length (Matrix (Fin prm.n) (Fin prm.n) ℚ)ᵐᵒᵖ
    (Matrix (Fin prm.n) (Fin prm.n) ℚ)ᵐᵒᵖ = prm.n
  exact length_matrix_op_eq_of_field

/-! # `DIM_000006` (uniform dimension) for `RING_000012`

`R_12` (Mₙ(ℚ)) is semisimple, so its uniform dimension on each side is its composition length
(`T_545`, DaRT's `LOG_000545`). -/

/-- The left uniform dimension of `R_12` is its composition length. -/
@[dart_ring_fact]
theorem R_12_udim_eq (prm : R_12.Param) : udim (R_12 prm) (R_12 prm) = prm.n := by
  exact_mod_cast (T_545 (P_5_R_12 prm)).symm.trans (R_12_length_eq prm)

/-- The right uniform dimension of `R_12` is its composition length. -/
@[dart_ring_fact]
theorem R_12_udim_op_eq (prm : R_12.Param) : udim (R_12 prm)ᵐᵒᵖ (R_12 prm)ᵐᵒᵖ = prm.n := by
  exact_mod_cast (T_545 (P_5.symmetric (P_5_R_12 prm))).symm.trans (R_12_length_op_eq prm)

end DartLean
