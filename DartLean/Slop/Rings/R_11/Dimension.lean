module

public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Matrix.MatrixColumnLength
public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingTheorems.T_109
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingTheorems.T_156
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_572
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.Rings.R_11.Properties
public import DartLean.Slop.RingTheorems.T_545

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `2^{n²}` for `RING_000011`.**  `M_n(F_2)` is, on the nose,
`Fin n → Fin n → ZMod 2`, so `Fintype.card` is `(2^n)^n = 2^(n·n) = 2^(n²)` by
`Fintype.card_fun` applied twice. -/
@[dart_ring_fact]
theorem R_11_card_eq (prm : R_11.Param) : Cardinal.mk (R_11 prm) = 2 ^ prm.n ^ 2 := by
  rw [show (R_11 prm : Type) = Matrix (Fin prm.n) (Fin prm.n) (ZMod 2) from rfl]
  have hcard : Fintype.card (Matrix (Fin prm.n) (Fin prm.n) (ZMod 2)) = 2 ^ prm.n ^ 2 := by
    change Fintype.card (Fin prm.n → Fin prm.n → ZMod 2) = 2 ^ prm.n ^ 2
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, sq]
  rw [Cardinal.mk_fintype, hcard]
  simp

/-- **DART's recorded right composition length `n` for `RING_000011`.** -/
@[dart_ring_fact]
theorem R_11_length_op_eq (prm : R_11.Param) :
    Module.length (R_11 prm)ᵐᵒᵖ (R_11 prm)ᵐᵒᵖ = prm.n := by
  have : NeZero prm.n := ⟨by have := prm.one_lt_n; omega⟩
  change Module.length (Matrix (Fin prm.n) (Fin prm.n) (ZMod 2))ᵐᵒᵖ
    (Matrix (Fin prm.n) (Fin prm.n) (ZMod 2))ᵐᵒᵖ = prm.n
  exact length_matrix_op_eq_of_field

/-! # `DIM_000006` (uniform dimension) for `RING_000011`

`R_11` (Mₙ(𝔽₂)) is semisimple, so its uniform dimension on each side is its composition length
(`T_545`, DaRT's `LOG_000545`). -/

end DartLean
