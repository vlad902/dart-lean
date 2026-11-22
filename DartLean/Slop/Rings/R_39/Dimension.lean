module

public import DartLean.Slop.Rings.R_39.Def
public import DartLean.Slop.Rings.R_39.P_generated
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.KrullDimZeroNilpotent

@[expose] public section

namespace DartLean

section

variable {prm : R_39.Param}

namespace R_39

/-- The diagonal `A ⊕ S = (S/I) × S` of Chase's triangular ring is **Boolean**, hence von Neumann
regular: both factors are quotients of `S = ∏_{i=1}^∞ 𝔽₂`. -/
theorem diag_vonNeumannRegular (p : (A_39 prm) × S_39) : ∃ q : (A_39 prm) × S_39, p = p * p * q :=
  ⟨1, by rw [mul_one]; exact (Prod.ext (DartLean.A_39_boolean p.1) (DartLean.S_39_boolean p.2)).symm⟩

end R_39

end

section

open Filter Cardinal

variable {prm : R_39.Param}

/-- **DART's recorded cardinality `𝔠` for `RING_000039`.** -/
@[dart_ring_fact]
theorem R_39_card_eq (prm : R_39.Param) : Cardinal.mk (R_39 prm) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have h : Cardinal.mk (R_39 prm) = Cardinal.mk (A_39 prm) * Cardinal.mk S_39 * Cardinal.mk (A_39 prm) := by
      rw [show ((R_39 prm) : Type) = (((A_39 prm) × S_39) × (R_39N prm)) from rfl, Cardinal.mk_prod,
        Cardinal.mk_prod]
      simp [R_39N]
    rw [h, S_39_card_eq]
    calc Cardinal.mk (A_39 prm) * Cardinal.continuum * Cardinal.mk (A_39 prm)
        ≤ Cardinal.continuum * Cardinal.continuum * Cardinal.continuum := by
          gcongr <;> exact A_39_card_le
      _ = Cardinal.continuum := by
          rw [Cardinal.mul_eq_self Cardinal.aleph0_le_continuum,
            Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  · have hinj : Function.Injective (fun b : S_39 => Triangular.mk (0 : (A_39 prm)) b (0 : (R_39N prm))) := by
      intro b b' h
      exact (Triangular.mk_eq_mk_iff.mp h).2.1
    calc Cardinal.continuum = Cardinal.mk S_39 := S_39_card_eq.symm
      _ ≤ Cardinal.mk (R_39 prm) := Cardinal.mk_le_of_injective hinj

/-- DART's `DIM_000001` (classical Krull dimension) for `RING_000039`, Chase's left-not-right
semihereditary ring `[[S/I, S/I], [0, S]]` with `S = ∏_{i=1}^∞ 𝔽₂`: **`0`** on both sides,
recorded by DART as raw input.

`R_39` is **not Artinian on either side**, so `T_544` does not apply.  What does apply is
`ringClassicalKrullDim_trivSqZeroExt_eq_zero`: a triangular ring
`[[A, N], [0, B]] = TrivSqZeroExt (A × B) N` has classical Krull dimension `0` as soon as its
diagonal `A × B` is a commutative von Neumann regular ring, because the off-diagonal ideal is
square-zero (hence inside every prime) and modulo it the ring is commutative and regular — so
every prime two-sided ideal is maximal among two-sided ideals.  Here `A = S/I` is a field
(`I_39_isMaximal`) and `B = S` is Boolean, giving `diag_vonNeumannRegular`.

`R_39` is noncommutative (`R_39_not_forall_mul_comm`), so the statement uses
`ringClassicalKrullDim` — the `Order.krullDim` of the poset of prime **two-sided** ideals, which
`ringClassicalKrullDim_eq_ringKrullDim` shows agrees with Mathlib's commutative-only
`ringKrullDim`. -/
@[dart_ring_fact]
theorem R_39_krullDim_eq (prm : R_39.Param) : ringClassicalKrullDim (R_39 prm) = 0 :=
  ringClassicalKrullDim_trivSqZeroExt_eq_zero ((A_39 prm) × S_39) (TriBimod (A_39 prm) S_39 (R_39N prm))
    R_39.diag_vonNeumannRegular

/-- The same on the right; `ringClassicalKrullDim` is left/right symmetric
(`ringClassicalKrullDim_op`). -/
@[dart_ring_fact]
theorem R_39_krullDim_op_eq (prm : R_39.Param) : ringClassicalKrullDim (R_39 prm)ᵐᵒᵖ = 0 := by
  rw [ringClassicalKrullDim_op]; exact (R_39_krullDim_eq prm)

/-- DART's `DIM_000002` (composition length) for `RING_000039`: `∞`.  `R_39` is not semilocal (`not_P_24_R_39`), and an Artinian ring is semilocal. -/
@[dart_ring_fact]
theorem R_39_length_eq (prm : R_39.Param) : Module.length (R_39 prm) (R_39 prm) = ⊤ :=
  length_self_eq_top_of_not_P_24 (not_P_24_R_39 prm)

/-- DART's `DIM_000002` (composition length) for `RING_000039`, **right** value: `∞`.
`P_24` (semilocal) is symmetric, so the same refutation covers `R_39ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_39_length_op_eq (prm : R_39.Param) : Module.length (R_39 prm)ᵐᵒᵖ (R_39 prm)ᵐᵒᵖ = ⊤ :=
  length_op_eq_top_of_not_P_24 (not_P_24_R_39 prm)

end

end DartLean
