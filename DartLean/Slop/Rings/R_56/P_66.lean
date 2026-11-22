module

public import DartLean.Slop.Rings.R_56.SOpNoetherian
public import DartLean.Slop.OreExtension.SkewPolynomialPID
public import DartLean.Slop.Rings.R_56.TrivSqZeroExtRightIdeals
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Rings.R_56.Basic

@[expose] public section

/-! # `RING_000056` is a right principal ideal ring

`S = D ⊗_F F(x)` is a central localization of `D[x]` (`exists_mul_mem_range`), and `D[x]` is a
right PID (division with remainder), so `S` is a right PID
(`isPrincipalIdealRing_of_mul_central_unit_mem_range`, read in `Sᵐᵒᵖ`).  A nonzero right ideal of
`R = T(S, D)` contains `0 ⊕ D` and is `I₀ ⊕ D = (s, 0) R` for `I₀ = sS`, since `γ(s) D = D`;
`0 ⊕ D = (0, 1) R` (`isPrincipalIdealRing_op_trivSqZeroExt`).
-/

open Polynomial TensorProduct

namespace DartLean

universe u

open MulOpposite

namespace R_56

variable (prm : R_56.Param.{u})

/-- `S = D ⊗_F F(x)` is a right principal ideal ring. -/
instance isPrincipalIdealRing_op_S : IsPrincipalIdealRing (S prm)ᵐᵒᵖ := by
  have : IsPrincipalIdealRing prm.Dᵐᵒᵖ[X] := Polynomial.isPrincipalIdealRing prm.Dᵐᵒᵖ
  refine isPrincipalIdealRing_of_mul_central_unit_mem_range (polyOp prm) fun t => ?_
  obtain ⟨q, hq, hmem⟩ := exists_mul_mem_range prm t.unop
  have hq' : algebraMap prm.F[X] (RatFunc prm.F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  refine ⟨op ((1 : prm.D) ⊗ₜ algebraMap prm.F[X] (RatFunc prm.F) q),
    op ((1 : prm.D) ⊗ₜ (algebraMap prm.F[X] (RatFunc prm.F) q)⁻¹), ?_, fun z => ?_, hmem⟩
  · apply unop_injective
    simp [mul_inv_cancel₀ hq', Algebra.TensorProduct.one_def]
  · apply unop_injective
    simp only [unop_mul, unop_op]
    exact (one_tmul_mul_comm prm _ _).symm

end R_56

/-- **`RING_000056` is a right principal ideal ring** (`PROP_000066`, `has:3`). -/
@[dart_ring_property]
theorem P_66_right_R_56 (prm : R_56.Param.{u}) : P_66.right (R_56 prm) :=
  isPrincipalIdealRing_op_trivSqZeroExt (R_56.isSimpleModule_op_D prm)

end DartLean
