module

public import DartLean.Slop.Rings.R_126.P_64
public import DartLean.Slop.ChainConditions.UniformDimConstructions

@[expose] public section

namespace DartLean

/-! # Right uniform dimension of `R_126 = [[ℤ, S/M], [0, S]]`: `2`

`S = A₁(ℚ)` is a right Noetherian domain, hence right uniform; `S/M` is a simple right
`S`-module; and no nonzero integer kills `S/M` (it is a unit of `S`, and `M ≠ S`).  So the two
rows of `R_126` are uniform right ideals.  (The left uniform dimension is infinite.) -/

namespace R_126

open MulOpposite

/-- `R_126` is literally the triangular ring `Triangular ℤ R_66 (S/M)`. -/
noncomputable def toTri (prm : R_126.Param) : R_126 prm ≃+* Triangular ℤ R_66 (R_126N prm) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isUniform_S_op : IsUniformSubmodule (⊤ : Submodule R_66ᵐᵒᵖ R_66ᵐᵒᵖ) := by
  have : IsDomain R_66 := R_66_isDomain
  have : IsNoetherianRing R_66ᵐᵒᵖ := R_66_isNoetherianRing_op
  exact UDC.isUniform_top_of_isNoetherian_domain R_66ᵐᵒᵖ

theorem isUniform_N (prm : R_126.Param) :
    IsUniformSubmodule (⊤ : Submodule R_66ᵐᵒᵖ (R_126N prm)) := by
  have := R_126N_isSimpleModule_op prm
  exact isUniformSubmodule_top_of_isSimpleModule

theorem int_smul_ne_zero (prm : R_126.Param) {a : ℤ} (ha : a ≠ 0) :
    ∃ n : R_126N prm, a • n ≠ 0 := by
  refine ⟨Submodule.Quotient.mk 1, fun h => ?_⟩
  have hunit : IsUnit ((a : R_66ᵐᵒᵖ)) := by
    have h1 : IsUnit (algebraMap ℚ R_66 (a : ℚ)) :=
      (IsUnit.mk0 _ (by exact_mod_cast ha)).map (algebraMap ℚ R_66)
    rw [map_intCast] at h1
    have h2 := h1.op
    rwa [op_intCast] at h2
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, zsmul_eq_mul, mul_one] at h
  exact (R_126M_isMaximal prm).ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)

end R_126

end DartLean
