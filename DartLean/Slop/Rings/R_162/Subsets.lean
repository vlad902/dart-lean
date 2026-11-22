module

public import DartLean.Slop.Rings.R_162.Properties
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_162.RankCompletion
public import DartLean.Slop.Regular.RankFunctionUnits
public import DartLean.Slop.Regular.RankFunctionIdempotents

@[expose] public section

namespace DartLean

/-- `R_162` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_162_zeroDivisors_eq (prm : R_162.Param) : zeroDivisors (R_162 prm) = (units (R_162 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_162 prm)

/-- The rank function of `R_162 prm ≅ Ŝ` (`R_162.Param.hatEquiv`): the continuous extension
`N̂` of `x ↦ D (LP x)` from the AW\*-factor `S`, `D` its dimension function. -/
noncomputable def R_162.N (prm : R_162.Param) (x : R_162 prm) : ℝ :=
  prm.baerDimData.hatRank (prm.hatEquiv.symm x)

/-- **Units** of `R_162`: the elements of full rank, `N x = 1`
(`PseudoRankFunction.isUnit_iff_eq_one`). -/
theorem R_162_mem_units_iff (prm : R_162.Param) (x : R_162 prm) :
    x ∈ units (R_162 prm) ↔ R_162.N prm x = 1 := by
  change IsUnit x ↔ _
  rw [← isUnit_map_iff prm.hatEquiv.symm x]
  exact PseudoRankFunction.isUnit_iff_eq_one prm.baerDimData.isRankFunction_hatRankFunction
    prm.isVonNeumannRegular_hat _

/-- `units (R_162 prm)` as a set (`R_162_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_162_units_eq (prm : R_162.Param) :
    (units (R_162 prm) : Set (R_162 prm)) = {x : R_162 prm | R_162.N prm x = 1} :=
  Set.ext fun y => R_162_mem_units_iff (x := y)

/-- **Idempotents** of `R_162`: the `x` with `N x + N (1 - x) = 1`
(`PseudoRankFunction.isIdempotentElem_iff`). -/
theorem R_162_mem_idempotents_iff (prm : R_162.Param) (x : R_162 prm) :
    x ∈ idempotents (R_162 prm) ↔ R_162.N prm x + R_162.N prm (1 - x) = 1 := by
  change IsIdempotentElem x ↔ _
  have h : IsIdempotentElem x ↔ IsIdempotentElem (prm.hatEquiv.symm x) := by
    simp only [IsIdempotentElem, ← map_mul, EquivLike.apply_eq_iff_eq]
  rw [h, R_162.N, R_162.N, map_sub, map_one]
  exact PseudoRankFunction.isIdempotentElem_iff prm.baerDimData.isRankFunction_hatRankFunction
    prm.isVonNeumannRegular_hat _

/-- `idempotents (R_162 prm)` as a set (`R_162_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_162_idempotents_eq (prm : R_162.Param) :
    (idempotents (R_162 prm) : Set (R_162 prm)) =
      {x : R_162 prm | R_162.N prm x + R_162.N prm (1 - x) = 1} :=
  Set.ext fun y => R_162_mem_idempotents_iff (x := y)

end DartLean
