module

public import DartLean.Slop.Rings.R_161.Properties
public import DartLean.Slop.Rings.R_161.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Regular.RankFunctionUnits
public import DartLean.Slop.Regular.RankFunctionIdempotents

@[expose] public section

namespace DartLean

/-- `R_161` is von Neumann regular, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_161_zeroDivisors_eq (prm : R_161.Param) : zeroDivisors (R_161 prm) = (units (R_161 prm))ᶜ :=
  zeroDivisors_eq_compl_units_of_vnr (P_14_R_161 prm)

/-- **Units** of `R_161`: the elements of full rank, `N x = 1` (von Neumann's normalized rank /
the rank-metric completion's rank function; Goodearl, *Von Neumann Regular Rings*, ch. 16, 19.6). -/
theorem R_161_mem_units_iff (prm : R_161.Param) (x : R_161 prm) :
    x ∈ units (R_161 prm) ↔ R_161.N prm x = 1 := by
  change IsUnit x ↔ _
  rw [← isUnit_unop]
  exact PseudoRankFunction.isUnit_iff_eq_one (RankCompletion.NCRank_isRankFunction prm.k prm.D)
    (RankCompletion.isVonNeumannRegular_RC prm.k prm.D) _

/-- `units (R_161 prm)` as a set (`R_161_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_161_units_eq (prm : R_161.Param) :
    (units (R_161 prm) : Set (R_161 prm)) = {x : R_161 prm | R_161.N prm x = 1} :=
  Set.ext fun y => R_161_mem_units_iff (x := y)

/-- **Idempotents** of `R_161`: the `x` with `N x + N (1 - x) = 1`, `N` the normalized rank (in
`M_n(D)` this is the rank identity `rk A + rk (1 - A) = n + rk (A - A²)`;
`PseudoRankFunction.isIdempotentElem_iff`). -/
theorem R_161_mem_idempotents_iff (prm : R_161.Param) (x : R_161 prm) :
    x ∈ idempotents (R_161 prm) ↔ R_161.N prm x + R_161.N prm (1 - x) = 1 := by
  change IsIdempotentElem x ↔ _
  have h : IsIdempotentElem x ↔ IsIdempotentElem (MulOpposite.unop x) := by
    simp only [IsIdempotentElem, ← MulOpposite.unop_mul, MulOpposite.unop_inj]
  rw [h]
  exact PseudoRankFunction.isIdempotentElem_iff (RankCompletion.NCRank_isRankFunction prm.k prm.D)
    (RankCompletion.isVonNeumannRegular_RC prm.k prm.D) _

/-- `idempotents (R_161 prm)` as a set (`R_161_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_161_idempotents_eq (prm : R_161.Param) :
    (idempotents (R_161 prm) : Set (R_161 prm)) =
      {x : R_161 prm | R_161.N prm x + R_161.N prm (1 - x) = 1} :=
  Set.ext fun y => R_161_mem_idempotents_iff (x := y)

end DartLean
