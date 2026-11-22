module

public import DartLean.Slop.Rings.R_110.Properties
public import DartLean.Slop.Rings.R_110.Def
public import DartLean.Slop.Idealization.SkewSquareZeroNilpotents
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.JacobsonKerNil
public import DartLean.Slop.Idealization.SkewSquareZeroSocle

@[expose] public section

namespace DartLean

/-- **Nilpotents** of `k[x; σ]/(x²)` (infinite index): through the pair model, exactly the
elements whose constant coefficient is `0`. -/
theorem R_110_mem_nilpotents_iff (prm : R_110.Param) (x : R_110 prm) :
    x ∈ nilpotents (R_110 prm) ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0 :=
  SkewSquareZero.isNilpotent_iff_fst_eq_zero (R_110EquivOpDual prm) x

/-- `nilpotents (R_110 prm)` as a set (`R_110_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_110_nilpotents_eq (prm : R_110.Param) :
    (nilpotents (R_110 prm) : Set (R_110 prm)) =
      {x : R_110 prm | TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0} :=
  Set.ext fun y => R_110_mem_nilpotents_iff (x := y)

/-- `R_110` is left Artinian, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_110_zeroDivisors_eq (prm : R_110.Param) :
    zeroDivisors (R_110 prm) = (units (R_110 prm))ᶜ := by
  have : IsArtinianRing (R_110 prm) := P_63_left_R_110 prm
  exact zeroDivisors_eq_compl_units_of_artinian

local instance (prm : R_110.Param.{u}) : IsLocalRing (R_110 prm) := P_23_R_110 prm

/-- **The Jacobson radical** of `k[x; σ]/(x²)`: through the pair model, exactly the nilpotents
(the elements whose constant coefficient is `0`). -/
theorem R_110_mem_jacobson_iff (prm : R_110.Param) (x : R_110 prm) :
    x ∈ Ring.jacobson (R_110 prm) ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0 :=
  SkewSquareZero.mem_jacobson_iff_fst_eq_zero (R_110EquivOpDual prm) x

/-- `Ring.jacobson (R_110 prm)` as a set (`R_110_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_110_jacobson_eq (prm : R_110.Param) :
    (Ring.jacobson (R_110 prm) : Set (R_110 prm)) =
      {x : R_110 prm | TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0} :=
  Set.ext fun y => R_110_mem_jacobson_iff (x := y)

/-- **The unique maximal (left) ideal** of the local ring `k[x; σ]/(x²)` is the ideal of
nonunits, which is `J`. -/
theorem R_110_mem_maximalIdeal_iff (prm : R_110.Param) (x : R_110 prm) :
    x ∈ IsLocalRing.nonunitsIdeal (R_110 prm) ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0 := by
  rw [← R_110_mem_jacobson_iff, IsLocalRing.jacobson_eq_nonunitsIdeal]

@[dart_ring_fact]
theorem R_110_maximalIdeal_eq (prm : R_110.Param) :
    (IsLocalRing.nonunitsIdeal (R_110 prm) : Set (R_110 prm)) = {x | TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0} :=
  Set.ext (R_110_mem_maximalIdeal_iff prm)

/-- **The prime radical** (`SUBSET_000011`): `R_110` is left Artinian, so it equals `J`. -/
theorem R_110_mem_primeRadical_iff (prm : R_110.Param) (x : R_110 prm) :
    x ∈ primeRadical (R_110 prm) ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0 := by
  have : IsArtinianRing (R_110 prm) := P_63_left_R_110 prm
  rw [mem_primeRadical_iff_mem_jacobson_of_isArtinianRing]
  exact R_110_mem_jacobson_iff prm x

/-- `primeRadical (R_110 prm)` as a set (`R_110_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_110_primeRadical_eq (prm : R_110.Param) :
    (primeRadical (R_110 prm) : Set (R_110 prm)) =
      {x : R_110 prm | TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0} :=
  Set.ext fun y => R_110_mem_primeRadical_iff (x := y)

theorem R_110_mem_units_iff (prm : R_110.Param.{u}) (x : R_110 prm) :
    x ∈ units (R_110 prm) ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop ≠ 0 := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_110_mem_jacobson_iff]

/-- `units (R_110 prm)` as a set (`R_110_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_110_units_eq (prm : R_110.Param.{u}) :
    (units (R_110 prm) : Set (R_110 prm)) =
      {x : R_110 prm | TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop ≠ 0} :=
  Set.ext fun y => R_110_mem_units_iff (x := y)

/-! ### Socles and singular ideals (`SUBSET_000005`–`000008`)

`R_110` is local with `J² = 0 ≠ J`, so both socles and both singular ideals are `J`
(`SkewSquareZeroSocle.lean`). -/

/-- **`SUBSET_000008` (left socle)**: the elements with zero constant coefficient, i.e. `J`. -/
theorem R_110_mem_socle_iff (prm : R_110.Param) (x : R_110 prm) :
    x ∈ Ring.socle (R_110 prm) ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0 :=
  SkewSquareZero.mem_socle_iff_of_equivOpDual (R_110EquivOpDual prm) x

/-- `Ring.socle (R_110 prm)` as a set (`R_110_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_110_socle_eq (prm : R_110.Param) :
    (Ring.socle (R_110 prm) : Set (R_110 prm)) =
      {x : R_110 prm | TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0} :=
  Set.ext fun y => R_110_mem_socle_iff (x := y)

/-- **`SUBSET_000007` (right socle)**: `J` again. -/
theorem R_110_op_mem_socle_iff (prm : R_110.Param) (x : (R_110 prm)ᵐᵒᵖ) :
    x ∈ Ring.socle (R_110 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x.unop).unop = 0 :=
  SkewSquareZero.op_mem_socle_iff_of_equivOpDual (R_110EquivOpDual prm) x.unop

/-- **`SUBSET_000006` (left singular ideal)**: `J`. -/
theorem R_110_mem_singularIdeal_iff (prm : R_110.Param) (x : R_110 prm) :
    x ∈ singularIdeal (R_110 prm) ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0 :=
  SkewSquareZero.mem_singularIdeal_iff_of_equivOpDual (R_110EquivOpDual prm) x

/-- `singularIdeal (R_110 prm)` as a set (`R_110_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_110_singularIdeal_eq (prm : R_110.Param) :
    (singularIdeal (R_110 prm) : Set (R_110 prm)) =
      {x : R_110 prm | TrivSqZeroExt.fst (R_110EquivOpDual prm x).unop = 0} :=
  Set.ext fun y => R_110_mem_singularIdeal_iff (x := y)

/-- **`SUBSET_000005` (right singular ideal)**: `J`. -/
theorem R_110_op_mem_singularIdeal_iff (prm : R_110.Param) (x : (R_110 prm)ᵐᵒᵖ) :
    x ∈ singularIdeal (R_110 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst (R_110EquivOpDual prm x.unop).unop = 0 :=
  SkewSquareZero.op_mem_singularIdeal_iff_of_equivOpDual (R_110EquivOpDual prm) x.unop

/-- `singularIdeal (R_110 prm)ᵐᵒᵖ` as a set (`R_110_op_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_110_singularIdeal_op_eq (prm : R_110.Param) :
    (singularIdeal (R_110 prm)ᵐᵒᵖ : Set (R_110 prm)ᵐᵒᵖ) =
      {x : (R_110 prm)ᵐᵒᵖ | TrivSqZeroExt.fst (R_110EquivOpDual prm x.unop).unop = 0} :=
  Set.ext fun x => R_110_op_mem_singularIdeal_iff prm x

/-- `Ring.socle (R_110 prm)ᵐᵒᵖ` as a set (`R_110_op_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_110_socle_op_eq (prm : R_110.Param) :
    (Ring.socle (R_110 prm)ᵐᵒᵖ : Set (R_110 prm)ᵐᵒᵖ) =
      {x : (R_110 prm)ᵐᵒᵖ | TrivSqZeroExt.fst (R_110EquivOpDual prm x.unop).unop = 0} :=
  Set.ext fun x => R_110_op_mem_socle_iff prm x

end DartLean
