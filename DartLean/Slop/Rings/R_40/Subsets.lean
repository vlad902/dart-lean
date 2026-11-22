module

public import DartLean.Slop.Rings.R_40.Properties
public import DartLean.Slop.Rings.R_40.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Idealization.SkewSquareZeroNilpotents
public import DartLean.Slop.Idealization.SkewSquareZeroSocle

@[expose] public section

namespace DartLean

/-- **Nilpotents** of `k ⋉ k` (`(x, y)(x', y') = (xx', s(x)y' + yx')`): the pairs with `x = 0`. -/
@[dart_ring_fact]
theorem R_40_nilpotents_eq (prm : R_40.Param) :
    nilpotents (R_40 prm) = {z | TrivSqZeroExt.fst z = 0} :=
  SkewSquareZero.nilpotents_dual (k := R_40A prm)

local instance (prm : R_40.Param.{u}) : IsLocalRing (R_40 prm) := P_23_R_40 prm

/-- **The Jacobson radical** of `k ⋉ k`: the pairs with `x = 0`. -/
theorem R_40_mem_jacobson_iff (prm : R_40.Param) (z : R_40 prm) :
    z ∈ Ring.jacobson (R_40 prm) ↔ TrivSqZeroExt.fst z = 0 := by
  have h0 : Ring.jacobson (R_40A prm) = ⊥ := le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le
  have := TrivSqZeroExt.mem_jacobson_iff (R := R_40A prm) (M := SkewSquareZero.Twist (R_40A prm))
    (x := z)
  rw [h0, Ideal.mem_bot] at this
  exact this

/-- `Ring.jacobson (R_40 prm)` as a set (`R_40_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_40_jacobson_eq (prm : R_40.Param) :
    (Ring.jacobson (R_40 prm) : Set (R_40 prm)) = {z : R_40 prm | TrivSqZeroExt.fst z = 0} :=
  Set.ext fun y => R_40_mem_jacobson_iff (z := y)

/-- **The unique maximal (left) ideal** of the local ring `k ⋉ k` is the ideal of nonunits, `J`. -/
theorem R_40_mem_maximalIdeal_iff (prm : R_40.Param) (z : R_40 prm) :
    z ∈ IsLocalRing.nonunitsIdeal (R_40 prm) ↔ TrivSqZeroExt.fst z = 0 := by
  rw [← R_40_mem_jacobson_iff, IsLocalRing.jacobson_eq_nonunitsIdeal]

@[dart_ring_fact]
theorem R_40_maximalIdeal_eq (prm : R_40.Param) :
    (IsLocalRing.nonunitsIdeal (R_40 prm) : Set (R_40 prm)) = {z | TrivSqZeroExt.fst z = 0} :=
  Set.ext (R_40_mem_maximalIdeal_iff prm)

/-- **The prime radical** (`SUBSET_000011`): `J` is nilpotent, so it equals `J`. -/
theorem R_40_mem_primeRadical_iff (prm : R_40.Param) (z : R_40 prm) :
    z ∈ primeRadical (R_40 prm) ↔ TrivSqZeroExt.fst z = 0 := by
  have h0 : Ring.jacobson (R_40A prm) = ⊥ := le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le
  have hJ : IsNilpotent (Ring.jacobson (R_40 prm)) :=
    TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (R := R_40A prm)
      (M := SkewSquareZero.Twist (R_40A prm)) h0
  rw [← SetLike.mem_coe, primeRadical_eq_jacobson_of_isNilpotent hJ, SetLike.mem_coe]
  exact R_40_mem_jacobson_iff prm z

/-- `primeRadical (R_40 prm)` as a set (`R_40_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_40_primeRadical_eq (prm : R_40.Param) :
    (primeRadical (R_40 prm) : Set (R_40 prm)) = {z : R_40 prm | TrivSqZeroExt.fst z = 0} :=
  Set.ext fun y => R_40_mem_primeRadical_iff (z := y)

theorem R_40_mem_units_iff (prm : R_40.Param.{u}) (z : R_40 prm) :
    z ∈ units (R_40 prm) ↔ TrivSqZeroExt.fst z ≠ 0 := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_40_mem_jacobson_iff]

/-- `units (R_40 prm)` as a set (`R_40_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_40_units_eq (prm : R_40.Param.{u}) :
    (units (R_40 prm) : Set (R_40 prm)) = {z : R_40 prm | TrivSqZeroExt.fst z ≠ 0} :=
  Set.ext fun y => R_40_mem_units_iff (z := y)

/-- **Zero divisors** (`SUBSET_000009`): every non-unit is nilpotent, so the zero divisors are the
elements with `fst z = 0`. -/
theorem R_40_mem_zeroDivisors_iff (prm : R_40.Param.{u}) (z : R_40 prm) :
    z ∈ zeroDivisors (R_40 prm) ↔ TrivSqZeroExt.fst z = 0 := by
  have h : ∀ x : R_40 prm, ¬ IsUnit x → IsNilpotent x := fun x hx => by
    have : x ∈ nilpotents (R_40 prm) := by
      rw [R_40_nilpotents_eq]
      exact not_not.mp fun h => hx ((R_40_mem_units_iff prm x).mpr h)
    exact this
  rw [zeroDivisors_eq_compl_units_of_nonunits_nilpotent h, Set.mem_compl_iff,
    R_40_mem_units_iff, not_not]

/-- `zeroDivisors (R_40 prm)` as a set (`R_40_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_40_zeroDivisors_eq (prm : R_40.Param.{u}) :
    (zeroDivisors (R_40 prm) : Set (R_40 prm)) = {z : R_40 prm | TrivSqZeroExt.fst z = 0} :=
  Set.ext fun y => R_40_mem_zeroDivisors_iff (z := y)

/-! ### Socles and singular ideals (`SUBSET_000005`–`000008`)

`k ⋉ k` is local with `J² = 0 ≠ J`, so both socles and both singular ideals are `J`
(`FiniteRingComputations.lean`). -/

theorem R_40_jacobson_mul_eq_zero (prm : R_40.Param.{u}) :
    ∀ a ∈ Ring.jacobson (R_40 prm), ∀ b ∈ Ring.jacobson (R_40 prm), a * b = 0 :=
  SkewSquareZero.dual_jacobson_mul_eq_zero (k := R_40A prm)

theorem R_40_jacobson_ne_bot (prm : R_40.Param.{u}) : Ring.jacobson (R_40 prm) ≠ ⊥ :=
  SkewSquareZero.dual_jacobson_ne_bot (k := R_40A prm)

/-- **`SUBSET_000008` (left socle)** of `k ⋉ k`: the pairs with `x = 0`, i.e. `J`. -/
theorem R_40_mem_socle_iff (prm : R_40.Param.{u}) (z : R_40 prm) :
    z ∈ Ring.socle (R_40 prm) ↔ TrivSqZeroExt.fst z = 0 := by
  rw [mem_socle_iff_of_isLocalRing (R_40_jacobson_mul_eq_zero prm) (R_40_jacobson_ne_bot prm),
    R_40_mem_jacobson_iff]

/-- `Ring.socle (R_40 prm)` as a set (`R_40_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_40_socle_eq (prm : R_40.Param.{u}) :
    (Ring.socle (R_40 prm) : Set (R_40 prm)) = {z : R_40 prm | TrivSqZeroExt.fst z = 0} :=
  Set.ext fun y => R_40_mem_socle_iff (z := y)

/-- **`SUBSET_000007` (right socle)** of `k ⋉ k`: `J` again. -/
theorem R_40_op_mem_socle_iff (prm : R_40.Param.{u}) (z : (R_40 prm)ᵐᵒᵖ) :
    z ∈ Ring.socle (R_40 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst z.unop = 0 := by
  rw [← MulOpposite.op_unop z,
    op_mem_socle_iff_of_isLocalRing (R_40_jacobson_mul_eq_zero prm) (R_40_jacobson_ne_bot prm),
    R_40_mem_jacobson_iff, MulOpposite.unop_op]

/-- **`SUBSET_000006` (left singular ideal)** of `k ⋉ k`: `J`. -/
theorem R_40_mem_singularIdeal_iff (prm : R_40.Param.{u}) (z : R_40 prm) :
    z ∈ singularIdeal (R_40 prm) ↔ TrivSqZeroExt.fst z = 0 := by
  rw [mem_singularIdeal_iff_of_isLocalRing (R_40_jacobson_mul_eq_zero prm)
    (R_40_jacobson_ne_bot prm),
    R_40_mem_jacobson_iff]

/-- `singularIdeal (R_40 prm)` as a set (`R_40_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_40_singularIdeal_eq (prm : R_40.Param.{u}) :
    (singularIdeal (R_40 prm) : Set (R_40 prm)) = {z : R_40 prm | TrivSqZeroExt.fst z = 0} :=
  Set.ext fun y => R_40_mem_singularIdeal_iff (z := y)

/-- **`SUBSET_000005` (right singular ideal)** of `k ⋉ k`: `J`. -/
theorem R_40_op_mem_singularIdeal_iff (prm : R_40.Param.{u}) (z : (R_40 prm)ᵐᵒᵖ) :
    z ∈ singularIdeal (R_40 prm)ᵐᵒᵖ ↔ TrivSqZeroExt.fst z.unop = 0 := by
  rw [← MulOpposite.op_unop z,
    op_mem_singularIdeal_iff_of_isLocalRing (R_40_jacobson_mul_eq_zero prm)
      (R_40_jacobson_ne_bot prm),
    R_40_mem_jacobson_iff, MulOpposite.unop_op]

/-- `singularIdeal (R_40 prm)ᵐᵒᵖ` as a set (`R_40_op_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_40_singularIdeal_op_eq (prm : R_40.Param.{u}) :
    (singularIdeal (R_40 prm)ᵐᵒᵖ : Set (R_40 prm)ᵐᵒᵖ) =
      {z : (R_40 prm)ᵐᵒᵖ | TrivSqZeroExt.fst z.unop = 0} :=
  Set.ext fun z => R_40_op_mem_singularIdeal_iff prm z

/-- `Ring.socle (R_40 prm)ᵐᵒᵖ` as a set (`R_40_op_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_40_socle_op_eq (prm : R_40.Param.{u}) :
    (Ring.socle (R_40 prm)ᵐᵒᵖ : Set (R_40 prm)ᵐᵒᵖ) =
      {z : (R_40 prm)ᵐᵒᵖ | TrivSqZeroExt.fst z.unop = 0} :=
  Set.ext fun z => R_40_op_mem_socle_iff prm z

end DartLean
