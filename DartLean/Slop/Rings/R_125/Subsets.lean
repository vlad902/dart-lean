module

public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Idealization.SkewSquareZeroJacobson
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingTheorems.T_100405
public import DartLean.Slop.RingTheorems.T_100406
public import DartLean.Slop.RingTheorems.T_100470
public import DartLean.Slop.RingTheorems.T_100691
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_131
public import DartLean.Slop.RingTheorems.T_391
public import DartLean.Slop.Rings.R_125.Properties

@[expose] public section

namespace DartLean

/-- **The Jacobson radical of `RING_000125`**: `R_125 ≅ R_44` (`R_125RingEquiv`), and `J(R_44) = S`
(`R_44_jacobson_eq`). -/
theorem R_125_mem_jacobson_iff (x : R_125) : x ∈ Ring.jacobson R_125 ↔ R_125RingEquiv x ∈ R_44.J := by
  rw [mem_jacobson_iff_of_ringEquiv R_125RingEquiv x, ← SetLike.mem_coe, R_44_jacobson_eq]

/-- `R_125 ≅ R_44`, and the units of `R_44` are the elements outside `J`. -/
theorem R_125_mem_units_iff (x : R_125) : x ∈ units R_125 ↔ R_125RingEquiv x ∉ R_44.J := by
  change IsUnit x ↔ _
  rw [← MulEquiv.isUnit_map R_125RingEquiv.toMulEquiv]
  exact R_44.isUnit_iff

/-- `units R_125` as a set (`R_125_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_125_units_eq :
    (units R_125 : Set R_125) = {x : R_125 | R_125RingEquiv x ∉ R_44.J} :=
  Set.ext fun y => R_125_mem_units_iff (x := y)

/-- **Nilpotents**: `R_125 ≅ R_44`, whose nilpotents are `J`. -/
theorem R_125_mem_nilpotents_iff (x : R_125) : x ∈ nilpotents R_125 ↔ R_125RingEquiv x ∈ R_44.J := by
  rw [mem_nilpotents_iff_of_ringEquiv R_125RingEquiv, R_44_nilpotents_eq]

/-- `nilpotents R_125` as a set (`R_125_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_125_nilpotents_eq :
    (nilpotents R_125 : Set R_125) = {x : R_125 | R_125RingEquiv x ∈ R_44.J} :=
  Set.ext fun y => R_125_mem_nilpotents_iff (x := y)

/-- **Zero divisors**: `R_125 ≅ R_44`, whose zero divisors are `J`. -/
theorem R_125_mem_zeroDivisors_iff (x : R_125) :
    x ∈ zeroDivisors R_125 ↔ R_125RingEquiv x ∈ R_44.J := by
  rw [mem_zeroDivisors_iff_of_ringEquiv R_125RingEquiv, R_44_zeroDivisors_eq]

/-- `zeroDivisors R_125` as a set (`R_125_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_125_zeroDivisors_eq :
    (zeroDivisors R_125 : Set R_125) = {x : R_125 | R_125RingEquiv x ∈ R_44.J} :=
  Set.ext fun y => R_125_mem_zeroDivisors_iff (x := y)

/-- **`SUB_8` (left socle) for `RING_000125`**: `R_125 ≅ R_44` (`R_125RingEquiv`), and the left
socle of `R_44` is its top row (`R_44_socle_eq`). -/
theorem R_125_mem_socle_iff (x : R_125) :
    x ∈ Ring.socle R_125 ↔ R_125RingEquiv x ∈ R_44.topRow := by
  rw [← R_44_socle_eq, SetLike.mem_coe, ← socle_comap R_125RingEquiv]
  rfl

/-- `Ring.socle R_125` as a set (`R_125_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_125_socle_eq :
    (Ring.socle R_125 : Set R_125) = {x : R_125 | R_125RingEquiv x ∈ R_44.topRow} :=
  Set.ext fun y => R_125_mem_socle_iff (x := y)

/-- **`SUB_6` (left singular ideal) for `RING_000125`**: `R_125 ≅ R_44`, whose left singular
ideal is its top row (`R_44_singularIdeal_eq`). -/
theorem R_125_mem_singularIdeal_iff (x : R_125) :
    x ∈ singularIdeal R_125 ↔ R_125RingEquiv x ∈ R_44.topRow := by
  rw [← R_44_singularIdeal_eq, SetLike.mem_coe, mem_singularIdeal_congr R_125RingEquiv.symm,
    RingEquiv.symm_symm]

/-- `singularIdeal R_125` as a set (`R_125_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_125_singularIdeal_eq :
    (singularIdeal R_125 : Set R_125) = {x : R_125 | R_125RingEquiv x ∈ R_44.topRow} :=
  Set.ext fun y => R_125_mem_singularIdeal_iff (x := y)

instance R_125_isLocalRing : IsLocalRing R_125 :=
  P_23.well_defined R_125RingEquiv.symm P_23_R_44

/-- **`SUBSET_000010` for `RING_000125`**: the unique maximal left ideal (the nonunits) is the
Jacobson radical (`T_100031`), `R_125_mem_jacobson_iff`. -/
@[dart_ring_fact]
theorem R_125_maximalIdeal_eq :
    (IsLocalRing.nonunitsIdeal R_125 : Set R_125) = {x : R_125 | R_125RingEquiv x ∈ R_44.J} := by
  rw [← IsLocalRing.jacobson_eq_nonunitsIdeal]; exact Set.ext fun y => R_125_mem_jacobson_iff (x := y)

end DartLean
