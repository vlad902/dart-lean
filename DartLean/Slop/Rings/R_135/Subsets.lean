module

public import DartLean.Slop.Rings.R_135.Properties
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

local instance (prm : R_135.Param.{u}) : IsLocalRing (R_135 prm) := R_135.isLocalRing_A prm

/-- **The maximal ideal of `RING_000135`** (`A = k + rad(B)`) is `rad(B)`: the elements of `A` that
lie in the Jacobson radical of `B`. -/
theorem R_135_mem_maximalIdeal_iff (prm : R_135.Param.{u}) (a : R_135 prm) :
    a ∈ IsLocalRing.maximalIdeal (R_135 prm) ↔ ((show ↥(A_135 prm) from a : ↥(A_135 prm)) : B_135 prm) ∈ Ring.jacobson (B_135 prm) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    obtain ⟨c, r, hr, hcr⟩ := (show ↥(A_135 prm) from a).property
    by_cases hc : c = 0
    · rw [hcr, hc, map_zero, zero_add]
      exact hr
    · exact absurd (R_135.isUnit_of_ne_zero prm hc hr hcr) h
  · intro h hu
    have hu' : IsUnit ((show ↥(A_135 prm) from a : ↥(A_135 prm)) : B_135 prm) := hu.map (A_135 prm).subtype
    obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal (B_135 prm)) bot_ne_top
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ring.jacobson_le_of_isMaximal M h) hu')

/-- `IsLocalRing.maximalIdeal (R_135 prm)` as a set (`R_135_mem_maximalIdeal_iff`). -/
@[dart_ring_fact]
theorem R_135_maximalIdeal_eq (prm : R_135.Param.{u}) :
    (IsLocalRing.maximalIdeal (R_135 prm) : Set (R_135 prm)) =
      {a : R_135 prm | ((show ↥(A_135 prm) from a : ↥(A_135 prm)) : B_135 prm) ∈ Ring.jacobson
        (B_135 prm)} :=
  Set.ext fun y => R_135_mem_maximalIdeal_iff (a := y)

/-- **The Jacobson radical of `RING_000135`** is its maximal ideal `rad(B)`. -/
theorem R_135_mem_jacobson_iff (prm : R_135.Param.{u}) (a : R_135 prm) :
    a ∈ Ring.jacobson (R_135 prm) ↔
      ((show ↥(A_135 prm) from a : ↥(A_135 prm)) : B_135 prm) ∈ Ring.jacobson (B_135 prm) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_135_mem_maximalIdeal_iff prm a

/-- `Ring.jacobson (R_135 prm)` as a set (`R_135_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_135_jacobson_eq (prm : R_135.Param.{u}) :
    (Ring.jacobson (R_135 prm) : Set (R_135 prm)) =
      {a : R_135 prm | ((show ↥(A_135 prm) from a : ↥(A_135 prm)) : B_135 prm) ∈ Ring.jacobson
        (B_135 prm)} :=
  Set.ext fun y => R_135_mem_jacobson_iff (a := y)

theorem R_135_mem_units_iff (prm : R_135.Param.{u}) (a : R_135 prm) :
    a ∈ units (R_135 prm) ↔
      ((show ↥(A_135 prm) from a : ↥(A_135 prm)) : B_135 prm) ∉ Ring.jacobson (B_135 prm) := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_135_mem_jacobson_iff]

/-- `units (R_135 prm)` as a set (`R_135_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_135_units_eq (prm : R_135.Param.{u}) :
    (units (R_135 prm) : Set (R_135 prm)) =
      {a : R_135 prm | ((show ↥(A_135 prm) from a : ↥(A_135 prm)) : B_135 prm) ∉ Ring.jacobson
        (B_135 prm)} :=
  Set.ext fun y => R_135_mem_units_iff (a := y)

end DartLean
