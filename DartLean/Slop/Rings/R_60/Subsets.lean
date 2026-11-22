module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_60.Supp

@[expose] public section

namespace DartLean

/-- The units of Grams' domain `S_T` are the fractions `a / s` whose numerator also has nonzero
constant term (`T` is saturated: the constant term is multiplicative). -/
theorem R_60_mem_units_iff (prm : R_60.Param) (x : R_60 prm) :
    x ∈ units (R_60 prm) ↔ ∃ (a : R_60.S prm) (s : R_60.T prm),
      IsLocalization.mk' (R_60 prm) a s = x ∧ R_60.constTerm prm a ≠ 0 :=
  IsLocalization.isUnit_iff_exists_mk'_of_saturated (M := R_60.T prm)
    (fun a b hab => by
      rw [R_60.mem_T_iff, map_mul] at hab
      exact R_60.mem_T_iff.mpr (left_ne_zero_of_mul hab)) x

/-- `units (R_60 prm)` as a set (`R_60_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_60_units_eq (prm : R_60.Param) :
    (units (R_60 prm) : Set (R_60 prm)) =
      {x : R_60 prm | ∃ (a : R_60.S prm) (s : R_60.T prm), IsLocalization.mk' (R_60 prm) a s = x ∧
        R_60.constTerm prm a ≠ 0} :=
  Set.ext fun y => R_60_mem_units_iff (x := y)

/-- **The Jacobson radical** of the local domain `RING_000060`: the fractions `a / s` whose
numerator has zero constant term. -/
theorem R_60_mem_jacobson_iff (prm : R_60.Param) (x : R_60 prm) :
    x ∈ Ring.jacobson (R_60 prm) ↔ ∃ (a : R_60.S prm) (s : R_60.T prm),
      IsLocalization.mk' (R_60 prm) a s = x ∧ R_60.constTerm prm a = 0 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  constructor
  · intro hx
    obtain ⟨a, s, ha, rfl⟩ := R_60.exists_of_mem_maximalIdeal hx
    exact ⟨a, s, rfl, ha⟩
  · rintro ⟨a, s, rfl, ha⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hspec := IsLocalization.mk'_spec (R_60 prm) a s
    have hu' : IsUnit (algebraMap (R_60.S prm) (R_60 prm) a) := by
      rw [← hspec]
      exact hu.mul (IsLocalization.map_units (R_60 prm) s)
    exact (DartLean.R_60.isUnit_algebraMap_iff prm a).mp hu' ha

/-- `Ring.jacobson (R_60 prm)` as a set (`R_60_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_60_jacobson_eq (prm : R_60.Param) :
    (Ring.jacobson (R_60 prm) : Set (R_60 prm)) =
      {x : R_60 prm | ∃ (a : R_60.S prm) (s : R_60.T prm), IsLocalization.mk' (R_60 prm) a s = x ∧
        R_60.constTerm prm a = 0} :=
  Set.ext fun y => R_60_mem_jacobson_iff (x := y)

/-- **`SUBSET_000010` for `RING_000060`**: the unique maximal ideal is the Jacobson radical
(`T_100031`), `R_60_jacobson_eq`. -/
@[dart_ring_fact]
theorem R_60_maximalIdeal_eq (prm : R_60.Param) :
    (IsLocalRing.maximalIdeal (R_60 prm) : Set (R_60 prm)) =
      {x : R_60 prm | ∃ (a : R_60.S prm) (s : R_60.T prm), IsLocalization.mk' (R_60 prm) a s = x ∧
        R_60.constTerm prm a = 0} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]; exact R_60_jacobson_eq prm

end DartLean
