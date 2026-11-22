module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_186.P_26
public import DartLean.Slop.Socle.SocleReduced

@[expose] public section

open MvPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_186_zeroDivisors_eq : zeroDivisors R_186 = {0} := by
  dsimp [zeroDivisors]
  ext x
  exact (not_congr (mem_nonZeroDivisors_iff_ne_zero (M₀ := R_186))).trans not_not

@[dart_ring_fact]
theorem R_186_idempotents_eq : idempotents R_186 = {0, 1} := by
  dsimp [idempotents]
  ext x
  exact IsIdempotentElem.iff_eq_zero_or_one (G₀ := R_186)

@[dart_ring_fact]
theorem R_186_nilpotents_eq : nilpotents R_186 = {0} := by
  dsimp [nilpotents]
  ext x
  exact isNilpotent_iff_eq_zero

/-- The singular ideal of `R_186` is zero: it is a domain, hence reduced. -/
@[dart_ring_fact]
theorem R_186_singularIdeal_eq : singularIdeal R_186 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- The socle of `R_186` is zero: a domain which is not a field has no minimal ideals. -/
@[dart_ring_fact]
theorem R_186_socle_eq : Ring.socle R_186 = ⊥ :=
  socle_eq_bot_of_isReduced
    (fun e he ↦ by simpa using (Set.ext_iff.mp R_186_idempotents_eq e).mp he)
    R_186_not_isField

/-- An element of `R_186` is a unit iff its image in `A = ℚ[a,b,c]/(a²-a+bc)` is a unit (the
kernel of `R_186 ↠ A` is the Jacobson radical). -/
theorem R_186_mem_units_iff (x : R_186) : x ∈ units R_186 ↔ IsUnit (R_186.Core.toA x) :=
  isUnit_iff_isUnit_map_of_ker_le_jacobson R_186.Core.toA R_186.Core.toA_surjective fun y hy => by
    rw [DartLean.R_186_jacobson_eq]; exact hy

/-- `units R_186` as a set (`R_186_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_186_units_eq :
    (units R_186 : Set R_186) = {x : R_186 | IsUnit (R_186.Core.toA x)} :=
  Set.ext fun y => R_186_mem_units_iff (x := y)

end DartLean
