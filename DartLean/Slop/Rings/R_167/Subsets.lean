module

public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Slop.Rings.R_167.Properties
public import DartLean.Ring

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_167_zeroDivisors_eq : zeroDivisors R_167 = {0} := by
  dsimp [R_167, zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_167_idempotents_eq : idempotents R_167 = {0, 1} := by
  dsimp [R_167, idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_167_nilpotents_eq : nilpotents R_167 = {0} := by
  dsimp [R_167, nilpotents]; ext x; simp

/-- DART's `SUBSET_000001` (Jacobson radical) for `RING_000167` (`ℤ[x₀, x₁, …]`): `{0}`;
this is `PROP_000006` (semiprimitive), `P_6_R_167`. -/
@[dart_ring_fact]
theorem R_167_jacobson_eq : Ring.jacobson R_167 = ⊥ := P_6_R_167

@[dart_ring_fact]
theorem R_167_units_eq : units R_167 = {1, -1} := by
  ext f
  change IsUnit (f : MvPolynomial ℕ ℤ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp [Int.isUnit_iff]

end DartLean
