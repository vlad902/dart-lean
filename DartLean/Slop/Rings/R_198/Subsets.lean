module

public import DartLean.Slop.Rings.R_198.Def
public import Mathlib.Algebra.Polynomial.Degree.Units
public import DartLean.Ring
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

namespace DartLean

-- DART lists the Jacobson radical of `ℍ[X]` as `{0}`. `ℍ` is a division ring, hence nontrivial
-- with no zero divisors, so `jacobson_polynomial_eq_bot` above applies directly.
@[dart_ring_fact]
theorem R_198_jacobson_eq : Ring.jacobson R_198 = ⊥ :=
  jacobson_polynomial_eq_bot (Quaternion ℝ)

@[dart_ring_fact]
theorem R_198_zeroDivisors_eq : zeroDivisors R_198 = {0} := by
  dsimp [R_198, zeroDivisors]
  ext x
  exact (not_congr (mem_nonZeroDivisors_iff_ne_zero (M₀ := Polynomial (Quaternion ℝ)))).trans
    not_not

@[dart_ring_fact]
theorem R_198_idempotents_eq : idempotents R_198 = {0, 1} := by
  dsimp [R_198, idempotents]
  ext x
  exact IsIdempotentElem.iff_eq_zero_or_one (G₀ := Polynomial (Quaternion ℝ))

@[dart_ring_fact]
theorem R_198_nilpotents_eq : nilpotents R_198 = {0} := by
  dsimp [R_198, nilpotents]
  ext x
  exact isNilpotent_iff_eq_zero

@[dart_ring_fact]
theorem R_198_units_eq :
    units R_198 = {p | ∃ c : Quaternion ℝ, c ≠ 0 ∧ p = Polynomial.C c} := by
  ext p
  change IsUnit (p : Polynomial (Quaternion ℝ)) ↔ _
  rw [Polynomial.isUnit_iff]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact ⟨fun ⟨r, h, e⟩ => ⟨r, h, e.symm⟩, fun ⟨c, h, e⟩ => ⟨c, h, e.symm⟩⟩

end DartLean
