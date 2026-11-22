module

public import DartLean.Slop.Rings.R_207.Def
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import DartLean.Ring
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.SocleReduced

@[expose] public section

open MvPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_207_zeroDivisors_eq : zeroDivisors R_207 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_207_nilpotents_eq : nilpotents R_207 = {0} := by
  dsimp [nilpotents]; ext x; simp

@[dart_ring_fact]
theorem R_207_idempotents_eq : idempotents R_207 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

/-- The Jacobson radical of `ℚ[x, y]` is zero: `ℚ[x, y]` is a Jacobson ring and `⊥` is a radical
(indeed prime) ideal, so `jacobson ⊥ = ⊥`. -/
@[dart_ring_fact]
theorem R_207_jacobson_eq : Ring.jacobson R_207 = ⊥ := by
  rw [← Ideal.jacobson_bot]
  exact IsJacobsonRing.out' _ Ideal.isRadical_bot

/-- Both singular ideals of `ℚ[x, y]` are zero: a reduced ring is (left) nonsingular. -/
@[dart_ring_fact]
theorem R_207_singularIdeal_eq : singularIdeal R_207 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- The socle of `ℚ[x, y]` is zero: a domain which is not a field has no minimal ideals. -/
@[dart_ring_fact]
theorem R_207_socle_eq : Ring.socle R_207 = ⊥ :=
  socle_eq_bot_of_isReduced
    (fun e he ↦ by simpa using (Set.ext_iff.mp R_207_idempotents_eq e).mp he)
    R_207_not_isField

@[dart_ring_fact]
theorem R_207_units_eq : units R_207 = {f | ∃ c : ℚ, c ≠ 0 ∧ f = MvPolynomial.C c} := by
  ext f
  change IsUnit (f : MvPolynomial (Fin 2) ℚ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact Iff.rfl

end DartLean
