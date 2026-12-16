module

public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.Regular.StableRangeRefutations

@[expose] public section

/-! # The second Weyl algebra fails stable range one

A unit has differential degree zero by additivity of leading degrees. If `z` is the
second differential operator, then `1 + z + a z²` has coefficient `1` at degree one
for every `a`. The unimodular pair `(1 + z, z²)` therefore refutes stable range one.
-/

namespace DartLean

namespace R_125

/-- The second differential operator. -/
noncomputable def z : R_125 := DiffPoly.X derivative

/-- A unit has differential degree zero. -/
theorem degLe_zero_of_isUnit {a : DiffPoly derivative} (ha : IsUnit a) :
    DiffPoly.DegLe derivative a 0 := by
  obtain ⟨w, rfl⟩ := ha
  have := R_66_isDomain
  obtain ⟨m, hm, hm0⟩ := DiffPoly.exists_degLe_coeff_ne_zero (d := derivative)
    (Units.ne_zero w)
  obtain ⟨n, hn, hn0⟩ := DiffPoly.exists_degLe_coeff_ne_zero (d := derivative)
    (Units.ne_zero w⁻¹)
  have he := DiffPoly.coeff_mul_top hm hn
  change DiffPoly.coeff derivative ((w : DiffPoly derivative) * (↑w⁻¹ : DiffPoly derivative)) (m + n) = _ at he
  rw [Units.mul_inv] at he
  have key : m = 0 := by
    by_contra hm'
    exact (mul_ne_zero hm0 hn0) (he.symm.trans
      ((DiffPoly.monic_one (d := derivative)).degLe _ (by omega)))
  rwa [← key]

theorem not_isUnit_z : ¬ IsUnit z := DiffPoly.not_isUnit_X

/-- Every proposed stable range reduction of this unimodular pair has degree at least one. -/
theorem not_isUnit_one_add_z_add_mul_z_sq (a' : DiffPoly derivative) :
    ¬ IsUnit (1 + DiffPoly.X derivative + a' * DiffPoly.X derivative ^ 2) := by
  intro h
  have hz : DiffPoly.coeff derivative (1 + DiffPoly.X derivative +
      a' * DiffPoly.X derivative ^ 2) 1 = 0 := degLe_zero_of_isUnit h 1 Nat.zero_lt_one
  have h1 : DiffPoly.coeff derivative 1 1 = 0 :=
    (DiffPoly.monic_one (d := derivative)).degLe 1 Nat.zero_lt_one
  have hz2 : DiffPoly.coeff derivative (a' * DiffPoly.X derivative ^ 2) (0 + 1) = 0 := by
    rw [pow_two, ← mul_assoc, DiffPoly.coeff_mul_X_succ, DiffPoly.coeff_mul_X_zero]
  have hx : DiffPoly.coeff derivative (DiffPoly.X derivative) 1 = 1 := by
    simpa only [pow_one] using (DiffPoly.coeff_X_pow_self (d := derivative) 1)
  rw [DiffPoly.coeff_add_eq, DiffPoly.coeff_add_eq, h1, hx, hz2, zero_add, add_zero] at hz
  exact one_ne_zero hz

end R_125

open R_125 in
/-- The second Weyl algebra fails stable range one. -/
@[dart_ring_property]
theorem not_P_27_R_125 : ¬ P_27 R_125 :=
  StableRangeRefute.not_isStableRange1_of_witness (1 + z) (z ^ 2) (1 - z)
    (by noncomm_ring) not_isUnit_one_add_z_add_mul_z_sq

end DartLean
