module

public import DartLean.Slop.Rings.R_35.Def
public import DartLean.Slop.Rings.R_35.Degree
public import DartLean.Ring

@[expose] public section

open Cardinal

namespace DartLean

/-- **DART's `SUBSET_000003`**: the nilpotents of `RING_000035` are `{0}`. -/
@[dart_ring_fact]
theorem R_35_nilpotents_eq : nilpotents R_35 = {0} := by
  have := DartLean.R_35.Norm.isDomain
  ext r
  simp [nilpotents, isNilpotent_iff_eq_zero]

/-- **DART's `SUBSET_000004`**: the idempotents of `RING_000035` are `{0, 1}`. -/
@[dart_ring_fact]
theorem R_35_idempotents_eq : idempotents R_35 = {0, 1} := by
  have := DartLean.R_35.Norm.isDomain
  ext r
  simp [idempotents, IsIdempotentElem.iff_eq_zero_or_one]

/-- **DART's `SUBSET_000009`**: the zero divisors of `RING_000035` are `{0}`. -/
@[dart_ring_fact]
theorem R_35_zeroDivisors_eq : zeroDivisors R_35 = {0} := by
  have := DartLean.R_35.Norm.isDomain
  ext r
  simp [zeroDivisors, mem_nonZeroDivisors_iff_ne_zero]

/-- **`SUB_2` for `RING_000035`**: the units are the nonzero rationals.  The normal-form degree is
additive on nonzero elements (`R_35.Norm.deg_mul`), so a unit has degree `0`, and the elements of
degree `0` are the rationals. -/
theorem R_35_mem_units_iff (x : R_35) :
    x ∈ units R_35 ↔ ∃ q : ℚ, q ≠ 0 ∧ x = algebraMap ℚ R_35 q := by
  have := DartLean.R_35.Norm.isDomain
  change IsUnit x ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    have hy : (u : R_35) * ↑u⁻¹ = 1 := u.mul_inv
    have hx0 : (u : R_35) ≠ 0 := fun h => by rw [h, zero_mul] at hy; exact zero_ne_one hy
    have hy0 : (↑u⁻¹ : R_35) ≠ 0 := fun h => by rw [h, mul_zero] at hy; exact zero_ne_one hy
    have h1 := R_35.Norm.deg_mul hx0 hy0
    have h0 : R_35.Norm.deg (1 : R_35) = 0 := by
      have := R_35.Norm.deg_mul (one_ne_zero (α := R_35)) (one_ne_zero (α := R_35))
      rw [one_mul] at this; omega
    rw [hy, h0] at h1
    have hd : R_35.Norm.deg (u : R_35) = 0 := by omega
    have hmem := R_35.Norm.psi_mem_Flt (u : R_35)
    rw [hd] at hmem
    have hpsi : R_35.Norm.psi (u : R_35) =
        Finsupp.single [] (R_35.Norm.psi (u : R_35) []) := by
      ext W
      cases W with
      | nil => simp
      | cons l W =>
        rw [Finsupp.single_apply, R_35.Norm.apply_eq_zero_of_mem_Flt hmem (by simp)]
        simp
    have hr' : (u : R_35) = algebraMap ℚ R_35 (R_35.Norm.psi (u : R_35) []) := by
      conv_lhs => rw [← R_35.Norm.phi_psi (u : R_35), hpsi]
      rw [R_35.Norm.phi, Finsupp.linearCombination_single, R_35.Norm.fw_nil, map_one,
        Algebra.algebraMap_eq_smul_one]
    refine ⟨_, fun hc => hx0 ?_, hr'⟩
    rw [hr', hc, map_zero]
  · rintro ⟨q, hq, rfl⟩
    exact (IsUnit.mk0 _ hq).map (algebraMap ℚ R_35)

/-- `units R_35` as a set (`R_35_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_35_units_eq :
    (units R_35 : Set R_35) = {x : R_35 | ∃ q : ℚ, q ≠ 0 ∧ x = algebraMap ℚ R_35 q} :=
  Set.ext fun y => R_35_mem_units_iff (x := y)

end DartLean
