module

public import DartLean.Slop.Rings.R_66.Def
public import DartLean.Slop.Rings.R_66.P_27
public import DartLean.Slop.Socle.SocleDomain
public import DartLean.Ring

@[expose] public section

open Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_66_zeroDivisors_eq : zeroDivisors R_66 = {0} := by
  have := R_66_isDomain
  ext a
  exact (not_congr (mem_nonZeroDivisors_iff_ne_zero (M₀ := R_66))).trans not_not

@[dart_ring_fact]
theorem R_66_nilpotents_eq : nilpotents R_66 = {0} := by
  have := R_66_isDomain
  ext a
  exact isNilpotent_iff_eq_zero

@[dart_ring_fact]
theorem R_66_idempotents_eq : idempotents R_66 = {0, 1} := by
  have := R_66_isDomain
  ext a
  exact IsIdempotentElem.iff_eq_zero_or_one (G₀ := R_66)

@[dart_ring_fact]
theorem R_66_jacobson_eq : Ring.jacobson R_66 = ⊥ := by
  have := R_66_isSimpleRing
  by_contra hne
  obtain ⟨a, haJ, ha0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  have h1 : (1 : R_66) ∈ (Ring.jacobson R_66).toTwoSided :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ ha0 (Ideal.mem_toTwoSided.2 haJ)
  rw [Ideal.mem_toTwoSided] at h1
  exact (Ring.jacobson_lt_top R_66).ne ((Ideal.eq_top_iff_one _).2 h1)

/-! # The socle of `RING_000066` is zero, on both sides

`A₁(ℚ)` is a domain in which `x` is neither left- nor right-invertible (`R_66.not_mul_x_eq_one`,
`R_66.not_x_mul_eq_one` — both consequences of the additivity of the `ad y`-order), so it has no
minimal one-sided ideals.  DART records this as "socles of domains are zero" / "Trivial socle". -/

@[dart_ring_fact]
theorem R_66_socle_eq : Ring.socle R_66 = ⊥ := by
  have := R_66_isDomain
  exact socle_eq_bot_of_not_mul_eq_one R_66.x_ne_zero R_66.not_mul_x_eq_one

@[dart_ring_fact]
theorem R_66_socle_op_eq : Ring.socle R_66ᵐᵒᵖ = ⊥ := by
  have := R_66_isDomain
  refine socle_eq_bot_of_not_mul_eq_one (x := MulOpposite.op R_66.x) (by simpa using R_66.x_ne_zero)
    fun r hr => R_66.not_x_mul_eq_one r.unop ?_
  simpa using congrArg MulOpposite.unop hr

/-- The units of the first Weyl algebra `A₁(ℚ)` are the nonzero scalars. -/
theorem R_66_mem_units_iff (u : R_66) :
    u ∈ units R_66 ↔ ∃ c : ℚ, c ≠ 0 ∧ u = algebraMap ℚ R_66 c := by
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := R_66.exists_isUnit_of_isUnit hu
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hp
    exact ⟨c, hc.ne_zero, by rw [← Polynomial.algebraMap_eq, AlgHom.commutes]⟩
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (algebraMap ℚ R_66)

/-- `units R_66` as a set (`R_66_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_66_units_eq :
    (units R_66 : Set R_66) = {u : R_66 | ∃ c : ℚ, c ≠ 0 ∧ u = algebraMap ℚ R_66 c} :=
  Set.ext fun y => R_66_mem_units_iff (u := y)

end DartLean
