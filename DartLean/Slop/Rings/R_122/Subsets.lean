module

public import DartLean.Slop.Rings.R_122.P_78
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open _root_.DartLean.TrivSqZeroExt

namespace DartLean

/-- **Nilpotents** of the trivial extension `ℤ_2 ⋉ ℤ(2^∞)`: the elements with zero `ℤ_2`-coordinate. -/
@[dart_ring_fact]
theorem R_122_nilpotents_eq : nilpotents R_122 = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℤ_[2]) (M := Zpinf)

@[dart_ring_fact]
theorem R_122_units_eq : units R_122 = (IsLocalRing.maximalIdeal R_122 : Set R_122)ᶜ :=
  units_eq_compl_maximalIdeal R_122

/-- `J(ℤ_2 ⋉ ℤ(2^∞))`: the elements whose `ℤ_2`-coordinate is divisible by `2`. -/
theorem R_122_mem_jacobson_iff (x : R_122) :
    x ∈ Ring.jacobson R_122 ↔ (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x := by
  refine (TrivSqZeroExt.mem_jacobson_iff (R := ℤ_[2]) (M := Zpinf) (x := x)).trans ?_
  have h : Ring.jacobson ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
    have := PadicInt.maximalIdeal_eq_span_p (p := 2)
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact this
  rw [h, Ideal.mem_span_singleton]

/-- `Ring.jacobson R_122` as a set (`R_122_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_122_jacobson_eq :
    (Ring.jacobson R_122 : Set R_122) = {x : R_122 | (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x} :=
  Set.ext fun y => R_122_mem_jacobson_iff (x := y)

/-- The maximal ideal of `ℤ_2 ⋉ ℤ(2^∞)`. -/
@[dart_ring_fact]
theorem R_122_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_122 : Set R_122) = {x | (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  ext x
  exact R_122_mem_jacobson_iff x

/-- **`SUB_6`**: the singular ideal of `T(ℤ₂, ℤ(2^∞))` is its Jacobson radical `{x | 2 ∣ x.fst}`. -/
@[dart_ring_fact]
theorem R_122_singularIdeal_eq :
    (singularIdeal R_122 : Set R_122) = {x | (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x} := by
  ext z
  change z ∈ singularIdeal (TrivSqZeroExt ℤ_[2] Zpinf) ↔ (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst z
  rw [mem_singularIdeal_iff_of_isLeast R_122.soc_ne_zero
    (fun I hI => (Ideal.span_singleton_le_iff_mem _).mpr (R_122.soc_mem_of_ne_bot hI)),
    R_122.soc, R_122.inr_mul, R_122.inr_eq_zero_iff, Zpinf.smul_gen_eq_zero_iff, pow_one,
    Ideal.mem_span_singleton]

/-- **`SUB_8`**: the socle of `T(ℤ₂, ℤ(2^∞))` is the minimum nonzero ideal `(0, 1/2)`. -/
@[dart_ring_fact]
theorem R_122_socle_eq : Ring.socle R_122 = Ideal.span {R_122.soc} :=
  socle_eq_of_isLeast _
    (fun h => R_122.soc_ne_zero (Ideal.span_singleton_eq_bot.mp h))
    (fun _ hI => (Ideal.span_singleton_le_iff_mem _).mpr (R_122.soc_mem_of_ne_bot hI))

end DartLean
