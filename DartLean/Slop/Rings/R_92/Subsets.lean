module

public import DartLean.Slop.Rings.R_91.Properties
public import DartLean.Slop.Rings.R_92.PowerSeries
public import DartLean.Slop.Rings.R_91.Subsets
public import DartLean.Slop.PowerSeries.PowerSeriesJacobson

@[expose] public section

open MvPolynomial

namespace DartLean

@[dart_ring_fact]
theorem R_92_zeroDivisors_eq : zeroDivisors R_92 = {0} := by
  have : IsDomain R_92 := R_92_isDomain
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_92_idempotents_eq : idempotents R_92 = {0, 1} := by
  have : IsDomain R_92 := R_92_isDomain
  dsimp [idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_92_nilpotents_eq : nilpotents R_92 = {0} := by
  have : IsDomain R_92 := R_92_isDomain
  dsimp [nilpotents]; ext x; simp

/-- Under `R_92 ≅ R_91⟦T⟧`, a unit is a series whose constant term is a unit of `R_91`, i.e. a
nonzero real constant. -/
theorem R_92_mem_units_iff (z : R_92) :
    z ∈ units R_92 ↔ ∃ k : ℝ, k ≠ 0 ∧
      PowerSeries.constantCoeff (R_92_equivPowerSeries z) = Ideal.Quotient.mk I_91 (MvPolynomial.C k) := by
  change IsUnit z ↔ _
  rw [← MulEquiv.isUnit_map R_92_equivPowerSeries.toMulEquiv]
  change IsUnit (R_92_equivPowerSeries z) ↔ _
  rw [PowerSeries.isUnit_iff_constantCoeff]
  exact R_91_mem_units_iff _

/-- `units R_92` as a set (`R_92_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_92_units_eq :
    (units R_92 : Set R_92) =
      {z : R_92 | ∃ k : ℝ, k ≠ 0 ∧ PowerSeries.constantCoeff (R_92_equivPowerSeries z) =
        Ideal.Quotient.mk I_91 (MvPolynomial.C k)} :=
  Set.ext fun y => R_92_mem_units_iff (z := y)

/-- `ℝ[x, y]/(x² + y² − 1)` is semiprimitive: a reduced Jacobson ring. -/
theorem R_91_jacobson_eq_bot : Ring.jacobson R_91 = ⊥ := by
  have hJ : IsJacobsonRing R_91 := P_125_R_91.2
  rw [← Ideal.jacobson_bot]
  exact IsJacobsonRing.out hJ Ideal.isRadical_bot

/-- A ring isomorphism carries the Jacobson radical onto the Jacobson radical. -/
theorem mem_jacobson_ringEquiv_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (x : R) : x ∈ Ring.jacobson R ↔ e x ∈ Ring.jacobson S := by
  rw [Ring.mem_jacobson_iff, Ring.mem_jacobson_iff]
  constructor
  · intro h y
    have := (h (e.symm y)).map e.toRingHom
    simpa using this
  · intro h y
    have := (h (e y)).map e.symm.toRingHom
    simpa using this

/-- **The Jacobson radical** of the `(x² + y² − 1)`-adic completion of `ℝ[x, y]`: under
`R_92 ≅ R_91⟦T⟧` it is `T · R_91⟦T⟧` (`J(R_91) = 0`), i.e. the elements with vanishing constant
term. -/
theorem R_92_mem_jacobson_iff (z : R_92) :
    z ∈ Ring.jacobson R_92 ↔ PowerSeries.constantCoeff (R_92_equivPowerSeries z) = 0 := by
  rw [mem_jacobson_ringEquiv_iff R_92_equivPowerSeries, mem_jacobson_powerSeries_iff,
    R_91_jacobson_eq_bot, Ideal.mem_bot]

/-- `Ring.jacobson R_92` as a set (`R_92_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_92_jacobson_eq :
    (Ring.jacobson R_92 : Set R_92) =
      {z : R_92 | PowerSeries.constantCoeff (R_92_equivPowerSeries z) = 0} :=
  Set.ext fun y => R_92_mem_jacobson_iff (z := y)

end DartLean
