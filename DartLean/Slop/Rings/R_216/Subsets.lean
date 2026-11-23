module

public import DartLean.Slop.Rings.R_216.Basic
public import DartLean.Ring
public import DartLean.Slop.Polynomial.MvPolynomialSqZeroDims
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Rings.R_216.Dimension
public import DartLean.Slop.RingTheorems.T_100451
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

/-! # DART's recorded subsets of `RING_000216 = 𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²`

The Jacobson radical, the nilpotents and the maximal ideal are all
`R_216.m = (W, X, Y, Z)/(W, X, Y, Z)²`; the units are the elements with nonzero constant term
(`R_216.ev x ≠ 0`); the idempotents are `{0, 1}`.  All are specializations of
`DartLean.MvPolynomialSqZero` (see `R_216/Basic.lean`). -/

namespace DartLean

@[dart_ring_fact]
theorem R_216_jacobson_eq : Ring.jacobson R_216 = R_216.m := R_216.jacobson_eq

/-- The units are the elements with nonzero constant term. -/
@[dart_ring_fact]
theorem R_216_units_eq : units R_216 = {x : R_216 | R_216.ev x ≠ 0} := by
  ext x
  exact R_216.isUnit_iff x

@[dart_ring_fact]
theorem R_216_nilpotents_eq : nilpotents R_216 = (R_216.m : Set R_216) := by
  ext x
  exact (R_216.isNilpotent_iff x).trans R_216.mem_m.symm

@[dart_ring_fact]
theorem R_216_maximalIdeal_eq : IsLocalRing.maximalIdeal R_216 = R_216.m := R_216.maximalIdeal_eq

@[dart_ring_fact]
theorem R_216_idempotents_eq : idempotents R_216 = {0, 1} := by
  ext x
  exact R_216.isIdempotentElem_iff x

/-- The socle is `𝔪`: every nonzero element of `𝔪` spans a two-element minimal ideal. -/
@[dart_ring_fact]
theorem R_216_socle_eq : Ring.socle R_216 = R_216.m :=
  (MvPolynomialSqZero.socle_eq (σ := Fin 4) (k := ZMod 2)).trans R_216.ker_ev

/-- The right socle is again `𝔪` (`R_216` is commutative). -/
@[dart_ring_fact]
theorem R_216_socle_op_eq :
    (Ring.socle R_216ᵐᵒᵖ : Set R_216ᵐᵒᵖ) = MulOpposite.op '' (R_216.m : Set R_216) :=
  coe_socle_op_eq _ (by rw [R_216_socle_eq])

/-- The singular ideal is `𝔪`: `R_216` is commutative of Krull dimension `0`
(`R_216_krullDim_eq`), so its singular ideal is its Jacobson radical (`T_100451`). -/
@[dart_ring_fact]
theorem R_216_singularIdeal_eq : (singularIdeal R_216 : Set R_216) = R_216.m := by
  rw [singularIdeal_eq_jacobson_of_ringClassicalKrullDim_eq_zero R_216_krullDim_eq,
    R_216_jacobson_eq]

/-- The right singular ideal is again `𝔪` (`R_216` is commutative). -/
@[dart_ring_fact]
theorem R_216_singularIdeal_op_eq :
    (singularIdeal R_216ᵐᵒᵖ : Set R_216ᵐᵒᵖ) = MulOpposite.op '' (R_216.m : Set R_216) :=
  coe_singularIdeal_op_eq _ R_216_singularIdeal_eq

/-- The zero divisors are `𝔪`: a finite ring's zero divisors are its nonunits. -/
@[dart_ring_fact]
theorem R_216_zeroDivisors_eq : zeroDivisors R_216 = (R_216.m : Set R_216) := by
  rw [zeroDivisors_eq_compl_units_of_finite, R_216_units_eq]
  ext x
  simp [R_216.mem_m]

/-- The prime radical is `𝔪`: in a commutative ring it is the set of nilpotents. -/
@[dart_ring_fact]
theorem R_216_primeRadical_eq : (primeRadical R_216 : Set R_216) = R_216.m := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_216_nilpotents_eq]

end DartLean
