module

public import DartLean.Slop.Rings.R_213.Basic
public import DartLean.Slop.Rings.R_212.Subsets

@[expose] public section

namespace DartLean

universe u

/-- A power series over `R_212` is a unit iff its constant term avoids both maximal ideals of
`R_212`. -/
theorem R_213_mem_units_iff (prm : R_212.Param.{u}) (f : R_213 prm) :
    f ∈ units (R_213 prm) ↔
      evM_212' prm (R_213.cc prm f) ≠ 0 ∧ evQ_212' prm (R_213.cc prm f) ≠ 0 := by
  change IsUnit f ↔ _
  rw [R_213.isUnit_iff_cc, R_212.isUnit_iff]

/-- `units (R_213 prm)` as a set (`R_213_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_213_units_eq (prm : R_213.Param.{u}) :
    (units (R_213 prm) : Set (R_213 prm)) =
      {f : R_213 prm | evM_212' prm (R_213.cc prm f) ≠ 0 ∧ evQ_212' prm (R_213.cc prm f) ≠ 0} :=
  Set.ext fun y => R_213_mem_units_iff (f := y)


/-- **The Jacobson radical** of `R_212⟦X⟧`: the series whose constant term lies in
`J(R_212) = M ∩ Q`. -/
theorem R_213_mem_jacobson_iff (prm : R_212.Param.{u}) (f : R_213 prm) :
    f ∈ Ring.jacobson (R_213 prm) ↔
      evM_212' prm (R_213.cc prm f) = 0 ∧ evQ_212' prm (R_213.cc prm f) = 0 := by
  change f ∈ Ring.jacobson (PowerSeries (R_212 prm)) ↔ _
  rw [mem_jacobson_powerSeries_iff, R_212_mem_jacobson_iff]
  rfl

/-- `Ring.jacobson (R_213 prm)` as a set (`R_213_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_213_jacobson_eq (prm : R_213.Param.{u}) :
    (Ring.jacobson (R_213 prm) : Set (R_213 prm)) =
      {f : R_213 prm | evM_212' prm (R_213.cc prm f) = 0 ∧ evQ_212' prm (R_213.cc prm f) = 0} :=
  Set.ext fun y => R_213_mem_jacobson_iff (f := y)


/-- **Zero divisors** of `R_212⟦X⟧`: the series all of whose coefficients lie in one of Frohn's
primes `P_i` of `R_212` (`R_212_mem_zeroDivisors_iff`).  Such a series is killed by the constant
`annFrohn i`; conversely `g f = 0`, `g ≠ 0` forces `f ↦ 0` in the domain `(R_212/P_i)⟦X⟧` for
any `P_i` missing a coefficient of `g`. -/
theorem R_213_mem_zeroDivisors_iff (prm : R_212.Param.{u}) (f : R_213 prm) :
    f ∈ zeroDivisors (R_213 prm) ↔
      ∃ i, ∀ n, PowerSeries.coeff (R := R_212 prm) n f ∈ R_212.frohnPrime' prm (R_212.V i) := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨g, hg, hgf⟩
    change PowerSeries (R_212 prm) at f g
    obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n g ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (PowerSeries.ext fun n => by simpa using h n)
    obtain ⟨j, hj⟩ : ∃ j, PowerSeries.coeff n g ∉ R_212.frohnPrime' prm (R_212.V j) := by
      by_contra h
      push Not at h
      exact hn (R_212.eq_zero_of_forall_mem_frohnPrime' prm _ h)
    refine ⟨j, fun m => ?_⟩
    set P := R_212.frohnPrime' prm (R_212.V j)
    have : P.IsPrime := R_212.isPrime_frohnPrime' prm
    let φ := PowerSeries.map (Ideal.Quotient.mk P)
    have hφg : φ g ≠ 0 := by
      intro h
      apply hj
      have := congrArg (PowerSeries.coeff n) h
      rw [PowerSeries.coeff_map, map_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hφ : φ g * φ f = 0 := by
      have h := congrArg φ hgf
      rw [map_zero] at h
      rw [← map_mul]
      exact h
    have hφf : φ f = 0 := (mul_eq_zero.mp hφ).resolve_left hφg
    have := congrArg (PowerSeries.coeff m) hφf
    rw [PowerSeries.coeff_map, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · rintro ⟨i, hi⟩
    refine ⟨PowerSeries.C (algebraMap (R_212Base prm) (R_212 prm) (R_212.annFrohn prm i)), ?_, ?_⟩
    · exact fun h => R_212.annFrohn'_ne_zero prm i
        (PowerSeries.C_injective (h.trans (map_zero _).symm))
    · change PowerSeries (R_212 prm) at f
      refine PowerSeries.ext fun n => ?_
      change PowerSeries.coeff n ((PowerSeries.C (algebraMap (R_212Base prm) (R_212 prm)
        (R_212.annFrohn prm i)) : PowerSeries (R_212 prm)) * f) = PowerSeries.coeff n 0
      rw [PowerSeries.coeff_C_mul, map_zero]
      exact R_212.annFrohn'_mul_eq_zero prm (hi n)

/-- `zeroDivisors (R_213 prm)` as a set (`R_213_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_213_zeroDivisors_eq (prm : R_213.Param.{u}) :
    (zeroDivisors (R_213 prm) : Set (R_213 prm)) =
      {f : R_213 prm | ∃ i, ∀ n, PowerSeries.coeff (R := R_212 prm) n f ∈ R_212.frohnPrime' prm
        (R_212.V i)} :=
  Set.ext fun y => R_213_mem_zeroDivisors_iff (f := y)


end DartLean
