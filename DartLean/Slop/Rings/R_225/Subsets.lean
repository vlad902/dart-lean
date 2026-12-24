module

public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_225.Properties
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! # The maximal ideal, Jacobson radical, units and zero divisors of continuous germs -/

namespace DartLean

@[dart_ring_fact]
theorem R_225_maximalIdeal_eq : IsLocalRing.maximalIdeal R_225 = RingHom.ker R_225.eval :=
  Ideal.ext R_225.mem_maximalIdeal_iff

@[dart_ring_fact]
theorem R_225_jacobson_eq : Ring.jacobson R_225 = RingHom.ker R_225.eval :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_225).trans R_225_maximalIdeal_eq

/-- The units are the germs that do not vanish at zero. -/
@[dart_ring_fact]
theorem R_225_units_eq : units R_225 = {a : R_225 | R_225.eval a ≠ 0} := by
  rw [units_eq_compl_maximalIdeal]
  ext a
  exact (R_225.mem_maximalIdeal_iff a).not

open R_225 Filter Topology in
/-- The zero divisors are the germs whose zero set has interior points arbitrarily close to `0`. -/
@[dart_ring_fact]
theorem R_225_zeroDivisors_eq : zeroDivisors R_225 =
    {a : R_225 | ∃ (f : ℝ → ℝ) (hf : ContinuousNearZero f), mk f hf = a ∧
      (0 : ℝ) ∈ closure (interior {t | f t = 0})} := by
  ext a
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hya⟩
    obtain ⟨g, hg, rfl⟩ := exists_eq_mk y
    obtain ⟨f, hf, rfl⟩ := exists_eq_mk a
    refine ⟨f, hf, rfl, mem_closure_iff_frequently.mpr ?_⟩
    have hfreq : ∃ᶠ t in 𝓝 (0 : ℝ), g t ≠ 0 := fun h => hy ((eq_zero_iff rfl).mpr (by simpa using h))
    refine (hfreq.and_eventually (hg.and ((eq_zero_iff rfl).mp hya).eventually_nhds)).mono ?_
    rintro t ⟨hgt, hgc, h0⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hgc.eventually_ne hgt, h0] with x hx hx0
    exact (mul_eq_zero.mp (show g x * f x = 0 from hx0)).resolve_left hx
  · rintro ⟨f, hf, rfl, hcl⟩
    obtain ⟨φ, hsupp, hφ, -⟩ :=
      (isOpen_interior (s := {t : ℝ | f t = 0})).exists_contDiff_support_eq (n := 0)
    refine ⟨mk φ (.of_continuous hφ.continuous), fun h => ?_, (eq_zero_iff rfl).mpr (.of_forall ?_)⟩
    · obtain ⟨t, ht, hφt⟩ :=
        ((mem_closure_iff_frequently.mp hcl).and_eventually ((eq_zero_iff rfl).mp h)).exists
      exact (hsupp ▸ ht : t ∈ Function.support φ) hφt
    · intro t
      change φ t * f t = 0
      by_cases ht : φ t = 0
      · rw [ht, zero_mul]
      · have : t ∈ interior {t | f t = 0} := hsupp ▸ ht
        rw [show f t = 0 from interior_subset (s := {t | f t = 0}) this, mul_zero]

end DartLean
