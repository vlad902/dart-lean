module

public import DartLean.RingProperties.P_160.Def

@[expose] public section

universe u

namespace DartLean

/-! # Shared engine for the `¬ DVR` rules (T_100493–T_100496)

All four rules use only that a DVR is a commutative domain with a nonzero non-unit (a
uniformizer).  `DVRRef.of_P_160` extracts exactly that, with the domain property stated
elementwise so that callers can stay over the bare `Ring` instance. -/

namespace DVRRef

/-- A DVR is commutative, has no zero divisors, and has a nonzero non-unit `ϖ` lying in every
ideal of the form `1 + yϖ` being a unit (i.e. `ϖ` is in the Jacobson radical). -/
theorem of_P_160 {R : Type u} [Ring R] (h : P_160 R) :
    IsMulCommutative R ∧ (∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) ∧
      ∃ ϖ : R, ϖ ≠ 0 ∧ ¬ IsUnit ϖ ∧ ∀ y : R, IsUnit (1 + y * ϖ) := by
  obtain ⟨hc, hdom, hdvr⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  refine ⟨hc, fun a b => mul_eq_zero.mp, ϖ, hϖ.ne_zero, hϖ.not_isUnit, fun y => ?_⟩
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 + y * ϖ) (b := -(y * ϖ))
    (by ring) with hu | hu
  · exact hu
  · exact absurd hu ((IsLocalRing.mem_maximalIdeal _).mp
      (neg_mem (Ideal.mul_mem_left _ y hϖm)))

/-- In a commutative ring, a one-sided inverse makes an element a unit. -/
theorem isUnit_of_mul_eq_one' {R : Type u} [Ring R] (hc : IsMulCommutative R) {c x : R}
    (h : c * x = 1) : IsUnit x :=
  ⟨⟨x, c, by rw [hc.is_comm.comm]; exact h, h⟩, rfl⟩

end DVRRef

end DartLean
