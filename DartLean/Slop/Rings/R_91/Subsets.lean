module

public import DartLean.Slop.Rings.R_91.P_114
public import DartLean.Ring

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace DartLean

@[dart_ring_fact]
theorem R_91_zeroDivisors_eq : zeroDivisors R_91 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_91_idempotents_eq : idempotents R_91 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_91_nilpotents_eq : nilpotents R_91 = {0} := by
  dsimp [nilpotents]; ext x; simp

theorem R_91_equivS_C (k : ℝ) :
    R_91_equivS (Ideal.Quotient.mk I_91 (MvPolynomial.C k)) = ι_91 (Polynomial.C k) := by
  erw [Ideal.quotientEquiv_mk]
  simp only [mvPolyFinTwoEquiv, Nat.reduceAdd, mvPolyFinOneEquiv, RingEquiv.coe_trans,
    RingEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Function.comp_apply,
    finSuccEquiv_apply, eval₂Hom_C, RingHom.coe_comp, Polynomial.mapEquiv_apply,
    RingEquiv.toRingHom_trans, AlgEquiv.toRingEquiv_toRingHom, Polynomial.map_C, RingHom.coe_coe,
    isEmptyAlgEquiv_apply, coeff_C, ↓reduceIte]
  rfl

/-- The units of the ring of real trigonometric polynomials `ℝ[x, y]/(x² + y² − 1)` are the
nonzero real constants. -/
theorem R_91_mem_units_iff (z : R_91) :
    z ∈ units R_91 ↔ ∃ k : ℝ, k ≠ 0 ∧ z = Ideal.Quotient.mk I_91 (MvPolynomial.C k) := by
  change IsUnit z ↔ _
  rw [← MulEquiv.isUnit_map R_91_equivS.toMulEquiv]
  change IsUnit (R_91_equivS z) ↔ _
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := R_91_rep (R_91_equivS z)
    rw [hab] at h
    obtain ⟨k, hk, hk'⟩ := R_91_isUnit h
    refine ⟨k, hk, R_91_equivS.injective ?_⟩
    rw [hab, hk', R_91_equivS_C]
  · rintro ⟨k, hk, rfl⟩
    rw [R_91_equivS_C]
    exact (IsUnit.mk0 k hk).map (ι_91.comp Polynomial.C)

/-- `units R_91` as a set (`R_91_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_91_units_eq :
    (units R_91 : Set R_91) =
      {z : R_91 | ∃ k : ℝ, k ≠ 0 ∧ z = Ideal.Quotient.mk I_91 (MvPolynomial.C k)} :=
  Set.ext fun y => R_91_mem_units_iff (z := y)

end DartLean
