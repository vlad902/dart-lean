module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_119.Def
public import Mathlib.GroupTheory.GroupAction.Ring

@[expose] public section

namespace DartLean

namespace RR_51Aux

open Polynomial R_119

theorem shiftR_pow_single (n : ℕ) :
    (shiftR ^ n) (Finsupp.single 0 (1 : ℚ)) = Finsupp.single n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, shiftR, Finsupp.linearCombination_single, one_smul]

/-- `p(R) e₀ = Σ pₙ eₙ` for the right shift `R`. -/
theorem aeval_shiftR_single (p : ℚ[X]) (m : ℕ) :
    (aeval shiftR p) (Finsupp.single 0 (1 : ℚ)) m = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, Finsupp.add_apply, hp, hq, coeff_add]
  | monomial n c =>
    rw [aeval_monomial, mul_apply_eq_comp, shiftR_pow_single, coeff_monomial]
    simp [Module.algebraMap_end_apply, Finsupp.single_apply]

end RR_51Aux

/-- `RINGRELATION_000051`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000119` (the
Toeplitz–Jacobson algebra). The map `aeval y : ℚ[X] → R_119` is injective: in the shift
representation `y ↦ R` and `p(R) e₀` recovers the coefficients of `p`. -/
@[dart_ring_rel]
theorem RR_51 : SubringOf R_7 R_119 :=
  ⟨((Polynomial.aeval R_119.y : Polynomial ℚ →ₐ[ℚ] R_119) : Polynomial ℚ →+* R_119),
    fun p q h => by
    change Polynomial.aeval R_119.y p = Polynomial.aeval R_119.y q at h
    have h' := congrArg (fun z => R_119.rep z (Finsupp.single 0 (1 : ℚ))) h
    simp only [← Polynomial.aeval_algHom_apply, R_119.rep_y] at h'
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    rw [← RR_51Aux.aeval_shiftR_single p m, ← RR_51Aux.aeval_shiftR_single q m, h']⟩

end DartLean
