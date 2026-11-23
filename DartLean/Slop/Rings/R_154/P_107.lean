module

public import DartLean.Slop.Divisibility.GaussianApprox
public import DartLean.Slop.Rings.R_154.Structure
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox

namespace R_154

/-- `2 + i` as a complex number. -/
noncomputable abbrev piBarC : ℂ := ((piGaussBar : GaussianInt) : ℂ)

theorem conj_piBarC : (starRingEnd ℂ) piBarC = piC := by
  rw [piBarC, ← GaussianInt.toComplex_star]; rfl

/-- The diagonal element `(2 + i, 0)`. -/
noncomputable def dBar : R_154 := diag ⟨piBarC, gaussInt_mem_Vcap _⟩

theorem mk_mul_mk_eq_zero_of_alpha {x y : R_154Sub} (hx : alpha x = 0) (hy : alpha y = 0) :
    mk x * mk y = 0 := by
  rw [← map_mul, mk_eq_zero_iff, alpha_mul, hx, zero_mul, vee_mul, hx, hy, map_zero, zero_mul,
    mul_zero, add_zero]
  exact ⟨rfl, V₁.zero_mem⟩

/-- `M · M = 0`. -/
theorem mul_eq_zero_of_mem_Mideal {m c : R_154} (hm : m ∈ Mideal) (hc : c ∈ Mideal) :
    m * c = 0 := by
  obtain ⟨μ, rfl⟩ := mk_surjective m
  obtain ⟨γ, rfl⟩ := mk_surjective c
  exact mk_mul_mk_eq_zero_of_alpha (mem_Mideal_mk.mp hm) (mem_Mideal_mk.mp hc)

end R_154

end DartLean
