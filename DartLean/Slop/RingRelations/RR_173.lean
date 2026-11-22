module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_193.Def
public import DartLean.Slop.Rings.R_36.Def

@[expose] public section

namespace DartLean

/-- Every integer-valued polynomial has an integer constant term (evaluate the defining condition
at `z = 0`, and `p.eval 0 = p.coeff 0`), so `Int(ℤ) ⊆ ℤ + xℚ[x]` as subrings of `ℚ[X]`. -/
theorem R_193_le_R_36 : R_193 ≤ R_36 := by
  intro p hp
  obtain ⟨k, hk⟩ := hp 0
  refine ⟨k, ?_⟩
  rwa [Polynomial.coeff_zero_eq_eval_zero]

/-- `RINGRELATION_000173`: `RING_000193` (`Int(ℤ)`, the integer-valued polynomials) `SUBRING_OF`
`RING_000036` (`ℤ + xℚ[x]`). -/
@[dart_ring_rel]
theorem RR_173 : SubringOf R_193 R_36 :=
  ⟨Subring.inclusion R_193_le_R_36, Subring.inclusion_injective R_193_le_R_36⟩

end DartLean
