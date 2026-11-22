module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_41.Def
public import DartLean.Slop.Rings.R_16.Def

@[expose] public section

namespace DartLean

/-- `R_41Subring ≤ UpperTri.UT 4 (ZMod 2)`, as subrings of `M₄(F₂)`: every entry of `R_41Mat`
strictly below the diagonal is `0`. -/
theorem R_41Subring_le_UT : R_41Subring ≤ UpperTri.UT 4 (ZMod 2) := by
  rintro _ ⟨a, b, c, d, e, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [R_41Mat]

/-- `RINGRELATION_000067`: `RING_000041` (right-not-left Kasch ring) `SUBRING_OF`
`RING_000016` (`T_n(F_2)`), at `n = 4`: `R_41Subring ≤ UpperTri.UT 4 (ZMod 2)` inside
`M₄(F₂)` (`R_41Subring_le_UT`), via `Subring.inclusion`. -/
@[dart_ring_rel]
theorem RR_67 : SubringOf R_41 (R_16 ⟨4, by norm_num⟩) :=
  ⟨Subring.inclusion R_41Subring_le_UT, Subring.inclusion_injective R_41Subring_le_UT⟩

end DartLean
