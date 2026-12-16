module

public import DartLean.Slop.OreExtension.WeylDivisionRing
public import DartLean.Slop.Rings.R_66.Noetherian
public import Mathlib.RingTheory.OreLocalization.Ring

@[expose] public section

/-! # `RING_000125` — the second Weyl algebra over `ℚ`

In the iterated differential polynomial presentation, the first Weyl pair comes from
`R_66`. The polynomial variable `x₂` is central over the first copy, and the second
derivative `∂₂` acts on the polynomial coefficients by ordinary differentiation in `x₂`.
-/

namespace DartLean

open Polynomial

namespace R_125

/-- Differentiation in the second polynomial variable. -/
noncomputable def derivative : RingDerivation (R_66[X]) where
  toFun := Polynomial.derivative
  map_add' _ _ := derivative_add
  leibniz' _ _ := derivative_mul

end R_125

/-- The second Weyl algebra as an iterated differential polynomial ring. -/
@[implicit_reducible]
noncomputable def R_125 := DiffPoly R_125.derivative

noncomputable instance : Ring R_125 := inferInstanceAs (Ring (DiffPoly R_125.derivative))

instance : IsDomain R_125 := by
  have := R_66_isDomain
  exact DiffPoly.isDomain

attribute [dart_ring] R_125

namespace R_125

/-- The first Weyl algebra embeds as the constants in the second pair of variables. -/
noncomputable def ι : R_66 →+* R_125 := (DiffPoly.C derivative).comp C

theorem ι_injective : Function.Injective ι :=
  (DiffPoly.C_injective derivative).comp C_injective

theorem leftNoetherian : IsNoetherianRing R_125 := by
  have := R_66_isNoetherianRing
  have := WeylDiv.isNoetherianRing_polynomial R_66
  exact DiffPoly.isNoetherianRing

/-- The second Weyl algebra is left Ore, since it is a left Noetherian domain. -/
noncomputable instance : OreLocalization.OreSet (nonZeroDivisors R_125) := by
  letI := leftNoetherian
  exact GoldieQuotient.oreSet fun a h => by simpa using h 1

/-- The classical division ring of fractions of the second Weyl algebra. -/
@[implicit_reducible]
noncomputable def Frac := OreLocalization (nonZeroDivisors R_125) R_125

noncomputable instance : DivisionRing Frac :=
  inferInstanceAs (DivisionRing (OreLocalization (nonZeroDivisors R_125) R_125))

/-- The embedding in the classical division ring of fractions. -/
noncomputable def toFrac : R_125 →+* Frac := GoldieQuotient.ι

theorem toFrac_injective : Function.Injective toFrac := GoldieQuotient.ι_injective

end R_125

end DartLean
