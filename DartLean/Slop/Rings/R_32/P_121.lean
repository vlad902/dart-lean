module

public import DartLean.Slop.CommutativeAlgebra.GorensteinHypersurface
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.Rings.R_32.Def
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

open Polynomial

namespace DartLean

/-- `x² − 1 ≠ 0` in `ℤ[x]`. -/
theorem R_32_gen_ne_zero : (X ^ 2 - 1 : Polynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 2) h
  simp at this

/-- **`RING_000032 = ℤ[x]/(x² − 1)` is Gorenstein** (`PROP_000121`): `ℤ[x]` is a regular domain
(polynomial ring over the Dedekind domain `ℤ`) and `x² − 1 ≠ 0`, so every localization of
`ℤ[x]/(x² − 1)` is a regular local ring modulo a regular element, hence Gorenstein
(Bruns–Herzog, *Cohen–Macaulay Rings*, Prop. 3.1.19(b), 3.1.20;
`isGorensteinRing_quotient_of_isRegularRing`). -/
@[dart_ring_property]
theorem P_121_R_32 : P_121 R_32 := by
  dsimp [P_121]
  have hG : IsGorensteinRing R_32 :=
    isGorensteinRing_quotient_of_isRegularRing (R := Polynomial ℤ) R_32_gen_ne_zero
  have hN : IsNoetherianRing R_32 := Ideal.Quotient.isNoetherianRing _
  exact ⟨⟨⟨mul_comm⟩⟩, hN, hG⟩

end DartLean
