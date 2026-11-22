module

public import DartLean.Slop.RingTheorems.T_353
public import DartLean.Slop.Rings.R_100080.Def
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiPowerSeries
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Data.EReal.Inv

@[expose] public section

/-! # Hand-written refutations for `P_132` -/

namespace DartLean

/-- **`MP_14` (power series) is FALSE for `P_132`**: same witness as `not_MP_14_P_131`. -/
@[dart_metaproperty]
theorem not_MP_14_P_132 : ¬ MP_14.{u} P_132 := fun h =>
  BoolPolyCompletion.not_P_131_powerSeries (T_353 (h BoolPolyCompletion.P_132_B))

open BoolPolyCompletion in
/-- **`MP_6` (arbitrary products) is FALSE for `P_132`**.  Each factor `𝔽₂⟦X⟧` is
universally catenary (Noetherian Cohen–Macaulay), but `∏_ℕ 𝔽₂⟦X⟧ ≅ (∏_ℕ 𝔽₂)⟦X⟧` is not catenary.
See `DartLean/Slop/Rings/R_100080/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_6_P_132 : ¬ MP_6.{u} P_132 :=
  not_MP_6_of_powerSeries P_132 (fun _ : ULift.{u} ℕ => F.{u})
    (fun _ => R_100080.P_132_powerSeries_F)
    (fun h => R_100080.not_P_131_powerSeries_ulift (T_353 h))

end DartLean
