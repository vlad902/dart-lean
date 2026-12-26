module

public import DartLean.Slop.Dimension.BooleanPolyCompletionNotCatenary
public import DartLean.Slop.PowerSeries.PowerSeriesCohenMacaulay
public import DartLean.Slop.Products.PiPowerSeries

@[expose] public section

/-! # `R_100080 = ∏_ℕ 𝔽₂⟦X⟧` is not catenary, although each factor is universally catenary

Each factor `𝔽₂⟦X⟧` is Noetherian and Cohen–Macaulay (power series over a field), hence
universally catenary (`isUniversallyCatenaryRing_of_isCohenMacaulayRing`).  The product
`∏_ℕ 𝔽₂⟦X⟧` is `(∏_ℕ 𝔽₂)⟦X⟧` (`piPowerSeriesRingEquiv`), which is not catenary
(`BoolPolyCompletion.not_P_131_powerSeries`, the ultrafilter-order argument).  This refutes
`MP_6` (arbitrary products) for `P_131` (catenary) and `P_132` (universally catenary): see
`not_MP_6_P_131` and `not_MP_6_P_132`. -/

noncomputable section

namespace DartLean

universe u

open BoolPolyCompletion

/-- `R_100080 = ∏_ℕ 𝔽₂⟦X⟧`, a countable product of complete DVRs. -/
abbrev R_100080 : Type u := ULift.{u} ℕ → PowerSeries F.{u}

namespace R_100080

/-- `F⟦X⟧ = 𝔽₂⟦X⟧` is universally catenary. -/
theorem P_132_powerSeries_F : P_132.left (PowerSeries F.{u}) := by
  refine ⟨inferInstance, ?_⟩
  change IsUniversallyCatenaryRing (PowerSeries F)
  have : IsCohenMacaulayRing F.{u} := isCohenMacaulayRing_of_field _
  exact isUniversallyCatenaryRing_of_isCohenMacaulayRing

/-- Reindexing the product `∏_ℕ 𝔽₂` along `ULift ℕ ≃ ℕ`, inside power series. -/
def powerSeriesReindex : PowerSeries B.{u} ≃+* PowerSeries (ULift.{u} ℕ → F.{u}) :=
  let e : B.{u} ≃+* (ULift.{u} ℕ → F.{u}) :=
    RingEquiv.piCongrLeft (fun _ => F.{u}) Equiv.ulift.symm
  RingEquiv.ofRingHom (_root_.PowerSeries.map e.toRingHom) (_root_.PowerSeries.map e.symm.toRingHom)
    (by ext; simp) (by ext; simp)

theorem not_P_131_powerSeries_ulift :
    ¬ P_131.left (PowerSeries (ULift.{u} ℕ → F.{u})) := fun h =>
  not_P_131_powerSeries (P_131.well_defined powerSeriesReindex.symm h)

end R_100080

/-- **`R_100080` is not catenary.** -/
theorem not_P_131_R_100080 : ¬ P_131 R_100080.{u} := fun h =>
  R_100080.not_P_131_powerSeries_ulift
    (P_131.well_defined (piPowerSeriesRingEquiv (fun _ : ULift.{u} ℕ => F.{u})).symm h)

end DartLean
