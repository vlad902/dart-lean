module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.PiFactorwise
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Rings.R_104.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000144`: `RING_000177` (`∏_{i=0}^∞ ℚ`) `SUBRING_OF` `RING_000104`
(`∏_{i=1}^∞ ℚ[[X,Y]]`), via the constant power series in each coordinate,
`MvPowerSeries.C : ℚ →+* ℚ[[X,Y]]`, applied factorwise; it is injective since
`constantCoeff` is a left inverse. -/
@[dart_ring_rel]
theorem RR_144 : SubringOf R_177 R_104 :=
  ⟨RingHom.piFactorwise fun _ : ℕ => (MvPowerSeries.C (σ := Fin 2) (R := ℚ)),
    RingHom.piFactorwise_injective _ fun _ =>
      Function.LeftInverse.injective fun a => MvPowerSeries.constantCoeff_C a⟩

end DartLean
