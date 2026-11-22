module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.PiFactorwise
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Rings.R_104.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000150`: `RING_000177` (`∏_{i=0}^∞ ℚ`) `IMAGE_OF` `RING_000104`
(`∏_{i=1}^∞ ℚ[[X,Y]]`), via the constant-term map `MvPowerSeries.constantCoeff : ℚ[[X,Y]] →+* ℚ`,
applied factorwise; it is surjective since `MvPowerSeries.C` is a section. -/
@[dart_ring_rel]
theorem RR_150 : ImageOf R_177 R_104 :=
  ⟨RingHom.piFactorwise fun _ : ℕ => (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ)),
    RingHom.piFactorwise_surjective _ fun _ q =>
      ⟨MvPowerSeries.C (σ := Fin 2) (R := ℚ) q, MvPowerSeries.constantCoeff_C q⟩⟩

end DartLean
