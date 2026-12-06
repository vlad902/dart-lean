module

public import DartLean.Slop.RingRelations.RR_240
public import DartLean.Slop.Rings.R_223.Def

@[expose] public section

/-! # `RING_000209` (eventually constant sequences in `ℚ`) is an image of `RING_000223` (`R_222⟦X⟧`)

The constant coefficient `R_223 → R_222` (`RR_236`) followed by the diagonal `R_222 → R_209`
(`RR_240`) is a surjective ring map; its kernel is `J(R_223)`, so `R_223 / J(R_223) ≅ R_209`.
Not a DaRT row. -/

namespace DartLean

/-- `RING_000209` `IMAGE_OF` `RING_000223`: `t ↦ (diagonal of the constant coefficient of t)`. -/
@[dart_ring_rel]
theorem RR_100026 : ImageOf R_209 R_223 :=
  ⟨RR_240.diag.comp PowerSeries.constantCoeff,
    (RR_240.diag_surjective).comp fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩⟩

end DartLean
