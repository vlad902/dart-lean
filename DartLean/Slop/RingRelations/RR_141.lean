module

public import DartLean.Slop.RingRelations.RR_142
public import DartLean.Slop.Rings.R_7.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000141`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000176` (`T_ω(ℚ)`).
`ℚ[x] ⊆ ℚ⟦x⟧` followed by the upper triangular Toeplitz representation `RR_142.toR176`; concretely
`x` goes to the down-shift `eⱼ ↦ e_{j-1}` (`RR_142.N`). -/
@[dart_ring_rel]
theorem RR_141 : SubringOf R_7 R_176 :=
  ⟨RR_142.toR176.comp (Polynomial.coeToPowerSeries.ringHom : Polynomial ℚ →+* PowerSeries ℚ),
    RR_142.toR176_injective.comp (Polynomial.coe_injective ℚ)⟩

end DartLean
