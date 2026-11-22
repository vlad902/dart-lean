module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_96.Def
public import DartLean.Slop.Rings.R_95.Def

@[expose] public section

namespace DartLean

namespace RR_147

/-- `EvConst` is monotone in its subring parameter: `S ≤ S'` gives `EvConst S ≤ EvConst S'`. -/
theorem evConst_mono {D : Type*} [CommRing D] {S S' : Subring D} (h : S ≤ S') :
    EvConst S ≤ EvConst S' := fun _ ⟨b, hb, N, hN⟩ => ⟨b, h hb, N, hN⟩

theorem S_96_le_S_95 : S_96 ≤ S_95 := S_96_eq_bot ▸ bot_le

end RR_147

/-- `RINGRELATION_000147`: `RING_000096` (`R(ℚ, ℤ)`, a reduced `I₀` ring that is not exchange)
`SUBRING_OF` `RING_000095` (`R(ℚ, ℤ_(2))`, a reduced exchange ring which is not semiregular).
Both are `EvConst` of the same ambient ring `ℚ`, and `S_96 = ⊥ ≤ S_95`, so `EvConst` is monotone
between them. -/
@[dart_ring_rel]
theorem RR_147 : SubringOf R_96 R_95 :=
  ⟨Subring.inclusion (RR_147.evConst_mono RR_147.S_96_le_S_95),
    Subring.inclusion_injective _⟩

end DartLean
