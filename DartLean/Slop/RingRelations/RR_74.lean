module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_173.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000074`: `RING_000173` (`ℚ + FM_ω(ℚ)`) `SUBRING_OF` `RING_000093`
(Michler & Villamayor's right-not-left V ring, `ℚ + soc(R_15)`).
Both are subalgebras of `R_15` and `R_173Sub ≤ R_93Sub`; the map is the inclusion. -/
@[dart_ring_rel]
theorem RR_74 : SubringOf R_173 R_93 :=
  ⟨(Subalgebra.inclusion R_173Sub_le_R_93Sub).toRingHom,
    Subalgebra.inclusion_injective R_173Sub_le_R_93Sub⟩

end DartLean
