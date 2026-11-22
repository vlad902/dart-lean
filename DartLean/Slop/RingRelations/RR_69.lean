module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_72.Def
public import DartLean.Slop.Rings.R_11.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000069`: `RING_000072` (Nakayama's quasi-Frobenius ring that isn't Frobenius)
`SUBRING_OF` `RING_000011` (`M_n(F_2)`), at `n = 6`: `R_72 = ↥S_72` is *literally* defined as a
`Subring (Matrix (Fin 6) (Fin 6) (ZMod 2))`, so this is `S_72.subtype`. -/
@[dart_ring_rel]
theorem RR_69 : SubringOf R_72 (R_11 ⟨6, by norm_num⟩) :=
  ⟨S_72.subtype, Subtype.coe_injective⟩

end DartLean
