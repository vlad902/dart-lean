module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_177.Def
public import DartLean.Slop.Rings.R_176.Diagonal

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000149`: `RING_000177` (`∏_{i=0}^\infty ℚ`) `IMAGE_OF` `RING_000176`
(`T_ω(ℚ)`), via `R_176.diagHom`, already proved surjective in `Slop/Rings/R_176/Diagonal.lean` —
DaRT's note: "Quotient by the ideal of the strictly upper triangular matrices" (the kernel of
`diagHom`, `R_176.mem_ker_diagHom_iff`). -/
@[dart_ring_rel]
theorem RR_149 : ImageOf R_177 R_176 := ⟨R_176.diagHom, R_176.diagHom_surjective⟩

end DartLean
