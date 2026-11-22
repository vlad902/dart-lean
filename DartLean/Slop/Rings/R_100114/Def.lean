module

public import DartLean.Slop.Modules.PruferPadic
public import DartLean.Slop.Rings.R_69.Def
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-! # `R_100114`: `M₂(RING_000054)`

`R_100114 = M₂(R_54)`, the `2 × 2` matrix ring over `R_54 = T(ℤ_(2), ℤ(2^∞))`, the trivial extension
of the non-complete DVR `ℤ_(2)` by its injective hull. `R_54` is continuous (dual) but not
self-injective, so by Utumi, *On continuous rings and self injective rings*, Trans. AMS 118 (1965),
158–173, Cor. 8.4, `M₂(R_54)` is not continuous. `Properties.lean` proves it is not even CS, and
that it is left Kasch but neither left dual, left simple-injective nor left F-injective. -/

namespace DartLean

namespace R_54

/-- `M₂(R_54)` (over the underlying `TrivSqZeroExt` type, definitionally `R_54`). -/
abbrev M2 := Matrix (Fin 2) (Fin 2) (TrivSqZeroExt R_69 Zpinf)

end R_54

/-- Ring `R_100114`: `M₂(R_54)`. -/
abbrev R_100114 := R_54.M2

end DartLean
