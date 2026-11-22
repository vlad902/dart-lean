module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_54.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000164`: `RING_000069` (`ℤ_(2)`) `SUBRING_OF` `RING_000054` (Clark's uniserial
ring `T(ℤ_(2), ℚ/ℤ_(2))`). `R_69` is literally the first coordinate ring of the trivial
square-zero extension `R_54 = TrivSqZeroExt R_69 Zpinf`, and `TrivSqZeroExt.inl` is the
(injective) inclusion of that coordinate ring. -/
@[dart_ring_rel]
theorem RR_164 : SubringOf R_69 R_54 :=
  ⟨TrivSqZeroExt.inlHom R_69 Zpinf, TrivSqZeroExt.inl_injective⟩

end DartLean
