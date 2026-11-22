module

public import DartLean.Slop.RingRelations.RR_145
public import DartLean.Slop.Rings.R_174.Def

@[expose] public section

namespace DartLean

open EndFinsupp R_176

/-- `RINGRELATION_000146`: `RING_000177` (`∏_{i=0}^∞ ℚ`) `SUBRING_OF` `RING_000174`
(`RCFM_ω(ℚ)`). The map sends `q` to the diagonal matrix `diag(q)` (`RR_145.diagRingHom`), whose
row `i` is supported in `{i}`. -/
@[dart_ring_rel]
theorem RR_146 : SubringOf R_177 R_174 :=
  ⟨RR_145.diagRingHom.codRestrict R_174Sub.toSubring fun q i =>
      (Set.finite_singleton i).subset fun j hj => by
        by_contra h
        exact hj (by rw [RR_145.diagRingHom_apply, entry_diagEnd, ite_eq_right (Ne.symm h)]),
    fun _ _ h => RR_145.diagRingHom_injective (congrArg Subtype.val h)⟩

end DartLean
