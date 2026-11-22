module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_44.Def
public import DartLean.Slop.Rings.R_173.Def

@[expose] public section

namespace DartLean

namespace RR_75

/-- Bass's ring `ℚ·1 + S` sits inside `ℚ·1 + FM_ω(ℚ)`: an element of `S` has only finitely many
nonzero columns. -/
theorem le : R_44Subalg ≤ R_173Sub := by
  rintro _ ⟨c, s, ⟨-, n, hn⟩, rfl⟩
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, add_sub_cancel_left]
  refine (Set.finite_Iio n).subset fun j hj => ?_
  by_contra h
  exact hj (hn j (not_lt.mp h))

end RR_75

/-- `RINGRELATION_000075`: `RING_000044` (Bass's right-not-left perfect ring) `SUBRING_OF`
`RING_000173` (`ℚ + FM_ω(ℚ)`). Both are subalgebras of `R_15`, and `R_44Subalg ≤ R_173Sub`
(`RR_75.le`); the map is the inclusion. -/
@[dart_ring_rel]
theorem RR_75 : SubringOf R_44 R_173 :=
  ⟨(Subalgebra.inclusion RR_75.le).toRingHom, Subalgebra.inclusion_injective RR_75.le⟩

end DartLean
