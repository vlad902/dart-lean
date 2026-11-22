module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_173.Def
public import DartLean.Slop.Rings.R_174.Def

@[expose] public section

namespace DartLean

open EndFinsupp

namespace RR_77

/-- `ℚ·1 + FM_ω(ℚ) ⊆ RCFM_ω(ℚ)`: row `i` of `q·1 + f` is supported in `{i}` together with the
finitely many nonzero columns of `f`. -/
theorem le : R_173Sub ≤ R_174Sub := by
  rintro x ⟨q, hq⟩ i
  refine ((mem_R_173FM.mp hq).union (Set.finite_singleton i)).subset fun j hj => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at h
  refine hj ?_
  have hx : x = (x - algebraMap ℚ _ q) + algebraMap ℚ _ q := by abel
  rw [entry_def, hx, LinearMap.add_apply, h.1, zero_add, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, Finsupp.smul_apply,
    Finsupp.single_apply]
  simp [h.2]

end RR_77

/-- `RINGRELATION_000077`: `RING_000173` (`ℚ + FM_ω(ℚ)`) `SUBRING_OF` `RING_000174`
(`RCFM_ω(ℚ)`). Both are subalgebras of `R_15`, and `R_173Sub ≤ R_174Sub` (`RR_77.le`); the map
is the inclusion. -/
@[dart_ring_rel]
theorem RR_77 : SubringOf R_173 R_174 :=
  ⟨(Subalgebra.inclusion RR_77.le).toRingHom, Subalgebra.inclusion_injective RR_77.le⟩

end DartLean
