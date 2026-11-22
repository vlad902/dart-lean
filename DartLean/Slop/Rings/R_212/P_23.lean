module

public import DartLean.Slop.Radicals.TopSimpleRefutations
public import DartLean.Slop.Rings.R_212.Def
public import DartLean.RingProperties.P_23.Def

@[expose] public section

namespace DartLean

/-- `S_212 prm` maps to nonzero elements of `K` under `evM_212`, since `M_212 = ker(evM_212)`. -/
theorem evM_212_ne_zero_of_mem_S (prm : R_212.Param.{u}) {s : R_212Base prm}
    (hs : s ∈ S_212 prm) : evM_212 prm s ≠ 0 := fun h =>
  (mem_pairPrimeCompl.mp hs).1 (M_212_eq_ker prm ▸ RingHom.mem_ker.mpr h)

/-- `S_212 prm` maps to nonzero elements of `K` under `evQ_212`, since `Q_212 = ker(evQ_212)`. -/
theorem evQ_212_ne_zero_of_mem_S (prm : R_212.Param.{u}) {s : R_212Base prm}
    (hs : s ∈ S_212 prm) : evQ_212 prm s ≠ 0 := fun h =>
  (mem_pairPrimeCompl.mp hs).2 (Q_212_eq_ker prm ▸ RingHom.mem_ker.mpr h)

/-- `evM_212`, extended to the localization `R_212`. -/
noncomputable def evM_212' (prm : R_212.Param.{u}) : R_212 prm →+* prm.K :=
  IsLocalization.lift (M := S_212 prm) fun y =>
    isUnit_iff_ne_zero.mpr (evM_212_ne_zero_of_mem_S prm y.property)

/-- `evQ_212`, extended to the localization `R_212`. -/
noncomputable def evQ_212' (prm : R_212.Param.{u}) : R_212 prm →+* prm.K :=
  IsLocalization.lift (M := S_212 prm) fun y =>
    isUnit_iff_ne_zero.mpr (evQ_212_ne_zero_of_mem_S prm y.property)

@[simp] theorem evM_212'_algebraMap (prm : R_212.Param.{u}) (f : R_212Base prm) :
    evM_212' prm (algebraMap (R_212Base prm) (R_212 prm) f) = evM_212 prm f :=
  IsLocalization.lift_eq _ f

@[simp] theorem evQ_212'_algebraMap (prm : R_212.Param.{u}) (f : R_212Base prm) :
    evQ_212' prm (algebraMap (R_212Base prm) (R_212 prm) f) = evQ_212 prm f :=
  IsLocalization.lift_eq _ f

/-- **`PROP_000023` (local) fails for `RING_000212`**: `y_0` is a non-unit at `M` (`evM(y_0) =
0`) and `1 - y_0` is a non-unit at `Q` (`evQ(y_0) = 1`, since `y_0 - 1` generates `Q`), and their
sum is `1`. -/
@[dart_ring_property]
theorem not_P_23_R_212 (prm : R_212.Param.{u}) : ¬ P_23 (R_212 prm) := by
  change ¬ IsLocalRing (R_212 prm)
  set a : R_212 prm := algebraMap (R_212Base prm) (R_212 prm) (y_212 prm 0) with ha
  refine TopSimple.not_isLocalRing_of_add_eq_one (a := a) (b := 1 - a) (by abel) ?_ ?_
  · refine TopSimple.not_isUnit_of_map (evM_212' prm) ?_
    rw [ha, evM_212'_algebraMap]
    have hmem : y_212 prm 0 ∈ M_212 prm := Ideal.subset_span (Or.inr ⟨0, rfl⟩)
    rw [M_212_eq_ker, RingHom.mem_ker] at hmem
    rw [hmem]
    exact not_isUnit_zero
  · refine TopSimple.not_isUnit_of_map (evQ_212' prm) ?_
    have hmem : y_212 prm 0 - 1 ∈ Q_212 prm := Ideal.subset_span (Or.inr ⟨0, rfl⟩)
    rw [Q_212_eq_ker prm, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
    rw [map_sub, map_one, ha, evQ_212'_algebraMap, hmem, sub_self]
    exact not_isUnit_zero

end DartLean
