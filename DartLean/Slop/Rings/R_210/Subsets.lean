module

public import DartLean.Slop.Rings.R_210.Maps
public import DartLean.Ring

@[expose] public section

namespace DartLean

universe u

/-- **`U(R_210) = K^*`** (Roitman): the units are the nonzero constants. -/
theorem R_210_mem_units_iff (prm : R_210.Param.{u}) (a : R_210 prm) :
    a ∈ units (R_210 prm) ↔ ∃ c : prm.K, c ≠ 0 ∧ a = R_210.ofT prm (R_210.constT prm c) := by
  constructor
  · intro ha
    obtain ⟨c, rfl⟩ := R_210.exists_const_of_isUnit prm ha
    refine ⟨c, fun hc => ?_, rfl⟩
    have h0 : R_210.ofT prm (R_210.constT prm c) = 0 := by
      rw [← R_210.constHom_apply, hc, map_zero, map_zero]
    exact (h0 ▸ ha : IsUnit (0 : R_210 prm)).ne_zero rfl
  · rintro ⟨c, hc, rfl⟩
    rw [← R_210.constHom_apply]
    exact (IsUnit.mk0 c hc).map ((R_210.ofT prm).comp (R_210.constHom prm))

/-- `units (R_210 prm)` as a set (`R_210_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_210_units_eq (prm : R_210.Param.{u}) :
    (units (R_210 prm) : Set (R_210 prm)) =
      {a : R_210 prm | ∃ c : prm.K, c ≠ 0 ∧ a = R_210.ofT prm (R_210.constT prm c)} :=
  Set.ext fun y => R_210_mem_units_iff (a := y)

end DartLean
