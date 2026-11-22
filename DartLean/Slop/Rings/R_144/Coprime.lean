module

public import DartLean.Slop.Rings.R_144.Def

@[expose] public section

namespace DartLean

variable {prm : R_144.Param}

/-- The two generators `x` and `1 - x` of the two maximal ideals of Osofsky's ring `R_144` are
coprime non-units. -/
theorem R_144_isCoprime_x : IsCoprime (x_R144 prm) (1 - x_R144 prm) := ⟨1, 1, by ring⟩

theorem R_144_not_isUnit_one_sub_x : ¬ IsUnit (1 - x_R144 prm) := by
  rw [← eq_sub_of_add_eq' x_add_y_R144]; exact R_144_one_sub_x_not_isUnit

end DartLean
