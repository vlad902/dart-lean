module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_190.Nil

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-- **`PROP_000023` (local) holds for `RING_000190`** (DART `has_on_left = true`, symmetric).

Rowen's ring `R = T/P` has the augmentation `augQ_190 : R ↠ ℚ(X)`, split by `ιR_190`, whose
kernel is nil (`isNilpotent_of_augQ_eq_zero_190`).  So an element is a unit as soon as its
augmentation is nonzero (`isUnit_of_augQ_ne_zero_190`), and if `a + b = 1` then
`aug a + aug b = 1` in the field `ℚ(X)`, so at least one of the two augmentations is nonzero. -/
@[dart_ring_property]
theorem P_23_R_190 (prm : R_190.Param) : P_23 (R_190 prm) :=
  { __ := (inferInstance : Nontrivial (R_190 prm))
    isUnit_or_isUnit_of_add_one := fun {a b} hab => by
      by_cases ha : augQ_190 prm a = 0
      · refine Or.inr (isUnit_of_augQ_ne_zero_190 ?_)
        have h1 : augQ_190 prm a + augQ_190 prm b = 1 := by rw [← map_add, hab, map_one]
        rw [ha, zero_add] at h1
        rw [h1]
        exact one_ne_zero
      · exact Or.inl (isUnit_of_augQ_ne_zero_190 ha) }

end DartLean
