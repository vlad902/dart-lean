module

public import DartLean.RingProperties.P_70.Def
public import TauCeti.RingTheory.GlobalDimension

@[expose] public section

/-! # `P_70` and TauCeti's global dimension at most one -/

universe u

namespace DartLean

/-- `P_70` (left hereditary) is TauCeti's `globalDimension ≤ 1`. -/
theorem P_70_left_iff_globalDimension_le_one (R : Type u) [Ring R] :
    P_70.left R ↔ TauCeti.globalDimension.{u} R ≤ 1 :=
  (TauCeti.globalDimension_le_one_iff_forall_projective R).symm

end DartLean
