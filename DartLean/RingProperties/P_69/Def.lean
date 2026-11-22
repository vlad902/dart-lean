module

public import DartLean.RingProperty
public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.OreLocalization.OreSet

@[expose] public section

namespace DartLean

@[dart_property]
def P_69 : RingProperty where
  toPred R := IsDomain R ∧ Nonempty (OreLocalization.OreSet (nonZeroDivisors R))
  well_defined {_R _S} _ _ φ h := ⟨φ.isDomain_iff.mp h.1, (P_94.well_defined φ h.2)⟩

end DartLean
