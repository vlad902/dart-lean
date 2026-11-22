module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_103.Def

@[expose] public section

namespace DartLean

@[dart_property]
def P_78 : RingProperty where
  toPred R := P_80.left R ∧ P_103.left R
  well_defined φ h := ⟨P_80.well_defined φ h.1, P_103.well_defined φ h.2⟩

end DartLean
