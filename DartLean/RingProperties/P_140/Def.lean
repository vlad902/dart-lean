module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

namespace DartLean

universe u

@[dart_property]
def P_140 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ P_139 R ∧ P_64.left R)
  (fun φ ⟨h₁, h₂⟩ ↦ ⟨P_139.well_defined φ h₁, P_64.well_defined φ h₂⟩)

end DartLean
