module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_228.Def

@[expose] public section

/-! # A Dorroh extension contains its base ring -/

namespace DartLean

@[dart_ring_rel]
theorem RR_667 : SubringOf R_221 R_228 :=
  ⟨Unitization.inlRingHom R_221 (ℕ →₀ ℤ), Unitization.inl_injective⟩

end DartLean
