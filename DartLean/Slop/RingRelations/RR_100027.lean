module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_229.Def

@[expose] public section

/-! # A Dorroh extension maps onto its base ring -/

namespace DartLean

@[dart_ring_rel]
theorem RR_100027 : ImageOf R_221 R_229 :=
  ⟨(Unitization.fstHom R_221 (ℕ →₀ ℚ)).toRingHom, fun r => ⟨Unitization.inl r, rfl⟩⟩

end DartLean
