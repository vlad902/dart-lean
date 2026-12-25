module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_228.Def

@[expose] public section

/-! # A Dorroh extension maps onto its base ring -/

namespace DartLean

@[dart_ring_rel]
theorem RR_668 : ImageOf R_221 R_228 :=
  ⟨(Unitization.fstHom R_221 (ℕ →₀ ℤ)).toRingHom, fun r => ⟨Unitization.inl r, rfl⟩⟩

end DartLean
