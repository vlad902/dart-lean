module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_227.Def
public import DartLean.Slop.Rings.R_231.Def

@[expose] public section

/-! # Periodic rational sequences are eventually periodic -/

namespace DartLean

@[dart_ring_rel]
theorem RR_675 : SubringOf R_227 R_231 :=
  ⟨Subring.inclusion periodicSeq_le_evPeriodic_top, Subring.inclusion_injective _⟩

end DartLean
