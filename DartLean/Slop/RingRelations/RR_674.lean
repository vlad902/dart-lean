module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_209.Def
public import DartLean.Slop.Rings.R_231.Def

@[expose] public section

/-! # Eventually constant rational sequences are eventually periodic -/

namespace DartLean

@[dart_ring_rel]
theorem RR_674 : SubringOf R_209 R_231 := by
  have h : evConstSubring ≤ EvPeriodic (⊤ : Subring ℚ) := by
    rintro a ⟨c, N, hN⟩
    exact ⟨1, one_pos, N, fun i hi => ⟨by rw [hN i hi, hN _ (by omega)], trivial⟩⟩
  exact ⟨Subring.inclusion h, Subring.inclusion_injective h⟩

end DartLean
