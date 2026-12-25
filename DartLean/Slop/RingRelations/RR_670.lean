module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_96.Def
public import DartLean.Slop.Rings.R_229.Def

@[expose] public section

/-! # Eventually constant sequences with integral limit are eventually periodic -/

namespace DartLean

@[dart_ring_rel]
theorem RR_670 : SubringOf R_96 R_229 := by
  have h : EvConst S_96 ≤ EvPeriodic (Int.castRingHom ℚ).range := by
    rintro a ⟨b, hb, N, hN⟩
    exact ⟨1, one_pos, N, fun i hi => ⟨by rw [hN i hi, hN _ (by omega)], hN i hi ▸ hb⟩⟩
  exact ⟨(R_229.seqEquiv.symm.toRingHom).comp (Subring.inclusion h),
    R_229.seqEquiv.symm.injective.comp (Subring.inclusion_injective h)⟩

end DartLean
