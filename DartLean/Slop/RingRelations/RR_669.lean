module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_168.Def
public import DartLean.Slop.Rings.R_228.Def

@[expose] public section

/-! # Eventually constant integer sequences are eventually periodic -/

namespace DartLean

@[dart_ring_rel]
theorem RR_669 : SubringOf R_168 R_228 := by
  have h : evConstIntSubring ≤ EvPeriodic (⊤ : Subring ℤ) := by
    rintro a ⟨b, -, N, hN⟩
    exact ⟨1, one_pos, N, fun i hi => ⟨by rw [hN i hi, hN _ (by omega)], trivial⟩⟩
  exact ⟨(R_228.seqEquiv.symm.toRingHom).comp (Subring.inclusion h),
    R_228.seqEquiv.symm.injective.comp (Subring.inclusion_injective h)⟩

end DartLean
