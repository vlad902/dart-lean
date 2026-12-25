module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_229.Def
public import DartLean.Slop.Rings.R_231.Def

@[expose] public section

/-! # Eventually periodic sequences with integral tail are eventually periodic -/

namespace DartLean

@[dart_ring_rel]
theorem RR_673 : SubringOf R_229 R_231 := by
  have h : EvPeriodic (Int.castRingHom ℚ).range ≤ EvPeriodic (⊤ : Subring ℚ) := by
    rintro a ⟨n, hn, N, hN⟩
    exact ⟨n, hn, N, fun i hi => ⟨(hN i hi).1, trivial⟩⟩
  exact ⟨(Subring.inclusion h).comp (R_229.seqEquiv : R_229 →+* _),
    (Subring.inclusion_injective h).comp R_229.seqEquiv.injective⟩

end DartLean
