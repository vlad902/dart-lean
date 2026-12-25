module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_229.Def
public import DartLean.Slop.Rings.R_230.Def

@[expose] public section

/-! # Eventually periodic sequences with integral tail have finitely many non-integral entries -/

namespace DartLean

@[dart_ring_rel]
theorem RR_672 : SubringOf R_229 R_230 := by
  have h : EvPeriodic (Int.castRingHom ℚ).range ≤ R_230.subring := by
    rintro a ⟨n, -, N, hN⟩
    refine (Set.finite_lt_nat N).subset fun i hi => ?_
    by_contra hlt
    exact hi (hN i (not_lt.mp hlt)).2
  exact ⟨(Subring.inclusion h).comp (R_229.seqEquiv : R_229 →+* _),
    (Subring.inclusion_injective h).comp R_229.seqEquiv.injective⟩

end DartLean
