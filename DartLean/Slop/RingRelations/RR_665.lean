module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_226.Properties
public import DartLean.Slop.Rings.R_27.Def

@[expose] public section

/-! # Formal power series are the completion of real-analytic germs -/

namespace DartLean

@[dart_ring_rel]
theorem RR_665 : CompletionOf R_27 R_226 :=
  ⟨Ideal.span {R_226.X}, inferInstance,
    R_226.maximalIdeal_eq_span_X ▸ (IsLocalRing.maximalIdeal.isMaximal R_226).ne_top,
    ⟨R_226.completionEquiv.symm.trans (NCAdicCompletion.equivAdicCompletion _).symm⟩⟩

end DartLean
