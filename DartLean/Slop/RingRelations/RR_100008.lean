module

public import DartLean.Slop.RingRelations.RR_100007
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

namespace DartLean

/-- `RING_000084` (`ℤ_2`) `COMPLETION_OF` `RING_000001` (`ℤ`), at the proper ideal `(2)`
(`CompletionOf_R_150.intAdicEquiv`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100008 : CompletionOf R_84 R_1 := by
  refine ⟨(Ideal.span {((2 : ℕ) : ℤ)} : Ideal ℤ), inferInstance, ?_,
    ⟨((NCAdicCompletion.equivAdicCompletion _).trans (CompletionOf_R_150.intAdicEquiv 2)).symm⟩⟩
  rw [Ne, Ideal.span_singleton_eq_top]
  decide +kernel

end DartLean
