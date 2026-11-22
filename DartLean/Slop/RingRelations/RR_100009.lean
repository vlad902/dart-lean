module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Slop.Rings.R_122.Completion

@[expose] public section

namespace DartLean

/-- `RING_000084` (`ℤ_2`) `COMPLETION_OF` `RING_000122` (`T(ℤ_2, ℚ_2/ℤ_2)`), at its maximal ideal
`R_122.maxI`: `ℚ_2/ℤ_2` is divisible, so the completion is `ℤ_2`
(`R_122.adicCompletionEquiv`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100009 : CompletionOf R_84 R_122 :=
  ⟨R_122.maxI, inferInstance, R_122.maxI_ne_top,
    ⟨(R_122.adicCompletionEquiv.symm.trans
      (NCAdicCompletion.equivAdicCompletion R_122.maxI).symm : _)⟩⟩

end DartLean
