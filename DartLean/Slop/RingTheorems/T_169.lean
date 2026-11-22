module

public import DartLean.Slop.RingProperties.P_12.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.RingProperties.P_40.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000169` (variety 1, equivalence):
"ring is strongly regular ⟺ ring is Abelian AND ring is von Neumann regular".

`P_12` ("strongly regular") is formalized in this repo as "von Neumann regular (`P_14`) and
reduced", so the two directions each carry real content:

* Forward: a reduced ring has all its idempotents central
  (`IsIdempotentElem.mul_comm_of_isReduced`), giving `P_40`; `P_14` is immediate.
* Backward: `P_40 ∧ P_14 → IsReduced` is `isReduced_of_abelian_of_vonNeumannRegular`.

Both lemmas live in `DartLean/Slop/Regular/VonNeumannRegular.lean`. -/
@[dart_ring_theorem]
theorem T_169 : P_12 R ↔ P_40 R ∧ P_14 R := by
  dsimp [P_12, P_14, P_40]
  constructor
  · rintro ⟨hreg, hred⟩
    refine ⟨fun e he x ↦ ?_, hreg⟩
    exact IsIdempotentElem.mul_comm_of_isReduced he x
  · rintro ⟨habel, hreg⟩
    exact ⟨hreg, isReduced_of_abelian_of_vonNeumannRegular habel hreg⟩

end DartLean
