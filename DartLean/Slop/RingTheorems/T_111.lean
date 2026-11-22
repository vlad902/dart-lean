module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000111`: "ring is duo on the right ===> ring is quasi-duo on the right".

Both `P_84` ("duo": every one-sided ideal is two-sided) and `P_96` ("quasi-duo": every *maximal*
one-sided ideal is two-sided) are plain (non-symmetric) `RingProperty`s formalized on the left
per this repo's convention, so the statement is `P_84.left R → P_96.left R`; the right-handed
instance of DART's rule follows by instantiating this theorem at `Rᵐᵒᵖ`.

The proof is immediate: quasi-duo restricts the duo condition to maximal ideals, and
`Ideal.IsTwoSided.mul_mem_of_left` is exactly the extra absorption `x ∈ I → x * r ∈ I` that
`P_96` demands. -/
@[dart_ring_theorem]
theorem T_111 : P_84.left R → P_96.left R := by
  dsimp [P_84, P_96]
  intro h I _ x hx r
  exact (h I).mul_mem_of_left r hx

end DartLean
