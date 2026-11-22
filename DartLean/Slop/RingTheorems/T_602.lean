module

public import DartLean.Slop.RingTheorems.T_71

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000602`: *"ring is uniserial ring on the right `===>` ring is local."*  No citation.

This is the first conjunct of `LOG_000071` (*right uniserial `<==>` local AND right serial*),
`T_71`.

**Sides.** `PROP_000076` carries side `3`, so the hypothesis is `P_76.right`; `PROP_000023` is
symmetric.

**`Nontrivial`.** Needed, as in `T_71`: the zero ring is trivially right uniserial but not local. -/
@[dart_ring_theorem]
theorem T_602 [Nontrivial R] : P_76.right R → P_23 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_23).mpr ((T_71 (R := Rᵐᵒᵖ)).mp h).1

end DartLean
