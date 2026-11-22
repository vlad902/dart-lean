module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_166.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000509`: *"ring is `h`-local domain `===>` ring is domain."*

Both properties are `SymmetricRingProperty`s, so no sidedness is involved.

**Proof.** `P_166` is built with `SymmetricRingProperty.ofCommRingProperty` from the predicate
`IsDomain R ∧ IsHLocal R`, so its unfolding is
`∃ _ : IsMulCommutative R, IsDomain R ∧ IsHLocal R`. Discarding the `IsHLocal`
chain condition (and the commutativity witness) leaves exactly `P_8 R`.
-/
@[dart_ring_theorem]
theorem T_509 : P_166 R → P_8 R := by
  dsimp [P_166, P_8]
  rintro ⟨hcomm, hdom, -⟩
  exact hdom

end DartLean
