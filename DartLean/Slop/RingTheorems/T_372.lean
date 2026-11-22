module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_145.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000372`: *"ring is Goldman domain `===>` ring is commutative AND ring is domain."*

All three properties are `SymmetricRingProperty`s, so no sidedness is involved.

**Proof.** Both conclusions are literally part of `P_145`'s definition: DART marks
`PROP_000145` (Goldman domain) `commutative_only`, so `P_145` is built with
`SymmetricRingProperty.ofCommRingProperty` and its predicate is
`∃ _ : IsMulCommutative R, ∃ _ : IsDomain R, ∃ u ≠ 0, IsLocalization.Away u (FractionRing R)`.
Discarding the localization datum leaves exactly `P_1 R ∧ P_8 R`. -/
@[dart_ring_theorem]
theorem T_372 : P_145 R → P_1 R ∧ P_8 R := by
  dsimp [P_145, P_1, P_8]
  rintro ⟨hcomm, hdom, u, hu, hloc⟩
  exact ⟨hcomm, hdom⟩

end DartLean
