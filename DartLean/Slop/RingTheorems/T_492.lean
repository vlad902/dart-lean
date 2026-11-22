module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_159.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000492`: "ring is commutative AND ring is distributive on the left or right
<==> ring is arithmetical".

`P_104` ("distributive": the lattice of one-sided ideals satisfies `⊓`-over-`⊔`) is a plain
`RingProperty`, and DART gives it side code 4 ("left or right"), which this repo formalizes as
`P_104.left R ∨ P_104.right R`. `P_159` ("arithmetical") is `SymmetricRingProperty.ofCommRingProperty`
applied to exactly the distributivity predicate, so once commutativity is available the
disjunction collapses: `RingProperty.left_iff_right_of_isMulCommutative` turns the right-handed
alternative into the left-handed one. -/
@[dart_ring_theorem]
theorem T_492 : P_1 R ∧ (P_104.left R ∨ P_104.right R) ↔ P_159 R := by
  dsimp [P_1, P_104, P_159]
  refine ⟨fun ⟨hcomm, hdist⟩ ↦ ⟨hcomm, ?_⟩, fun ⟨hcomm, hdist⟩ ↦ ⟨hcomm, .inl hdist⟩⟩
  rcases hdist with h | h
  · exact h
  · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P_104) hcomm).mpr h

end DartLean
