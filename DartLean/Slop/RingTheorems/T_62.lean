module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_72.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000062`: "ring is Baer ===> ring is Rickart on the left and right".

`P_7` (Baer) is a `SymmetricRingProperty`, so it is applied directly; `P_72` (Rickart) is a plain
`RingProperty` and is read on the left. The proof is the trivial specialization of the Baer
condition from an arbitrary subset `X ⊆ R` to a singleton `{x}`: the left annihilator
`leftAnnihilator {x}` is definitionally the kernel of `r ↦ r * x`. Because the statement is generic in
`R`, the right-handed conclusion for a concrete ring follows by instantiating at `Rᵐᵒᵖ` (and `P_7`
is symmetric, so the hypothesis transports). -/
@[dart_ring_theorem]
theorem T_62 : P_7 R → P_72.left R ∧ P_72.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_7, P_72, RingProperty.left]
  intro h x
  obtain ⟨N, hN⟩ := h {x}
  refine ⟨N, ?_⟩
  have hker : leftAnnihilator ({x} : Set R) = LinearMap.ker (LinearMap.mulRight R x) := by
    ext y
    simp [mem_leftAnnihilator]
  rwa [hker] at hN

end DartLean
