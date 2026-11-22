module

public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_25.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000106`: "ring is perfect on the left or right ===> ring is semiperfect".

Stated, per this repo's left-handed convention, as `P_82.left R → P_25 R`; the right-handed
instance follows by instantiating at `Rᵐᵒᵖ` (`P_25` is symmetric).

`P_82` (perfect) is `IsArtinianRing (R ⧸ J(R)) ∧ J(R)` T-nilpotent; `P_25` (semiperfect) is
`IsArtinianRing (R ⧸ J(R)) ∧` lift/rad. The semilocal conjunct is shared verbatim, so the content
is: T-nilpotence of `J(R)` applied to a *constant* sequence says every `x ∈ J(R)` satisfies
`x ^ (n + 1) = 0`, i.e. `J(R)` is a nil ideal; and idempotents lift along a surjection with nil
kernel (`exists_isIdempotentElem_eq_of_ker_isNilpotent`). -/
@[dart_ring_theorem]
theorem T_106 : P_82.left R ∨ P_82.right R → P_25 R := by
  refine SymmetricRingProperty.of_left_or_right_imp (fun R _ ↦ ?_)
  dsimp [P_82, P_25, P_24, P25.LiftRad]
  rintro ⟨hart, htnil⟩
  refine ⟨hart, ?_⟩
  -- T-nilpotence on constant sequences: every element of `J(R)` is nilpotent.
  have hnil : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    obtain ⟨n, hn⟩ := htnil (fun _ => x) (fun _ => hx)
    exact ⟨n + 1, by simpa [List.ofFn_const, List.prod_replicate, pow_succ'] using hn⟩
  intro x hx
  obtain ⟨e, he, hee⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (Ring.jacobson R)) hnil _
    ⟨x, rfl⟩ hx
  exact ⟨e, he, hee⟩

end DartLean
