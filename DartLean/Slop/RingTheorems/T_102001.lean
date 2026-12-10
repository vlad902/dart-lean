module

public import DartLean.Slop.FPF.FPFExchangeCyclicHull

@[expose] public section

/-! # T_102001 — Exchange FPF rings are extending

The span of the embedded unit and one projection of that unit in the injective
hull is free cyclic. This makes the closure of a left ideal a summand of the
regular module.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- Left-handed formulation of T_102001. -/
theorem T_102001_left : P_47 R ∧ P_79.left R → P_110.left R := by
  rintro ⟨hex, h79⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact P_110_of_isCSRing (FPFExchangeHull.isCSRing_of_cyclic_hull hι
    (FPFExchangeHull.exists_generator hex h79 hι))

/-- A right FPF exchange ring is right CS. -/
@[dart_ring_theorem]
theorem T_102001 : P_47 R ∧ P_79.right R → P_110.right R :=
  fun ⟨hex, h79⟩ => T_102001_left (R := Rᵐᵒᵖ) ⟨P_47.symmetric hex, h79⟩

end DartLean
