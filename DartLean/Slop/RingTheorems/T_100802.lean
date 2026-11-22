module

public import DartLean.Slop.Socle.LoewySeries
public import DartLean.Slop.RingProperties.P_30.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100802` — left semi-Artinian ∧ top simple ⟹ top simple Artinian

**Proof.**  Elementary.  Semi-Artinianity passes to the quotient `S = R ⧸ J(R)`, and `S ≠ 0`
(it is a simple ring), so `S` has a minimal left ideal: the minimal submodule of the nonzero
quotient `S ⧸ 0`.  A simple ring with a minimal left ideal is Artinian: the sum of all minimal
left ideals is a nonzero two-sided ideal, hence all of `S`, so `S` is semisimple
(Mathlib's `IsSimpleRing.tfae`).  The step is folklore, but no source states the rule itself, so it is
uncited.

"Top simple" cannot be weakened to "`R ⧸ J(R)` prime": `F·1 + (finite-rank operators)` on a
countable-dimensional `F`-space is prime, von Neumann regular (so `J = 0`), semi-Artinian on both
sides and not Artinian.
-/

variable {R : Type u} [Ring R]

/-- **Core of T_100802.**  A left semi-Artinian ring with `R ⧸ J(R)` simple has `R ⧸ J(R)` simple
Artinian. -/
theorem P_30_of_P_177_left_of_P_29 (h177 : P_177.left R) (h29 : P_29.toPred R) :
    P_30.toPred R := by
  have hS : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have hSA : P_177.left (R ⧸ Ring.jacobson R) := p177_quotient _ h177
  obtain ⟨M, -, hM, hmin⟩ := hSA ⊥ bot_ne_top
  have hatom : IsAtom M := by
    refine ⟨hM, fun M' hlt => ?_⟩
    rcases hmin M' bot_le hlt.le with h1 | h1
    · exact h1
    · exact absurd h1 hlt.ne
  have hA : IsArtinianRing (R ⧸ Ring.jacobson R) :=
    ((IsSimpleRing.tfae (R := R ⧸ Ring.jacobson R)).out 3 2
      (a := ∃ I : Ideal (R ⧸ Ring.jacobson R), IsAtom I)
      (b := IsArtinianRing (R ⧸ Ring.jacobson R))).mp ⟨M, hatom⟩
  exact ⟨hS, hA⟩

/-- **T_100802** (matching `T_100802/LOG.yaml`, side codes `2:177 ∧ 0:29 ⟹ 0:30`):
*left semi-Artinian ∧ top simple ⟹ top simple Artinian.* -/
@[dart_ring_theorem]
theorem T_100802 : P_177.left R ∧ P_29 R → P_30 R := fun ⟨h177, h29⟩ =>
  P_30_of_P_177_left_of_P_29 h177 h29

/-- **T_100802, mirror** (side codes `3:177 ∧ 0:29 ⟹ 0:30`):
*right semi-Artinian ∧ top simple ⟹ top simple Artinian.* -/
theorem T_100802_right : P_177.right R ∧ P_29 R → P_30 R := fun ⟨h177, h29⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_30).mpr
    (P_30_of_P_177_left_of_P_29 (R := Rᵐᵒᵖ) h177 (P_29.symmetric h29))

end DartLean
