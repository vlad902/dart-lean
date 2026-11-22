module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

universe u

namespace DartLean

/-! # `T_100507` — a simple ring has finitely generated socle on both sides

**Citation.** Lam, *A First Course in Noncommutative Rings* (2nd ed., GTM 131), Theorem (3.10),
pp 36-37: a simple ring with a minimal left ideal is semisimple (Mathlib's `IsSimpleRing.tfae`).
So the left socle of a simple ring is either `0` (no minimal left ideal) or all of `R = R·1`;
either way it is finitely generated.  The right side is the same statement for `Rᵐᵒᵖ`, which is
again simple.

**Strengthening.** The DaRT-shaped row concludes both sides (side code `1`), so it already
covers the mirror twin.  The proof really gives the dichotomy "semisimple, or zero socle
on both sides" (`isSemisimpleRing_or_socle_eq_bot`), but DaRT's rule language has no
disjunctive conclusions.  Weakening "simple" to "prime" fails: the full linear ring
`End_k(V)`, `dim V = ℵ₀` (`R_15`), is prime with non-finitely-generated socle. -/

variable {R : Type u} [Ring R]

/-- A simple ring is semisimple or has zero left socle (Lam FC (3.10)). -/
theorem isSemisimpleRing_or_socle_eq_bot_of_isSimpleRing [IsSimpleRing R] :
    IsSemisimpleRing R ∨ Ring.socle R = ⊥ := by
  by_cases h : IsSemisimpleRing R
  · exact Or.inl h
  · refine Or.inr ?_
    have hna : ¬ ∃ I : Ideal R, IsAtom I := fun ha => h (((IsSimpleRing.tfae (R := R)).out 3 1).mp ha)
    rw [socle_eq_sSup_atoms]
    exact sSup_eq_bot.mpr fun I hI => absurd ⟨I, hI⟩ hna

/-- A semisimple ring has finitely generated left socle (it is `R = R·1`). -/
theorem P_99_of_isSemisimpleRing [IsSemisimpleRing R] : P_99.left R := by
  change (Ring.socle R).FG
  rw [(socle_eq_top_iff_isSemisimpleRing R).mpr inferInstance]
  exact Module.Finite.fg_top

/-- A simple ring has finitely generated left socle. -/
theorem P_99_of_isSimpleRing [IsSimpleRing R] : P_99.left R := by
  rcases isSemisimpleRing_or_socle_eq_bot_of_isSimpleRing (R := R) with h | h
  · exact P_99_of_isSemisimpleRing
  · change (Ring.socle R).FG
    rw [h]
    exact Submodule.fg_bot

/-- **T_100507** (DaRT side codes `0 ⟹ 1`): a simple ring has finitely generated socle on the left
and on the right. -/
@[dart_ring_theorem]
theorem T_100507 (h : P_3 R) : P_99.left R ∧ P_99.right R := by
  have : IsSimpleRing R := h
  have : IsSimpleRing Rᵐᵒᵖ := P_3.symmetric h
  exact ⟨P_99_of_isSimpleRing, P_99_of_isSimpleRing (R := Rᵐᵒᵖ)⟩

end DartLean
