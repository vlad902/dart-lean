module

public import DartLean.Slop.Rings.R_112.Def
public import DartLean.Slop.Socle.Brauer
public import DartLean.Slop.Rings.R_112.Properties
public import DartLean.Ring
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

open Finsupp

namespace DartLean

/-- **Zero socle from Brauer's lemma.**  In a semiprime ring whose only idempotents are `0` and
`1`, a minimal left ideal is `R ∙ e = R ∙ 1 = R` (`exists_isIdempotentElem_of_isAtom`), so `R`
itself would be a minimal left ideal and every nonzero element would have a left inverse.  A
nonzero `x` with `x² = 0` rules that out (`c x = 1` gives `x = c x x = 0`). -/
theorem socle_eq_bot_of_semiprime_of_sq_eq_zero {R : Type*} [Ring R]
    (hsemi : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hid : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {x : R} (hx0 : x ≠ 0)
    (hxx : x * x = 0) : Ring.socle R = ⊥ := by
  rw [socle_eq_sSup_atoms]
  refine sSup_eq_bot.mpr fun p hp => ?_
  obtain ⟨e, he, he0, rfl⟩ := exists_isIdempotentElem_of_isAtom hsemi hp
  rcases hid e he with rfl | rfl
  · exact absurd rfl he0
  · have hx : Ideal.span ({x} : Set R) = Ideal.span {1} := by
      rcases (hp.le_iff).mp (le_top.trans_eq (Ideal.span_singleton_one).symm) with h | h
      · exact absurd h (span_singleton_ne_bot hx0)
      · exact h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hx ▸ Ideal.mem_span_singleton_self (1 : R))
    exact absurd (by rw [← one_mul x, ← hc, mul_assoc, hxx, mul_zero]) hx0

end DartLean
