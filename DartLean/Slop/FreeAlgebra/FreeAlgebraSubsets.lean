module

public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Triangular.TriangularSocle
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

namespace DartLean

/-! # Generic tools for the subset cells of presented rings

Two small criteria used to state socle / singular-ideal values of rings given by generators and
relations (free-algebra quotients, Leavitt/Bergman/Cohn presentations):

* `mem_singularIdeal_iff_of_uniform`: in a ring in which any two nonzero left ideals meet, the
  left singular ideal is the set of right zero divisors `{x | l(x) ≠ 0}`;
* `DartLean.op_mem_singularIdeal_iff_forall`: the right singular ideal, elementwise;
* `socle_le_of_forall_notMem_span`: an upper bound for the left socle, from a witness `r` for each
  `x ∉ I` with `0 ≠ r x` and `x ∉ R (r x)` (so `x` lies in no minimal left ideal).
-/

variable {R : Type*} [Ring R]

/-- **Singular ideal of a uniform ring**: if any two nonzero left ideals meet, a left ideal is
essential iff it is nonzero, so `x` is left singular iff `l(x) ≠ 0`. -/
theorem mem_singularIdeal_iff_of_uniform
    (h : ∀ N₁ N₂ : Ideal R, N₁ ≠ ⊥ → N₂ ≠ ⊥ → N₁ ⊓ N₂ ≠ ⊥) [Nontrivial R] (x : R) :
    x ∈ singularIdeal R ↔ leftAnnihilator {x} ≠ ⊥ := by
  rw [mem_singularIdeal]
  refine ⟨fun hx hbot => ?_, fun hx K hK => h _ _ hx hK⟩
  have := hx ⊤ (by simp)
  rw [hbot, bot_inf_eq] at this
  exact this rfl

/-- **An upper bound for the left socle**: if every `x ∉ I` has a left multiple `r x ≠ 0` that
does not generate `x` back, then no minimal left ideal leaves `I`. -/
theorem socle_le_of_forall_notMem_span (I : Ideal R)
    (h : ∀ x, x ∉ I → ∃ r : R, r * x ≠ 0 ∧ x ∉ Ideal.span ({r * x} : Set R)) :
    Ring.socle R ≤ I := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun A hA y hy => ?_
  by_contra hyI
  obtain ⟨r, hr0, hr⟩ := h y hyI
  have hrA : r * y ∈ A := A.smul_mem r hy
  rw [eq_span_of_isAtom hA hrA hr0] at hr
  exact hr hy

end DartLean
