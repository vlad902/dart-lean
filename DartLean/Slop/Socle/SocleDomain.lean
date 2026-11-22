module

public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

namespace DartLean

/-!
# The socle of a domain with a non-invertible element

In a domain `R` every nonzero principal left ideal `R a` is isomorphic to `R` as a left module, so
a minimal left ideal forces `R` to be a division ring.  Concretely: if `I` is an atom of the ideal
lattice, `0 ≠ a ∈ I` and `x ≠ 0`, then `R (x a)` is a nonzero submodule of `I`, hence equals `I`,
so `a = r x a` for some `r` and cancellation gives `r x = 1`.  So a single element `x` with no
left inverse rules out all atoms and forces `socle R = ⊥`.

Consequences packaged here (all for a ring with `socle R = ⊥`):

* `P_99_of_socle_eq_bot` — the socle is finitely generated (it is `⊥`);
* `not_P_100_of_socle_eq_bot` — the socle is not nonzero;
* `P_107_of_socle_eq_bot` — simple-injectivity holds *vacuously*: no submodule of `R` is simple,
  so the hypothesis `IsSimpleModule R (range f)` is never met.
-/

section

variable {R : Type u} [Ring R]

/-- A domain containing an element with no left inverse has no minimal left ideals. -/
theorem not_isAtom_of_not_mul_eq_one [IsDomain R] {x : R} (hx0 : x ≠ 0)
    (hx : ∀ r : R, r * x ≠ 1) (I : Ideal R) : ¬ IsAtom I := by
  rintro ⟨hne, hmin⟩
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxa : x * a ∈ I := I.mul_mem_left x haI
  have hJle : Ideal.span {x * a} ≤ I := (Submodule.span_singleton_le_iff_mem _ _).2 hxa
  have hJne : Ideal.span {x * a} ≠ ⊥ := by
    intro hbot
    have : x * a = 0 := by
      have := (Submodule.span_singleton_eq_bot (R := R) (M := R)).1 hbot
      exact this
    exact (mul_ne_zero hx0 ha0) this
  have hJeq : Ideal.span {x * a} = I := by
    by_contra hne2
    exact hJne (hmin _ (lt_of_le_of_ne hJle hne2))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hJeq ▸ haI)
  refine hx r ?_
  have h1 : (r * x - 1) * a = 0 := by
    rw [sub_mul, one_mul, mul_assoc]
    simpa [smul_eq_mul] using congrArg (fun z => z - a) hr
  rcases mul_eq_zero.1 h1 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h ha0

/-- A domain with an element having no left inverse has zero socle. -/
theorem socle_eq_bot_of_not_mul_eq_one [IsDomain R] {x : R} (hx0 : x ≠ 0)
    (hx : ∀ r : R, r * x ≠ 1) : Ring.socle R = ⊥ := by
  rw [socle_eq_sSup_atoms, sSup_eq_bot]
  intro I hI
  exact absurd hI (not_isAtom_of_not_mul_eq_one hx0 hx I)

theorem P_99_of_socle_eq_bot (h : Ring.socle R = ⊥) : P_99.left R := by
  rw [show P_99.left R = (Ring.socle R).FG from rfl, h]
  exact Submodule.fg_bot

theorem not_P_100_of_socle_eq_bot (h : Ring.socle R = ⊥) : ¬ P_100.left R := fun hne => hne h

/-- If the socle is `⊥`, no submodule of `R` is simple, so `P_107` ("simple-injective") holds
vacuously. -/
theorem P_107_of_socle_eq_bot (h : Ring.socle R = ⊥) : P_107.left R := by
  intro T f hsimple
  exfalso
  have hatom : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.1 hsimple
  have hle : LinearMap.range f ≤ Ring.socle R := by
    rw [socle_eq_sSup_atoms]
    exact le_sSup hatom
  rw [h, le_bot_iff] at hle
  exact hatom.1 hle

/-- **Every domain satisfies `PROP_000099` ("finitely generated socle"), on both sides.**

In a domain the socle is `⊥` or `⊤` and nothing in between: if some nonzero `x` has no left
inverse then `socle R = ⊥` (`socle_eq_bot_of_not_mul_eq_one`); otherwise every nonzero left ideal
contains `1`, so a nonzero socle is all of `R`.  Both `⊥` and `⊤ = R·1` are finitely generated, so
no further hypothesis on the ring is needed — in particular one does *not* have to decide whether
the domain is a division ring. -/
theorem P_99_of_isDomain [IsDomain R] : P_99.left R := by
  by_cases h : ∃ x : R, x ≠ 0 ∧ ∀ r : R, r * x ≠ 1
  · obtain ⟨x, hx0, hx⟩ := h
    exact P_99_of_socle_eq_bot (socle_eq_bot_of_not_mul_eq_one hx0 hx)
  · have h' : ∀ x : R, x ≠ 0 → ∃ r : R, r * x = 1 := by
      intro x hx0
      by_contra hc
      exact h ⟨x, hx0, fun r hr => hc ⟨r, hr⟩⟩
    rw [show P_99.left R = (Ring.socle R).FG from rfl]
    by_cases hs : Ring.socle R = ⊥
    · rw [hs]; exact Submodule.fg_bot
    · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
      obtain ⟨r, hr⟩ := h' a ha0
      have hone : (1 : R) ∈ Ring.socle R := hr ▸ (Ring.socle R).mul_mem_left r ha
      rw [(Ideal.eq_top_iff_one _).2 hone]
      exact ⟨{1}, by simp⟩

/-- `P_99_of_isDomain` on both sides, since `Rᵐᵒᵖ` is again a domain. -/
theorem P_99_left_and_right_of_isDomain [IsDomain R] : P_99.left R ∧ P_99.right R :=
  ⟨P_99_of_isDomain, P_99_of_isDomain (R := Rᵐᵒᵖ)⟩

end

end DartLean
