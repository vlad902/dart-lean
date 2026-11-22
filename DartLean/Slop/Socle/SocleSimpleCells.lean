module

public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

namespace DartLean

/-!
# Cheap refutations and confirmations in the socle cluster

Three one-line bridges used all over DART's socle rows, plus the atom-recognition lemma that feeds
them.

* `not_P_98_of_two_atoms` — two *distinct* minimal left ideals make the socle non-simple, which is
  how DART's "the socle has composition length ≥ 2" reasons are actually verified: one never has
  to compute the socle, only to exhibit two atoms.
* `P_100_of_isAtom` — one minimal left ideal makes the socle nonzero.
* `not_P_101_of_inf_eq_bot` — one nonzero ideal disjoint from the socle refutes essentiality.
* `isAtom_span_singleton_of_smul` — `R·a` is an atom as soon as `c·a ∈ {0, a}` for every `c`,
  i.e. the principal ideal has just two elements.  (The general criterion, needing only that every
  nonzero element of `R·a` generates it, is `isAtom_span_singleton` in
  `DartLean/Slop/Triangular/TriangularSocle.lean`.)
-/

variable {R : Type u} [Ring R]

/-- An ideal below the socle. -/
theorem le_socle_of_isAtom {A : Ideal R} (hA : IsAtom A) : A ≤ Ring.socle R := by
  rw [socle_eq_sSup_atoms]
  exact le_sSup hA

/-- **Two distinct minimal left ideals ⟹ the socle is not simple.** -/
theorem not_P_98_of_two_atoms {A B : Ideal R} (hA : IsAtom A) (hB : IsAtom B) (hne : A ≠ B) :
    ¬ P_98.left R := by
  intro hs
  have hsoc : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.1 hs
  exact hne (((hsoc.le_iff.1 (le_socle_of_isAtom hA)).resolve_left hA.1).trans
    (((hsoc.le_iff.1 (le_socle_of_isAtom hB)).resolve_left hB.1)).symm)

/-- **One minimal left ideal ⟹ nonzero socle.** -/
theorem P_100_of_isAtom {A : Ideal R} (hA : IsAtom A) : P_100.left R := by
  intro hbot
  exact hA.1 (le_bot_iff.1 (hbot ▸ le_socle_of_isAtom hA))

/-- **One nonzero ideal meeting the socle trivially ⟹ the socle is not essential.** -/
theorem not_P_101_of_inf_eq_bot {K : Ideal R} (hK : K ≠ ⊥) (h : Ring.socle R ⊓ K = ⊥) :
    ¬ P_101.left R := fun he => he K hK h

/-- **A two-element principal left ideal is an atom.** -/
theorem isAtom_span_singleton_of_smul {a : R} (ha : a ≠ 0)
    (h : ∀ c : R, c * a = 0 ∨ c * a = a) : IsAtom (Ideal.span ({a} : Set R)) := by
  refine isAtom_span_singleton ha fun y hy hy0 => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
  rcases h c with h0 | h1
  · exact absurd (by rw [← hc]; exact h0) hy0
  · rw [← hc]
    have : c • a = a := h1
    rw [this]
    exact Ideal.mem_span_singleton_self a

end DartLean
