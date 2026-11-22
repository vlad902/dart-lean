module

public import DartLean.Slop.Socle.Socle

@[expose] public section

namespace DartLean

/-! # The socle of a reduced, connected commutative ring that is not a field

DART records "left/right socle `{0}`" for a number of reduced commutative rings — coordinate
rings of affine varieties of positive dimension (`RING_000116`, `RING_000202`, `RING_000207`, …).
All of these are covered by one elementary observation:

*if `R` is a reduced commutative ring whose only idempotents are `0` and `1`, and `R` is not a
field, then the lattice of ideals of `R` has no atoms at all, so `socle R = ⊥`.*

Indeed, if `p` were an atom, pick `0 ≠ a ∈ p`.  Minimality forces `(a) = p` and `(a²) = p`
(`a² ≠ 0` because `R` is reduced), so `a = c a²` for some `c`; then `e = ca` is idempotent, `e = 0`
would give `a = a·e = 0`, so `e = 1` and `p = ⊤` — making `⊤` an atom, i.e. making `R` a field.
-/

variable {R : Type*} [CommRing R]

/-- If the whole ring is an atom of its own ideal lattice, then every nonzero element is a unit:
`R` is a field. -/
theorem isField_of_isAtom_top (h : IsAtom (⊤ : Ideal R)) : IsField R := by
  have hnt : Nontrivial R := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    exact h.1 (by ext x; simp [Subsingleton.elim x 0])
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha ↦ ?_⟩
  have hspan : Ideal.span {a} = ⊤ := by
    rcases eq_or_ne (Ideal.span {a}) ⊤ with h1 | h1
    · exact h1
    · exfalso
      have hbot : Ideal.span {a} = ⊥ := h.2 _ (lt_top_iff_ne_top.mpr h1)
      have : a ∈ (⊥ : Ideal R) := hbot ▸ Ideal.mem_span_singleton_self a
      exact ha (by simpa using this)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ Submodule.mem_top (x := (1 : R)))
  exact ⟨b, by rw [mul_comm]; exact hb⟩

/-- A reduced commutative ring with no nontrivial idempotents which is not a field has no minimal
nonzero ideals. -/
theorem not_isAtom_of_isReduced [IsReduced R]
    (hid : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) (hnf : ¬ IsField R) (p : Ideal R) :
    ¬ IsAtom p := by
  intro hp
  obtain ⟨a, hap, ha0⟩ : ∃ a ∈ p, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp.1 (le_bot_iff.mp fun x hx ↦ by simpa using hcon x hx)
  have ha2 : a * a ≠ 0 := fun h ↦ ha0 (IsReduced.eq_zero a ⟨2, by rw [pow_two, h]⟩)
  have hle : Ideal.span {a * a} ≤ p :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mul_mem_left _ _ hap))
  have hne : Ideal.span {a * a} ≠ ⊥ := by
    intro h
    have hmem : a * a ∈ (⊥ : Ideal R) := h ▸ Ideal.mem_span_singleton_self (a * a)
    exact ha2 (by simpa using hmem)
  have heq : Ideal.span {a * a} = p := by
    rcases (hp.le_iff).mp hle with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (heq ▸ hap)
  -- `hc : c * (a * a) = a`
  have he : IsIdempotentElem (c * a) := by
    change c * a * (c * a) = c * a
    calc c * a * (c * a) = c * (c * (a * a)) := by ring
      _ = c * a := by rw [hc]
  rcases hid _ he with h0 | h1
  · exact ha0 (by rw [← hc]; calc c * (a * a) = a * (c * a) := by ring
      _ = 0 := by rw [h0, mul_zero])
  · have htop : p = ⊤ := by
      refine (Ideal.eq_top_iff_one p).mpr ?_
      rw [← h1]
      exact Ideal.mul_mem_left _ _ hap
    exact hnf (isField_of_isAtom_top (htop ▸ hp))

/-- **The socle of a reduced, connected commutative ring that is not a field is zero.** -/
theorem socle_eq_bot_of_isReduced [IsReduced R]
    (hid : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) (hnf : ¬ IsField R) :
    Ring.socle R = ⊥ := by
  rw [socle_eq_sSup_atoms]
  refine sSup_eq_bot.mpr fun p hp ↦ ?_
  exact absurd hp (not_isAtom_of_isReduced hid hnf p)

end DartLean
