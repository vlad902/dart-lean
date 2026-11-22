module

public import DartLean.Slop.RingProperties.P_49.Def
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Products.PiNilpotencyIndex

@[expose] public section

universe u

namespace DartLean

/-! # A commutative criterion for Zorn-ness

Over a *commutative* ring the two clauses of `P_49` collapse into a single elementwise test, which
is what makes the `MP_9` (localization) question in `Meta.lean` concrete. -/

/-- **Zorn-ness of a commutative ring is an elementwise condition**: `R` is a Zorn ring iff every
non-nilpotent element has a nonzero *idempotent multiple*.

Both directions are short.  (⟸) A commutative ring whose nilpotents form the nil ideal
`nilradical R ≤ J(R)`: an ideal `I ⊄ J(R)` contains a non-nilpotent `x` (otherwise `I` is nil,
hence inside `J(R)`), so `I ⊇ x·R` contains a nonzero idempotent; and `J(R)` is nil because a
non-nilpotent `x ∈ J(R)` would put a nonzero idempotent inside `J(R)`, contradicting
`eq_zero_of_isIdempotentElem_of_mem_jacobson`.  (⟹) `J(R)` nil puts every non-nilpotent `x`
outside `J(R)`, so `x·R ⊄ J(R)` and semipotence applies to it. -/
theorem P_49_comm_iff {R : Type u} [CommRing R] :
    P_49 R ↔ ∀ x : R, ¬ IsNilpotent x → ∃ r : R, IsIdempotentElem (x * r) ∧ x * r ≠ 0 := by
  constructor
  · rintro ⟨h48, hnilJ⟩ x hx
    have hnotle : ¬ (Ideal.span ({x} : Set R) ≤ Ring.jacobson R) := fun hle =>
      hx (hnilJ x (hle (Ideal.mem_span_singleton_self x)))
    obtain ⟨e, heI, hidem, hne⟩ := h48 (Ideal.span ({x} : Set R)) hnotle
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp heI
    exact ⟨r, by simpa [mul_comm] using hidem, by simpa [mul_comm] using hne⟩
  · intro h
    have hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
      intro x hx
      by_contra hcon
      obtain ⟨r, hidem, hne⟩ := h x hcon
      exact hne (eq_zero_of_isIdempotentElem_of_mem_jacobson hidem
        (Ideal.mul_mem_right r _ hx))
    refine ⟨fun I hI => ?_, hnil⟩
    have : ∃ x ∈ I, ¬ IsNilpotent x := by
      by_contra hcon
      push Not at hcon
      exact hI fun x hx => DartLean.PiNilIndex.mem_jacobson_of_isNilpotent (hcon x hx)
    obtain ⟨x, hxI, hx⟩ := this
    obtain ⟨r, hidem, hne⟩ := h x hx
    exact ⟨x * r, Ideal.mul_mem_right r _ hxI, hidem, hne⟩

end DartLean
