module

public import DartLean.Slop.RingTheorems.T_100516
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100517` — semiprime ∧ trivial idempotents ∧ nonzero socle ⟺ division ring

**Citation:** T. Y. Lam, *A First Course in Noncommutative Rings* (DaRT `PUB_000002`),
Brauer's Lemma (10.22) and Corollary (10.23), p. 162 (`T_100517/CITE.yaml`): in a semiprime
ring every minimal left ideal is `Re` for an idempotent `e`.  With only trivial idempotents
`e = 1`, so a minimal left ideal is all of `R` and `R` is a division ring (`brauer_eq_top`,
`P_2_of_isAtom_top` in `T_100516.lean`).

**Strengthening.** Companion of `T_100516`; a nonzero socle on one side suffices, and the
statement is an `↔` (the converse is already derivable in DaRT).  It generalises the already
derivable "domain ∧ nonzero socle ⟹ division ring" (a domain is semiprime and strongly
connected). -/

variable {R : Type u} [Ring R]

/-- One side of the forward direction. -/
theorem P_2_of_P_11_of_P_37_of_P_100_left (S : Type u) [Ring S] (hsp : P_11 S) (h37 : P_37 S)
    (h100 : P_100.left S) : P_2 S := by
  have hs : Ring.socle S ≠ ⊥ := h100
  obtain ⟨U, hU⟩ : ∃ U : Ideal S, IsAtom U := by
    by_contra h
    push Not at h
    refine hs ?_
    rw [socle_eq_sSup_atoms]
    exact sSup_eq_bot.mpr fun U hU' => absurd hU' (h U)
  exact P_2_of_isAtom_top S (brauer_eq_top S hsp h37 hU ▸ hU)

/-- A division ring is semiprime, strongly connected, and has nonzero (left) socle. -/
theorem P_11_P_37_P_100_left_of_P_2 (S : Type u) [Ring S] (h : P_2 S) :
    P_11 S ∧ P_37 S ∧ P_100.left S := by
  obtain ⟨hnt, hu⟩ := h
  refine ⟨fun a ha => ?_, fun e he => ?_, ?_⟩
  · by_contra ha0
    obtain ⟨u, rfl⟩ := hu a ha0
    exact ha0 (by simpa using ha (↑u⁻¹ : S))
  · by_cases he0 : e = 0
    · exact Or.inl he0
    · exact Or.inr ((hu e he0).mul_left_cancel (he.eq.trans (mul_one e).symm))
  · have htop : IsAtom (⊤ : Ideal S) := by
      refine ⟨fun h => one_ne_zero ((Submodule.mem_bot S).mp (h ▸ Submodule.mem_top)), ?_⟩
      intro b hb
      by_contra hb0
      obtain ⟨x, hxb, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb0
      exact hb.ne (Ideal.eq_top_of_isUnit_mem b hxb (hu x hx0))
    change Ring.socle S ≠ ⊥
    rw [socle_eq_sSup_atoms]
    exact ne_bot_of_le_ne_bot htop.1 (le_sSup htop)

/-- **T_100517** (DaRT side codes `0 ∧ 0 ∧ 4 ⟺ 0`): a semiprime ring whose only idempotents are `0`
and `1` and which has nonzero socle on the left or on the right is a division ring, and
conversely. -/
@[dart_ring_theorem]
theorem T_100517 : P_11 R ∧ P_37 R ∧ (P_100.left R ∨ P_100.right R) ↔ P_2 R := by
  constructor
  · rintro ⟨hsp, h37, hl | hr⟩
    · exact P_2_of_P_11_of_P_37_of_P_100_left R hsp h37 hl
    · exact (SymmetricRingProperty.symmetric_iff' R P_2).mpr
        (P_2_of_P_11_of_P_37_of_P_100_left Rᵐᵒᵖ
          ((SymmetricRingProperty.symmetric_iff' R P_11).mp hsp)
          ((SymmetricRingProperty.symmetric_iff' R P_37).mp h37) hr)
  · intro h
    obtain ⟨h11, h37, h100⟩ := P_11_P_37_P_100_left_of_P_2 R h
    exact ⟨h11, h37, Or.inl h100⟩

end DartLean
