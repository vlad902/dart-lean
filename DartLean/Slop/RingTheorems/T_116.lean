module

public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_89.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000116`: "ring is Goldie on the right <==> ring is ACC annihilator on the right
AND ring is finite uniform dimension on the right".

All three side codes are `3` ("on the right"), which is this repo's `.right` directly
(`.right := toPred Rᵐᵒᵖ`; see the corrected note in `T_417`'s docstring). The left-handed core is
proved as `T_116_mirror` below; `T_116` is that core read at `Rᵐᵒᵖ`.

**The `P_85` conjunct is definitional** — `P_86`'s predicate is literally
`P_85.left R ∧ (ACC on left annihilators)`.

**The `P_89` conjunct** is the same chain condition written two different ways: `P_86` phrases it as
`WellFoundedGT` of the sub-poset of `Ideal R` cut out by "is a `leftAnnihilator`", while `P_89`
phrases it as the `ℕ`-chain condition on ascending sequences of left-annihilator *sets*. Both are
about **left** annihilators, so the two really are equivalent:

* `→` uses `WellFoundedGT.monotone_chain_condition` on the chain `n ↦ leftAnnihilator (X n)`;
* `←` goes through `RelEmbedding.wellFounded_iff_isEmpty`: a failure of well-foundedness is a
  strictly increasing `ℕ`-sequence in the sub-poset, whose underlying sets form an ascending chain
  of left annihilators that the `P_89` chain condition forbids. -/
theorem T_116_mirror : P_86.left R ↔ P_89.left R ∧ P_85.left R := by
  dsimp [P_86, P_89, P_85]
  constructor
  · rintro ⟨h85, hacc⟩
    refine ⟨?_, h85⟩
    intro f hann hmono
    choose X hX using hann
    have hmem : ∀ (n : ℕ) (r : R), r ∈ leftAnnihilator (X n) ↔ r ∈ f n := by
      intro n r; rw [hX n]; exact Iff.rfl
    let A : ℕ →o {I : Ideal R // ∃ Y : Set R, I = leftAnnihilator Y} :=
      ⟨fun n => ⟨leftAnnihilator (X n), X n, rfl⟩, monotone_nat_of_le_succ fun n r hr =>
        (hmem (n + 1) r).mpr (hmono n ((hmem n r).mp hr))⟩
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition A
    have hA : A n = A (n + 1) := hn (n + 1) (Nat.le_succ n)
    refine ⟨n, fun a ha => (hmem n a).mp ?_⟩
    have : leftAnnihilator (X n) = leftAnnihilator (X (n + 1)) := congrArg Subtype.val hA
    rw [this]
    exact (hmem (n + 1) a).mpr ha
  · rintro ⟨hacc, h85⟩
    refine ⟨h85, ?_⟩
    rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun e => ?_⟩
    -- `e` is a strictly increasing `ℕ`-sequence in the poset of left annihilators.
    have hlt : ∀ n : ℕ, e n < e (n + 1) := fun n => e.map_rel_iff.mpr (Nat.lt_succ_self n)
    obtain ⟨n, hn⟩ := hacc (fun n => ((e n).val : Set R))
      (fun n => by
        obtain ⟨Y, hY⟩ := (e n).property
        exact ⟨Y, by rw [hY]; rfl⟩)
      (fun n => by
        have := (hlt n).le
        exact fun r hr => this hr)
    have hle : e (n + 1) ≤ e n := fun r hr => hn hr
    exact absurd (lt_of_lt_of_le (hlt n) hle) (lt_irrefl _)

@[dart_ring_theorem]
theorem T_116 : P_86.right R ↔ P_89.right R ∧ P_85.right R := T_116_mirror (R := Rᵐᵒᵖ)

end DartLean
