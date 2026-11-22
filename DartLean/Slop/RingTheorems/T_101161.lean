module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Socle.VRingAnnihilatorSplit

@[expose] public section

universe u

namespace DartLean

/-! # `T_101161` — directly irreducible ∧ left V ∧ right ACC annihilator ⟹ simple

**Source.** F. Hansen, *On one-sided prime ideals*, Pacific J. Math. 58 (1975) 79–85, Theorem 1:
a right V-ring with ACC on left annihilators is a finite direct sum of simple V-rings.  Mirrored
(left V, ACC on right annihilators = DCC on left annihilators) this is
`VRingAnnihilatorSplit.exists_central_idempotent`, and a directly irreducible finite product of
simple rings is simple.

**Proof** (`DartLean/Slop/Socle/VRingAnnihilatorSplit.lean`).  Write `l(X)` for left annihilators.
1. If `Q` is a proper two-sided ideal and `F ⊆ Q` finite then `l(F) ≠ 0`: `Q` kills
   the injective simple module `R/𝔪` (`𝔪 ⊇ Q` maximal left); if `l(F) = 0`, `r ↦ (r a)_{a ∈ F}`
   embeds `R` in `R^F` and extending `r ↦ r • [1]` gives `[1] = Σ a • g(eₐ) = 0`.
2. DCC on left annihilators (`P_89.right`) then gives `l(Q) ≠ 0` for every proper two-sided `Q`.
3. `R` is semiprime (`J(R) = 0`).  For a two-sided ideal `P`, `P ∩ l(P) = 0` and
   `l(P + l(P)) = 0`, so `P + l(P) = R`; writing `1 = p + e` gives a central idempotent `e` with
   `P = l(e)`.
4. Directly irreducible: `e = 0` (then `P = R`) or `e = 1` (then `P = 0`).

`Nontrivial R` is added (DaRT assumes nontrivial rings; the zero ring satisfies the three
hypotheses but is not simple).
-/

variable {R : Type u} [Ring R]

/-- **T_101161** (side `2`/`3` as in DaRT): *directly irreducible ∧ left V ring ∧ ACC on right
annihilators ⟹ simple*. -/
@[dart_ring_theorem]
theorem T_101161 [Nontrivial R] : P_38 R ∧ P_75.left R ∧ P_89.right R → P_3 R := by
  rintro ⟨hdi, hV, h89⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  obtain ⟨e, he, hc, hmem⟩ := VRingAnnihilatorSplit.exists_central_idempotent hV h89
    (P := I.asIdeal) fun a ha r => by
      rw [TwoSidedIdeal.mem_asIdeal] at ha ⊢; exact I.mul_mem_right a r ha
  have hmem' : ∀ x, x ∈ I ↔ x * e = 0 := fun x => by
    rw [← TwoSidedIdeal.mem_asIdeal]; exact hmem x
  rcases hdi e he hc with rfl | rfl
  · right
    exact eq_top_iff.mpr fun x _ => (hmem' x).mpr (mul_zero x)
  · left
    exact eq_bot_iff.mpr fun x hx => by
      rw [TwoSidedIdeal.mem_bot]; simpa using (hmem' x).mp hx

/-- The side-swapped mirror of `T_101161`. -/
theorem T_101161_right [Nontrivial R] : P_38 R ∧ P_75.right R ∧ P_89.left R → P_3 R := by
  rintro ⟨hdi, hV, h89⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_3).mpr
    (T_101161 ⟨(SymmetricRingProperty.symmetric_iff' R P_38).mp hdi, hV,
      (RingProperty.left_iff_right_op R).mp h89⟩)

end DartLean
