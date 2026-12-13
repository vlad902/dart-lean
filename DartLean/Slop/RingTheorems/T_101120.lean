module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.Socle.MaxRingFreeIdeal
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101120` — one-sided free ideal ring ∧ max ring (left) ⟹ simple

"ring is free ideal ring on the left or right AND ring is max ring on the left ===> ring is
simple".

**Proof** (`DartLean/Slop/Socle/MaxRingFreeIdeal.lean`).  If `R` is max on either side, `I`
is a two-sided ideal and `a ∈ I`, then `a ^ k ∈ I ^ (k + 1)` for some `k` — otherwise the colimit
of `R ⧸ I ^ n` along `· a` is a nonzero module with no simple quotient.  If a nonzero proper ideal
`I` is free as a left (or right) module, a basis vector `a` with coordinate `c` (`c a = 1`) has
`c (a ^ k a) = a ^ k`, while coordinates of elements of `I ^ (k + 1) = I ^ k I` lie in `I ^ k`; by
induction from `1 ∉ I`, `a ^ k ∉ I ^ (k + 1)` for all `k`.  So `R` has no nonzero proper ideal.
The left fir case is `MaxRingPRU.isSimpleRing_of_free_left`, the right fir case
`MaxRingPRU.isSimpleRing_of_free_right`.

**Strengthening.**  Only freeness of the *two-sided* ideals is used — not of all left ideals, and
not the unique-rank (IBN) clause, except to get `Nontrivial R` — and max on *either* side suffices
(`MaxRingPRU.isSimpleRing_of_free_left`).  It generalizes `LOG_000392` (principal left ideal domain
∧ left max ⟹ simple).  Projective ideals do not suffice (a hereditary max domain need not be
simple).  No published source is known; the proof is this project's own.

The mirror `T_101120_right` has max ring on the right.
-/

variable {R : Type u} [Ring R]

/-- **T_101120** (matching `T_101120/LOG.yaml`, side codes `4:93 ∧ 2:148 ⟹ 0:3`):
*free ideal ring on the left or right ∧ max ring on the left ⟹ simple.* -/
@[dart_ring_theorem]
theorem T_101120 : (P_93.left R ∨ P_93.right R) ∧ P_148.left R → P_3 R := by
  rintro ⟨⟨hfree, hibn⟩ | ⟨hfree, hibn⟩, hmax⟩
  · have : InvariantBasisNumber R := hibn
    exact MaxRingPRU.isSimpleRing_of_free_left (fun J => hfree J.asIdeal) (Or.inl hmax)
  · have : InvariantBasisNumber Rᵐᵒᵖ := hibn
    have : Nontrivial R := (MulOpposite.unop_injective (α := R)).nontrivial
    exact MaxRingPRU.isSimpleRing_of_free_right (fun J => hfree J.asIdeal) (Or.inl hmax)

/-- **T_101120, mirror** (`4:93 ∧ 3:148 ⟹ 0:3`):
*free ideal ring on the left or right ∧ max ring on the right ⟹ simple.* -/
theorem T_101120_right : (P_93.left R ∨ P_93.right R) ∧ P_148.right R → P_3 R := by
  rintro ⟨⟨hfree, hibn⟩ | ⟨hfree, hibn⟩, hmax⟩
  · have : InvariantBasisNumber R := hibn
    exact MaxRingPRU.isSimpleRing_of_free_left (fun J => hfree J.asIdeal) (Or.inr hmax)
  · have : InvariantBasisNumber Rᵐᵒᵖ := hibn
    have : Nontrivial R := (MulOpposite.unop_injective (α := R)).nontrivial
    exact MaxRingPRU.isSimpleRing_of_free_right (fun J => hfree J.asIdeal) (Or.inr hmax)

end DartLean
