module

public import DartLean.Slop.RingTheorems.T_603
public import DartLean.Slop.RingTheorems.T_100630
public import DartLean.Slop.RingTheorems.T_114
public import DartLean.Slop.RingTheorems.T_151
public import DartLean.Slop.RingTheorems.T_203
public import DartLean.Slop.RingTheorems.T_218
public import DartLean.Slop.RingTheorems.T_90

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000604`: *"ring is finitely pseudo-Frobenius on the right AND ring is semiperfect
AND ring is co-Hopfian on the right `<==>` ring is finitely pseudo-Frobenius on the right AND
ring is self-injective on the right AND ring is finite uniform dimension on the right."*

**Citation.** `CITE_000713` = `PUB_000395` (H. Yoshimura, *Finitely pseudo-Frobenius rings*,
International Symposium on Ring Theory, 2001), Corollary 2.5, p. 413.

**Proof.** `⟹`: finite uniform dimension is `T_603`, and a right FPF, right co-Hopfian ring of
finite right uniform dimension is right self-injective (`T_100630`).  `⟸`: finite uniform
dimension gives orthogonally finite (`T_114`); with right self-injectivity that is semiperfect
(`T_218`), and Dedekind-finite plus right pseudo-injective is right co-Hopfian (`T_151`,
`T_90`, `T_203`).

**Sides.** Every one-sided atom carries side `3`. -/
@[dart_ring_theorem]
theorem T_604 : P_79.{u}.right R ∧ P_25 R ∧ P_83.right R ↔
    P_79.{u}.right R ∧ P_80.right R ∧ P_85.right R := by
  constructor
  · rintro ⟨h79, h25, h83⟩
    have h85 := T_603 ⟨h79, h25⟩
    exact ⟨h79, T_100630 ⟨h79, h85, h83⟩, h85⟩
  · rintro ⟨h79, h80, h85⟩
    have h39 : P_39 R := T_114 (Or.inr h85)
    refine ⟨h79, (SymmetricRingProperty.symmetric_iff R P_25).mpr
      (T_218 (R := Rᵐᵒᵖ) ⟨P_39.symmetric h39, h80⟩), T_203 ⟨T_151 h39, T_90 h80⟩⟩

end DartLean
