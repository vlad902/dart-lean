module

public import DartLean.Slop.Injectivity.LocalSimpleInjectiveSocle
public import DartLean.RingProperties.P_23.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100442` — a local right simple-injective ring with nonzero right socle has simple socles

**Source** (extended here, so not the rule's citation): Y. Baba and K. Oshiro, *Classical Artinian Rings and Related
Topics*, World Scientific (2009), §10.1, Fact 10.1.5(1), p. 263: for `R` local semiprimary with
`J² ≠ 0`, `J³ = 0` and `S = J²`, *"Assume that `R_R` is (simple-)injective.  Then `_R S` and `S_R`
are simple."*

**Generalization.**  The book's standing hypotheses `J² ≠ 0 = J³` (Loewy length `3`) and
"semiprimary" are only used to make the right socle nonzero.  The theorem needs just: `R` local,
right simple-injective, with nonzero right socle (`P_100.right`).  Semiprimary rings have nonzero
socles, so the book's setting (and the originally proposed row with Loewy length `3`) is a special
case; no chain condition is needed, and simple-injectivity is never upgraded to self-injectivity
(Baba–Oshiro Fact 10.1.3 is not used).  The conclusion is the full "simple socle on both sides"
(`P_98.left ∧ P_98.right`), not just simplicity of `J²`.

Proof: see `DartLean/Slop/Injectivity/LocalSimpleInjectiveSocle.lean` (left-handed core
`LocalSimpleInjectiveSocle.P_98_left_and_right`), applied to `Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R]

/-- **T_100442**: a local ring that is right simple-injective with nonzero right socle has a simple
socle on both sides. -/
@[dart_ring_theorem]
theorem T_100442 :
    P_23 R ∧ P_100.right R ∧ P_107.right R → P_98.left R ∧ P_98.right R :=
  fun ⟨h23, h100, h107⟩ => by
  have : IsLocalRing Rᵐᵒᵖ := P_23.symmetric h23
  obtain ⟨hl, hr⟩ := LocalSimpleInjectiveSocle.P_98_left_and_right (R := Rᵐᵒᵖ) h107 h100
  exact ⟨(RingProperty.left_iff_right_op R).mpr hr, hl⟩

end DartLean
