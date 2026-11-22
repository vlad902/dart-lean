module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_82.Def
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.RingTheorems.T_87
public import DartLean.Slop.RingTheorems.T_91
public import DartLean.Slop.RingTheorems.T_198
public import DartLean.Slop.RingTheorems.T_201
public import DartLean.Slop.RingTheorems.T_202
public import DartLean.Slop.RingTheorems.T_229

@[expose] public section

universe u

namespace DartLean

namespace T_210

variable {R : Type u} [Ring R]

/-- The one-sided-perfect core of `LOG_000210` (perfect on the right): two-sided cogenerator plus
right perfect gives quasi-Frobenius. Composes `T_202` (cogenerator ⟹ Kasch, both sides), `T_87`
(PF `⟺` opposite-side Kasch ∧ same-side cogenerator, applied on each side to extract self-injectivity
on both sides), `T_91` (self-injective ⟹ FI-injective, both sides), `T_229` (FI-injective ∧ Kasch,
both sides, `⟹` dual, both sides) and `T_201` (dual, both sides, `⟹` Ikeda–Nakayama, both sides),
finally consumed by `T_198` together with the right-perfect hypothesis. -/
theorem core (hcogL : P_102.{u}.left R) (hcogR : P_102.{u}.right R)
    (hperfR : P_82.right R) : P_19 R := by
  have hkL : P_81.left R := T_202 hcogL
  have hkR : P_81.right R := T_202 (R := Rᵐᵒᵖ) hcogR
  have hpfL : P_78.left R := (T_87 (R := R)).mpr ⟨hkR, hcogL⟩
  have hpfR : P_78.right R := (T_87 (R := Rᵐᵒᵖ)).mpr ⟨RingProperty.right_op_of_left R hkL, hcogR⟩
  obtain ⟨hsiL, -⟩ := id hpfL
  obtain ⟨hsiR, -⟩ := id hpfR
  have hfiL : P_108.left R := T_91 hsiL
  have hfiR : P_108.right R := T_91 (R := Rᵐᵒᵖ) hsiR
  have hdual : P_91.left R ∧ P_91.right R := (T_229 (R := R)).mpr ⟨⟨hfiL, hfiR⟩, ⟨hkL, hkR⟩⟩
  have hIN : P_106.left R ∧ P_106.right R := T_201 hdual
  exact T_198 ⟨hIN, hperfR⟩

end T_210

variable {R : Type u} [Ring R]

/-- DART `LOG_000210`, citing Lam, *Lectures on Modules and Rings* (GTM 189), p. 540, Exercise 19.31
(Osofsky): *"Let `R` be a cogenerator ring. If `R` is 1-sided perfect, show that `R` is QF."*
Verbatim: *"ring is cogenerator ring on the left and right AND ring is perfect on the left or right
`===>` ring is quasi-Frobenius."*

Raw DART: `hyps = ring_deduced("has",1,102) AND ring_deduced("has",4,82)`,
`concs = ring_deduced("has",0,19)`. Side `1` on `P_102` is the two-sided conjunction
`P_102.left R ∧ P_102.right R`; side `4` on `P_82` is the disjunction `P_82.left R ∨ P_82.right R`;
`P_19` is a `SymmetricRingProperty`, so the conclusion is unsuffixed.

**Chain.** `T_210.core` proves the right-perfect case (see its docstring for the six-theorem
composition, exactly `T_87`, `T_91`, `T_198`, `T_201`, `T_202`, `T_229` from the `derived_from`
set — `T_86` is not needed, since the self-injectivity component of `P_78.left`/`P_78.right` is
extracted by unfolding `P_78`'s own definition rather than by re-deriving it from essential-socle
data). Since `P_102.left R ∧ P_102.right R` is itself invariant under `R ↦ Rᵐᵒᵖ` (swapping the two
conjuncts) and `P_19` is symmetric, the left-perfect case follows by running `T_210.core` at `Rᵐᵒᵖ`
and transporting the conclusion back along `SymmetricRingProperty.symmetric_iff'`. -/
@[dart_ring_theorem]
theorem T_210 : (P_102.{u}.left R ∧ P_102.{u}.right R) ∧ (P_82.left R ∨ P_82.right R) →
    P_19 R := by
  rintro ⟨⟨hcogL, hcogR⟩, hperf | hperf⟩
  · refine (SymmetricRingProperty.symmetric_iff' R P_19).mpr ?_
    exact T_210.core (R := Rᵐᵒᵖ) hcogR (RingProperty.right_op_of_left R hcogL)
      (RingProperty.right_op_of_left R hperf)
  · exact T_210.core hcogL hcogR hperf

end DartLean
