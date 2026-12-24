module

public import DartLean.Slop.CSContinuous.SemiperfectContinuous
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.FPF.FPFPiRegularCorner
public import DartLean.Slop.Regular.Semiregular
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_92.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_102186` — left quasi-continuous ∧ top regular ∧ nil radical ⟹ left continuous

**Statement.** `P_109.left R ∧ P_31 R ∧ P_22 R → P_92.left R`, i.e. *"ring is quasi-continuous
on the left AND ring is top regular AND ring is nil radical ===> ring is continuous on the left"*
(`T_102186/LOG.yaml`).

**Proof.** Let `J = J(R)`. `P_109.left` already supplies the CS half of continuity, so it
remains to prove `C2`.

1. `P_109.left` implies the annihilator-splitting property `IsAnnSplitRing R` (Nicholson–Yousif,
   *Quasi-Frobenius Rings*, CUP 2003, Theorem 6.31 (1) ⟹ (4);
   `isAnnSplitRing_of_p109`).
2. `P_22` makes `J` a nil ideal, hence idempotents lift modulo `J`
   (`idempotentsLiftModJacobson_of_nil`). Together with top regularity `P_31`, this says `R` is
   semiregular (`P_50`), hence satisfies Nicholson's criterion `IsSemiregularRing R`
   (`isSemiregularRing_of_p50`).
3. In an annihilator-splitting ring every nilpotent element of `J` has essential left
   annihilator (`FPFPiRegSing.isEssential_of_isNilpotent`), so `J ⊆ Z(_R R)`.
4. Nicholson–Yousif Lemma 4.25 (`isC2Ring_of_isSemiregularRing`) now gives `C2` from
   semiregularity and `J ⊆ Z(_R R)`.

Combining `C1` with `C2` gives `P_92.left R`.

**Citation.**  No published source for the combined implication is known.  The component results
used in steps 1, 2 and 4 are in Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226
(2000); Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003; and Mohamed–Müller, *Continuous and
Discrete Modules*, LMS Lecture Note Series 147, CUP 1990.  The strengthening with a regular top
and nil radical is not in these sources.
-/

variable {R : Type u} [Ring R]

/-- **T_102186** (matching `T_102186/LOG.yaml`, side codes `2:109 ∧ 0:31 ∧ 0:22 ⟹ 2:92`):
*left quasi-continuous ∧ top regular ∧ nil radical ⟹ left continuous.* -/
@[dart_ring_theorem]
theorem T_102186 : P_109.left R ∧ P_31 R ∧ P_22 R → P_92.left R := by
  rintro ⟨h109, h31, h22⟩
  have hsplit : IsAnnSplitRing R := isAnnSplitRing_of_p109 h109
  have hliftRad : P50.LiftRad R :=
    idempotentsLiftModJacobson_iff.mp (idempotentsLiftModJacobson_of_nil h22)
  have h50 : P_50 R := ⟨hliftRad, h31⟩
  have hsr : IsSemiregularRing R := isSemiregularRing_of_p50 h50
  have hJZ : ∀ a ∈ Ring.jacobson R, IsEssential (leftAnnihilator {a}) :=
    fun a ha => FPFPiRegSing.isEssential_of_isNilpotent hsplit ha (h22 a ha)
  exact ⟨h109.1, isC2Ring_of_isSemiregularRing hsr hJZ⟩

/-- Mirror of **T_102186** (side codes `3:109 ∧ 0:31 ∧ 0:22 ⟹ 3:92`): *right quasi-continuous ∧
top regular ∧ nil radical ⟹ right continuous.* -/
theorem T_102186_right : P_109.right R ∧ P_31 R ∧ P_22 R → P_92.right R :=
  fun ⟨h109, h31, h22⟩ =>
    T_102186 (R := Rᵐᵒᵖ) ⟨h109, P_31.symmetric h31, P_22.symmetric h22⟩

end DartLean
