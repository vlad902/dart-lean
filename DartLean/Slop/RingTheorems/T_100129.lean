module

public import DartLean.Slop.CSContinuous.SemiperfectContinuous
public import DartLean.Slop.RingTheorems.T_102
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.Slop.RingTheorems.T_151
public import DartLean.Slop.ChainConditions.PFSemilocal
public import DartLean.Slop.CSContinuous.QuasiContinuousSemiperfect

@[expose] public section

universe u

namespace DartLean

/-! # `T_100129` — semiperfect continuous rings (Nicholson–Yousif, Theorem 4.27)

**Citation** (`T_100129/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 4.27, p. 93, (1) ⟺ (4): *`R` is semiperfect and
right continuous iff `R` is right quasi-continuous, I-finite (= orthogonally finite), and
monomorphisms `R_R → R_R` are epic (= right co-Hopfian).*

**Statement vs entry.**  Same as the entry (an iff).  The entry records `symmetric: true`; since
`P_25`, `P_39` are two-sided and the left mirror is proved here too (`T_100129_left`), `LOG.yaml`
uses `symmetric: false` so that DaRT also adds the mirror.

Proof (left-handed, `T_100129_left`).  (⇒) continuous ⟹ quasi-continuous (`T_138`); semilocal ⟹
orthogonally finite ⟹ Dedekind-finite (`T_151`); C2 + Dedekind-finite ⟹ co-Hopfian
(`p83_left_of_isC2Ring`).  (⇐) quasi-continuous ⟹ annihilator splitting (N&Y 6.31,
`isAnnSplitRing_of_p109`); with I-finite + co-Hopfian this gives semiperfect and `J ⊆ Z`
(`QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular`); semiperfect ⟹
semiregular, and semiregular + `J ⊆ Z` ⟹ C2 (N&Y Lemma 4.25, `isC2Ring_of_isSemiregularRing`). -/

variable {R : Type u} [Ring R]

/-- Left-handed **T_100129**: *semiperfect ∧ left continuous ⟺ left quasi-continuous ∧ orthogonally
finite ∧ left co-Hopfian*. -/
theorem T_100129_left : P_25 R ∧ P_92.left R ↔ P_109.left R ∧ P_39 R ∧ P_83.left R := by
  constructor
  · rintro ⟨hsp, hcont⟩
    have h39 : P_39 R := orthogonallyFinite_of_isArtinianRing_quotient hsp.1
    exact ⟨T_138 hcont, h39, p83_left_of_isC2Ring hcont.2 (T_151 h39)⟩
  · rintro ⟨hqc, h39, h83⟩
    obtain ⟨hsp, -, hJ⟩ := QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular
      (isAnnSplitRing_of_p109 hqc) h39 h83
    have hsp' := isSemiperfectRing_iff_isArtinianRing.mp hsp
    have hP25 : P_25 R := ⟨hsp'.1, idempotentsLiftModJacobson_iff.mp hsp'.2⟩
    exact ⟨hP25, hqc.1, isC2Ring_of_isSemiregularRing (isSemiregularRing_of_p50 (T_102 hP25)) hJ⟩

/-- **T_100129** (DaRT side codes `0, 3 ⟺ 3, 0, 3`): *semiperfect ∧ right continuous ⟺ right
quasi-continuous ∧ orthogonally finite ∧ right co-Hopfian*. -/
@[dart_ring_theorem]
theorem T_100129 : P_25 R ∧ P_92.right R ↔ P_109.right R ∧ P_39 R ∧ P_83.right R := by
  have h := T_100129_left (R := Rᵐᵒᵖ)
  rw [← SymmetricRingProperty.symmetric_iff' R P_25, ← SymmetricRingProperty.symmetric_iff' R P_39]
    at h
  exact h

end DartLean
