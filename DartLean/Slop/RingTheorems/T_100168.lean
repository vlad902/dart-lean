module

public import DartLean.Slop.CSContinuous.DualKaschQuasiContinuous
public import DartLean.Slop.RingTheorems.T_100171

@[expose] public section

universe u

namespace DartLean

/-! # `T_100168` — right simple-injective: Kasch both sides ⟺ semiperfect ∧ essential right socle

**Citation** (`T_100168/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Proposition 6.36, p. 151: for a right simple-injective ring,
*left and right Kasch* ⟺ *semiperfect with `Sr ⊆ess R_R`*.

**Statement vs entry.**  Exactly the entry (as an iff under the common hypothesis `P_107.right`).
* (⟸) is T_100171's Kasch part, `T_100171`.
* (⟹) follows N-Y's proof mirrored to the left (`DartLean/Slop/CSContinuous/DualKaschQuasiContinuous.lean`),
  with N-Y's Theorem 6.15 replaced by `CSKasch.p99_p101_left_of_cs_kasch` (CS + Kasch ⟹ essential
  socle).  It only uses right simple-injectivity + right Kasch through *right duality*
  (`rl(T) = T`, N-Y Prop. 6.14(1), `T_230`), so it is proved in the stronger form
  `T_100168_dual`: *right dual ∧ left Kasch ⟹ semiperfect ∧ essential right socle ∧ right
  quasi-continuous* (beyond the entry; this is the `LOG.yaml` row). -/

open MulOpposite

variable {R : Type u} [Ring R]

/-- **Generalization of T_100168 (⟹), not part of the entry**: a right dual, left Kasch ring is
semiperfect, right quasi-continuous and has essential right socle. -/
@[dart_ring_theorem]
theorem T_100168 : P_91.right R ∧ P_81.left R →
    P_25 R ∧ P_101.right R ∧ P_109.right R := by
  rintro ⟨h91, h81⟩
  have h81' : P_81.right Rᵐᵒᵖ := P_81.well_defined (RingEquiv.opOp R) h81
  obtain ⟨h25, h101, h109⟩ :=
    DualKasch.P_25_P_101_left_of_P_91_left_of_P_81_right (R := Rᵐᵒᵖ) h91 h81'
  exact ⟨(SymmetricRingProperty.symmetric_iff R P_25).mpr h25, h101, h109⟩

/-- **T_100168** (DaRT side codes `1 ∧ 3 ⟺ 0 ∧ 3 ∧ 3`): *for a right simple-injective ring, Kasch on
both sides ⟺ semiperfect ∧ essential right socle*. -/
theorem T_100168_simpleInjective :
    P_107.right R ∧ (P_81.left R ∧ P_81.right R) ↔ P_107.right R ∧ (P_25 R ∧ P_101.right R) :=
  and_congr_right_iff.mpr fun h107 => by
  constructor
  · rintro ⟨h81L, h81R⟩
    have h91 : P_91.right R := T_230 (R := Rᵐᵒᵖ) ⟨h81R, h107⟩
    obtain ⟨h25, h101, -⟩ := T_100168 ⟨h91, h81L⟩
    exact ⟨h25, h101⟩
  · rintro ⟨h25, h101⟩
    exact (T_100171 ⟨h25, h107, h101⟩).1

end DartLean
