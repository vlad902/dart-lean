module

public import DartLean.Slop.Injectivity.SPRRegularSelfInjective
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.RingTheorems.T_100104
public import DartLean.Slop.RingTheorems.T_219
public import DartLean.Slop.RingTheorems.T_620
public import DartLean.Slop.RingTheorems.T_62
public import DartLean.Slop.RingTheorems.T_90

@[expose] public section

/-! # A one-sided nonsingular right self-injective left CS ring is left self-injective

Right nonsingularity gives regularity by the Johnson–Utumi theorem. Left
nonsingularity and the left CS condition give the Baer property, so the ring
is right Rickart and right principally injective, hence regular. Thus
nonsingularity on either side suffices in place of semiprimitivity (which
implies right nonsingularity here).

Goodearl's Theorem 13.17 then splits the left CS ring into a strongly regular
factor and a left self-injective factor. The strongly regular factor is
right self-injective, hence left self-injective by Goodearl's Corollary 3.9.
The converse uses regularity implying nonsingularity and self-injectivity
implying the CS condition. No published source for the full equivalence is known.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- Left CS, right self-injective rings that are nonsingular on either side are
precisely the regular, two-sided self-injective rings. -/
@[dart_ring_theorem]
theorem T_101581 : (P_73.left R ∨ P_73.right R) ∧ P_80.right R ∧ P_110.left R ↔
    P_14 R ∧ P_80.left R ∧ P_80.right R := by
  constructor
  · rintro ⟨hns, hi, hcs⟩
    have hreg : P_14 R := by
      rcases hns with hl | hr
      · exact T_100104.mp ⟨T_90 hi, (T_62 (P_7_of_P_110_left_of_P_73_left hcs hl)).2⟩
      · exact (P_14.symmetric_iff' R).mpr (T_219 (R := Rᵐᵒᵖ) ⟨hr, hi⟩)
    obtain ⟨e, he, hc, h12, hleft⟩ :=
      SPRRegularSI.exists_split_abelian hreg (isCSRing_of_P_110 hcs)
    have he' : IsIdempotentElem (op e) := by
      change op e * op e = op e
      rw [← op_mul, he.eq]
    have hc' : op e ∈ Set.center Rᵐᵒᵖ := Semigroup.mem_center_iff.mpr fun x =>
      unop_injective ((Semigroup.mem_center_iff.mp hc x.unop).symm)
    have hright : P_80.right he.Corner :=
      P_80.well_defined (opCornerEquiv' he he').symm (PIRegularSI.injective_corner he' hc' hi)
    exact ⟨hreg, SPRRegularSI.left_of_central_corners MP_5_P_80 he hc
      (P_80_left_of_P_12_of_P_80_right h12 hright) hleft, hi⟩
  · rintro ⟨hr, hl, hh⟩
    exact ⟨Or.inl (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hr), hh,
      P_110_of_isCSRing (isCSRing_of_injective hl)⟩

/-- The opposite-ring form of T_101581. -/
theorem T_101581_mirror : (P_73.left R ∨ P_73.right R) ∧ P_80.left R ∧ P_110.right R ↔
    P_14 R ∧ P_80.right R ∧ P_80.left R := by
  constructor
  · rintro ⟨hns, hi, hcs⟩
    have hns' : P_73.left Rᵐᵒᵖ ∨ P_73.right Rᵐᵒᵖ :=
      hns.elim (fun h => Or.inr ((RingProperty.left_iff_right_op R).mp h)) Or.inl
    obtain ⟨h14, hr, hl⟩ := (T_101581 (R := Rᵐᵒᵖ)).mp
      ⟨hns', (RingProperty.left_iff_right_op R).mp hi, hcs⟩
    exact ⟨(P_14.symmetric_iff' R).mpr h14, hr, (RingProperty.left_iff_right_op R).mpr hl⟩
  · rintro ⟨h14, hr, hl⟩
    exact ⟨Or.inl (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular h14), hl,
      P_110_of_isCSRing (isCSRing_of_injective hr)⟩

end DartLean
