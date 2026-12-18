module

public import DartLean.Slop.Injectivity.VRingCapturedCentral
public import DartLean.Slop.Injectivity.VRingCapturedSupportOpposite
public import DartLean.Slop.Injectivity.VRingQuotientFinite
public import DartLean.Slop.Injectivity.VRingStrongPiDescent

@[expose] public section

/-! # Left V, right FI-injective rings are strongly π-regular

The summation obstruction gives direct finiteness of the maximal right quotient.
Every simple left module supported on a captured ideal is injective. On the central
cover of a captured idempotent, this forces a full abelian idempotent, hence strong
π-regularity. These central factors account for the off-diagonal terms of image
projections. On each complementary factor, direct finiteness makes the original
element invertible in its image corner, and FI-injectivity supplies the multiplier
in the base ring.
-/

namespace DartLean

open MulOpposite VRingQuotientFinite VRingCapturedSupport

/-- The central cover of an idempotent in a captured ideal of the maximal right
quotient is strongly π-regular and belongs to that ideal. -/
theorem VRingQuotientFinite.exists_captured_central_factor {R : Type*} [Ring R]
    (hV : P_75.left R) (hFI : P_108.right R)
    {p : MaxLeftQuotientRing Rᵐᵒᵖ} (hp : IsIdempotentElem p)
    (hcap : ∀ a ∈ TwoSidedIdeal.span {p}, a ∈ Set.range MaxLeftQuotientRing.ofRing) :
    ∃ z : RightQuotient R, ∃ hz : IsIdempotentElem z, z ∈ Set.center (RightQuotient R) ∧
      z * op p = op p ∧ z ∈ TwoSidedIdeal.span {op p} ∧ P_45 hz.Corner := by
  let : IsDedekindFiniteMonoid (RightQuotient R) := isDedekindFinite_rightQuotient hV hFI
  have hns := nonsingular_op hV hFI
  let Q := RightQuotient R
  have hpQ : IsIdempotentElem (op p : Q) := congrArg op hp.eq
  refine exists_stronglyPiRegular_central_factor (regular_rightQuotient hns)
    (injective_op_rightQuotient hns) hpQ ?_
  intro L hL hhit
  let : IsSimpleModule Q (Q ⧸ (L : Submodule Q Q)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hL)
  let I := (TwoSidedIdeal.span {op p}).asIdeal
  have hcapQ : ∀ a ∈ I, a ∈ Set.range (rightMap R) := by
    intro a ha
    obtain ⟨r, hr⟩ := hcap a.unop (mem_span_op_singleton_iff.mp ha)
    exact ⟨r.unop, unop_injective hr⟩
  obtain ⟨t, ht⟩ := hhit
  exact (P75.baer_of_captured_ideal hV (rightMap R) I hcapQ
    ⟨op p, TwoSidedIdeal.subset_span (Set.mem_singleton (op p)), t, ht⟩).injective

/-- Left V, right FI-injective rings are strongly π-regular. -/
@[dart_ring_theorem]
theorem T_102223 {R : Type*} [Ring R] : P_75.left R ∧ P_108.right R → P_45 R := by
  rintro ⟨hV, hFI⟩
  let : IsDedekindFiniteMonoid (MaxLeftQuotientRing Rᵐᵒᵖ) :=
    MulOpposite.isDedekindFiniteMonoid_iff.mp (isDedekindFinite_rightQuotient hV hFI)
  apply (P_45.symmetric_iff R).mpr
  refine VRingStrongPiDescent.P_45_of_bounded_captured_factors (nonsingular_op hV hFI) hFI ?_
  intro p hp _ hcap
  exact bounded_captured_factor_unop MaxLeftQuotientRing.ofRing hcap
    (exists_captured_central_factor hV hFI hp hcap)

end DartLean
