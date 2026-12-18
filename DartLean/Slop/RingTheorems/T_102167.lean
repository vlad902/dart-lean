module

public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.CSContinuous.SemiregularCSQuotient
public import DartLean.Slop.Injectivity.CSRegularMaxStronglyPiRegular
public import DartLean.Slop.Injectivity.UtumiUnitRegular
public import DartLean.Slop.Radicals.TNilpotentStronglyPiRegular
public import DartLean.Slop.RingTheorems.T_101714
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.RingTheorems.T_387
public import DartLean.Slop.RingTheorems.T_620

@[expose] public section

/-! # `T_102167` — Left max rings among CS rings with regular top

**Statement.** Let `R` be CS on the left or on the right, with `R ⧸ J(R)` von Neumann regular.
Then `R` is strongly π-regular with left T-nilpotent radical iff `R` is Dedekind finite and left
max. In particular, a left continuous (or right continuous) strongly π-regular ring with left
T-nilpotent radical is left max: a continuous ring is CS with regular top.

No published source for this statement is known. The nearest result is R. L. Snider,
*Semiprimitive π-regular rings of bounded index are left max rings*, Comm. Algebra **29** (2001)
5433–5437, which has no CS hypothesis but assumes bounded index.

## Proof outline

Write `S := R ⧸ J(R)`. In both directions `J(R)` is left T-nilpotent (for a left max ring by
`MarkovMaxPI.P_148_left_iff`), hence nil, so idempotents lift and `R` is semiregular. The CS
property therefore passes to `S`
(`isCSRing_quotient_jacobson_of_isSemiregularRing`).

* `⟹`: `S` is regular, so nonsingular, and CS on one side, so Baer (`T_620`). A strongly π-regular,
  regular Baer ring is a V-ring on both sides (`T_101714`), hence max on both sides (`T_387`), and
  left max lifts along the left T-nilpotent radical (`MarkovMaxPI.P_148_left_iff`).
  A strongly π-regular ring is Dedekind finite.
* `⟸`: `S` is regular, CS on one side, left max and Dedekind finite. So `S` is strongly π-regular
  (`CSRegularMax.P_45_of_isCSRing`, applied to `Sᵐᵒᵖ` if `S` is right CS), and strong π-regularity
  lifts along the left T-nilpotent radical.
-/

namespace DartLean

universe u

namespace CSRegularTopMax

variable {R : Type u} [Ring R]

/-- A top regular ring with nil Jacobson radical is semiregular. -/
theorem isSemiregularRing_of_P_31_of_P_22 (h31 : P_31 R) (h22 : P_22 R) :
    IsSemiregularRing R := by
  refine isSemiregularRing_of_p50 ⟨fun x hx => ?_, h31⟩
  obtain ⟨e, he, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (Ring.jacobson R)) (fun a ha => h22 a (by rwa [Ideal.mk_ker] at ha))
    _ ⟨x, rfl⟩ hx
  exact ⟨e, he, hfe⟩

/-- The left CS property passes to `R ⧸ J(R)` when the latter is regular and `J(R)` is nil. -/
theorem P_110_left_quotient_jacobson (h31 : P_31 R) (h22 : P_22 R) (h : P_110.left R) :
    P_110.left (R ⧸ Ring.jacobson R) :=
  P_110_of_isCSRing <| isCSRing_quotient_jacobson_of_isSemiregularRing (isCSRing_of_P_110 h)
    (isSemiregularRing_of_P_31_of_P_22 h31 h22)

/-- The right CS property passes to `R ⧸ J(R)` when the latter is regular and `J(R)` is nil. -/
theorem P_110_right_quotient_jacobson (h31 : P_31 R) (h22 : P_22 R) (h : P_110.right R) :
    P_110.right (R ⧸ Ring.jacobson R) := by
  have hq : P_110.left (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    P_110_left_quotient_jacobson (P_31.symmetric h31) (P_22.symmetric h22) h
  exact P_110.well_defined ((Ideal.quotEquivOfEq (ker_op_quotient_mk R).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f := (Ideal.Quotient.mk (Ring.jacobson R)).op)
      (MulOpposite.op_surjective.comp
        (Ideal.Quotient.mk_surjective.comp MulOpposite.unop_surjective)))) hq

/-- A strongly π-regular ring with regular top and nil radical that is CS on one side has a top
that is a V-ring on both sides. -/
theorem P_75_quotient_jacobson (hcs : P_110.left R ∨ P_110.right R) (h31 : P_31 R)
    (h22 : P_22 R) (h45 : P_45 R) :
    P_75.left (R ⧸ Ring.jacobson R) ∧ P_75.right (R ⧸ Ring.jacobson R) := by
  have h14 : P_14 (R ⧸ Ring.jacobson R) := h31
  have h7 : P_7 (R ⧸ Ring.jacobson R) := by
    rcases hcs with h | h
    · exact P_7_of_P_110_left_of_P_73_left (P_110_left_quotient_jacobson h31 h22 h)
        (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular h14)
    · exact T_620 ⟨CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular (P_14.symmetric h14),
        P_110_right_quotient_jacobson h31 h22 h⟩
  refine T_101714 ⟨h7, h14, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨n, y, hn, hy⟩ := h45 a
  exact ⟨n, Ideal.Quotient.mk _ y, hn, by rw [← map_pow, ← map_pow, ← map_mul, ← hy]⟩

end CSRegularTopMax

open CSRegularTopMax

/-- **T_102167**: a ring that is CS on one side and has regular top is strongly π-regular with left
T-nilpotent radical iff it is Dedekind finite and left max. -/
@[dart_ring_theorem]
theorem T_102167 {R : Type u} [Ring R] :
    (P_110.left R ∨ P_110.right R) ∧ P_31 R ∧ P_45 R ∧ P_97.left R ↔
      (P_110.left R ∨ P_110.right R) ∧ P_31 R ∧ P_41 R ∧ P_148.left R := by
  constructor
  · rintro ⟨hcs, h31, h45, h97⟩
    exact ⟨hcs, h31, SPRRegularSI.isDedekindFiniteMonoid h45, MarkovMaxPI.P_148_left_iff.mpr
      ⟨T_387 (P_75_quotient_jacobson hcs h31 (T_153 (.inl h97)) h45).1, h97⟩⟩
  · rintro ⟨hcs, h31, h41, h148⟩
    obtain ⟨hmax, h97⟩ := MarkovMaxPI.P_148_left_iff.mp h148
    have h22 : P_22 R := T_153 (.inl h97)
    have hdf : P_41 (R ⧸ Ring.jacobson R) :=
      UtumiUnitRegular.isDedekindFiniteMonoid_quotient_jacobson h41
    have h14 : P_14 (R ⧸ Ring.jacobson R) := h31
    refine ⟨hcs, h31, P_45_of_quotient_jacobson_of_P_97_left h97 ?_, h97⟩
    rcases hcs with h | h
    · exact CSRegularMax.P_45_of_isCSRing h14
        (isCSRing_of_P_110 (P_110_left_quotient_jacobson h31 h22 h)) (.inl hmax) hdf
    · exact (SymmetricRingProperty.symmetric_iff _ P_45).mpr <|
        CSRegularMax.P_45_of_isCSRing (P_14.symmetric h14)
          (isCSRing_of_P_110 (P_110_right_quotient_jacobson h31 h22 h))
          (.inr (RingProperty.right_op_of_left _ hmax)) (P_41.symmetric hdf)

/-- Right-handed mirror of `T_102167`. -/
theorem T_102167_right {R : Type u} [Ring R] :
    (P_110.left R ∨ P_110.right R) ∧ P_31 R ∧ P_45 R ∧ P_97.right R ↔
      (P_110.left R ∨ P_110.right R) ∧ P_31 R ∧ P_41 R ∧ P_148.right R := by
  rw [or_comm, P_31.symmetric_iff' R, P_45.symmetric_iff' R, P_41.symmetric_iff' R,
    RingProperty.left_iff_right_op (P := P_110) R]
  exact T_102167 (R := Rᵐᵒᵖ)

/-- The continuous case: a left continuous, strongly π-regular ring with left T-nilpotent radical
is left max. -/
theorem P_148_left_of_P_92_left_of_P_45_of_P_97_left {R : Type u} [Ring R] :
    P_92.left R ∧ P_45 R ∧ P_97.left R → P_148.left R := fun ⟨h92, h45, h97⟩ =>
  (T_102167.mp ⟨.inl (P_110_of_isCSRing h92.1),
    isVonNeumannRegular_quotient_of_isSemiregularRing
      (isSemiregularRing_of_isCSRing_of_isC2 h92.1 h92.2), h45, h97⟩).2.2.2

end DartLean
