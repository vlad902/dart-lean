module

public import DartLean.Slop.CSContinuous.SemiregularCSQuotient
public import DartLean.Slop.Injectivity.CSRegularMaxStronglyPiRegular
public import DartLean.Slop.Radicals.TNilpotentStronglyPiRegular
public import DartLean.Slop.Regular.DirectlyInfiniteNotMax
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingTheorems.T_101856.GoodTrace
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # `T_102357` — Left CS, top regular, right max ⟹ strongly π-regular

**Statement.** *"ring is CS on the left AND ring is top regular AND ring is max ring on the right
===> ring is strongly π-regular"*.

No published source for this theorem is known; the proof is this project's.  It applies to left
continuous rings, which are left CS with `R ⧸ J(R)` regular.

## Proof outline

1. Right max makes `J(R)` right T-nilpotent (`T_388`), so idempotents lift modulo `J(R)` and `R` is
   semiregular.  Hence `S := R ⧸ J(R)` is von Neumann regular and left CS
   (`isCSRing_quotient_jacobson_of_isSemiregularRing`), and it is right max as a quotient of `R`.
2. `S` is Dedekind finite (`InjectiveNoMaximal.isDedekindFiniteMonoid_of_isCSRing`).  By
   `SPRRegularSI.exists_split_abelian` (Goodearl, *Von Neumann Regular Rings*, Thm. 13.17), `S`
   splits centrally into a strongly regular corner and a left self-injective corner.  The second
   is right max, so it is Dedekind finite
   (`InjectiveNoMaximal.isDedekindFiniteMonoid_of_P_148_right`): otherwise a nonzero corner of it
   contains `x i * y j = δᵢⱼ` (`i, j : ℕ`), and an injective right module containing that corner
   has no maximal submodule.
3. So `S` is strongly π-regular (`CSRegularMax.P_45_of_isCSRing`), and this lifts to `R` along the
   right T-nilpotent radical.
-/

namespace DartLean

universe u

/-- **A von Neumann regular, left CS, right max ring is Dedekind finite.** -/
theorem InjectiveNoMaximal.isDedekindFiniteMonoid_of_isCSRing {S : Type u} [Ring S]
    (hreg : IsVonNeumannRegular S) (hcs : IsCSRing S) (hmax : P_148.right S) :
    IsDedekindFiniteMonoid S := by
  obtain ⟨u, hu, huc, h12, hinj⟩ := SPRRegularSI.exists_split_abelian hreg hcs
  exact SPRRegularSI.left_of_central_corners (P := P_41) (MP_5_of_MP_6 MP_6_P_41) hu huc
    (SPRRegularSI.isDedekindFiniteMonoid (T_39 h12))
    (isDedekindFiniteMonoid_of_P_148_right (Corner.isVonNeumannRegular hu.one_sub hreg) hinj
      (P_148_right_corner hu.one_sub hmax))

/-- **T_102357**: a left CS, right max ring `R` with `R ⧸ J(R)` von Neumann regular is strongly
π-regular. -/
@[dart_ring_theorem]
theorem T_102357 {R : Type u} [Ring R] :
    P_110.left R ∧ P_31 R ∧ P_148.right R → P_45 R := by
  rintro ⟨h110, h31, h148⟩
  have hT : P_97.right R := T_388 h148
  have hsemi : IsSemiregularRing R :=
    isSemiregularRing_of_p50 ⟨T101856.liftRad_of_p97_right hT, h31⟩
  have hcs : IsCSRing R := isCSRing_of_P_110 h110
  have hcsS := isCSRing_quotient_jacobson_of_isSemiregularRing hcs hsemi
  have hmaxS : P_148.right (R ⧸ Ring.jacobson R) :=
    MarkovMaxPI.P_148_right_of_surjective (Ideal.Quotient.mk (Ring.jacobson R))
      Ideal.Quotient.mk_surjective h148
  exact P_45_of_quotient_jacobson_of_P_97_right hT
    (CSRegularMax.P_45_of_isCSRing h31 hcsS (.inr hmaxS)
      (InjectiveNoMaximal.isDedekindFiniteMonoid_of_isCSRing h31 hcsS hmaxS))

/-- Right-handed mirror of `T_102357`: a right CS, left max ring with `R ⧸ J(R)` von Neumann
regular is strongly π-regular. -/
theorem T_102357_right {R : Type u} [Ring R] :
    P_110.right R ∧ P_31 R ∧ P_148.left R → P_45 R :=
  fun ⟨h110, h31, h148⟩ =>
    (SymmetricRingProperty.symmetric_iff R P_45).mpr
      (T_102357 (R := Rᵐᵒᵖ) ⟨h110, P_31.symmetric h31, RingProperty.right_op_of_left R h148⟩)

end DartLean
