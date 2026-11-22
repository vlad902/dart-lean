module

public import DartLean.Slop.RingTheorems.T_101245
public import DartLean.Slop.RingProperties.P_92.Meta
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.RingTheorems.T_620
public import DartLean.Slop.RingTheorems.T_100414
public import DartLean.Slop.RingTheorems.T_100842
public import DartLean.Slop.RingProperties.P_45.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101243`: regular ∧ left CS ∧ strongly π-regular ⟹ right continuous

**Statement.**  A von Neumann regular, left CS, strongly π-regular ring is right continuous.  The
planned row had *left continuous* as hypothesis.  Left CS is weaker, and the two agree for regular
rings.

**Proof.**  Goodearl, *Von Neumann Regular Rings* (Pitman 1979), 13.17 splits `R = A × C` along a
central idempotent (`SPRRegularSI.exists_split_abelian`).  `A` is abelian regular, i.e. strongly
regular, and `C` is regular and left self-injective (Goodearl 13.18).
* `A` is left CS and left nonsingular, hence Baer (`DartLean.P_7_of_P_110_left_of_P_73_left`), and strongly regular rings
  are right FI-injective (`T_100414`).  So `A` is right continuous (`T_100842`).
* `C` is strongly π-regular as a corner, so it is right self-injective by `T_101245`.  A right
  self-injective regular ring is right continuous.
* Continuity passes to finite products (`MP_5_P_92`).

No single published source states this.  The ingredients are Goodearl 13.17 and Hirano–Park's
structure theorem for self-injective strongly π-regular rings (Faith, *Rings and Things*, 8.4F).
-/

variable {R : Type u} [Ring R]

/-- **T_101243** (matching `T_101243/LOG.yaml`, side codes `0:14 ∧ 2:110 ∧ 0:45 ⟹ 3:92`):
*von Neumann regular ∧ left CS ∧ strongly π-regular ⟹ right continuous.* -/
@[dart_ring_theorem]
theorem T_101243 : P_14 R ∧ P_110.left R ∧ P_45 R → P_92.right R := by
  rintro ⟨h14, h110, h45⟩
  have hcs := isCSRing_of_P_110 h110
  obtain ⟨u, hu, huc, h12, hinjC⟩ := SPRRegularSI.exists_split_abelian h14 hcs
  have hc : ∀ x : R, u * x = x * u := fun x => ((Semigroup.mem_center_iff.mp huc) x).symm
  refine SPRRegularSI.right_of_central_corners MP_5_P_92 hu huc ?_ ?_
  · have hcsA : IsCSRing hu.Corner := Corner.isCSRing_of_central hu hc hcs
    have h7 : P_7 hu.Corner := DartLean.P_7_of_P_110_left_of_P_73_left (P_110_of_isCSRing hcsA)
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular h12.1)
    exact (T_100842 ⟨h7, (T_100414 h12).2⟩).1
  · have hregC := Corner.isVonNeumannRegular hu.one_sub h14
    obtain ⟨h80, -, -⟩ := T_101245 ⟨hregC, hinjC, MP_7_P_45 hu.one_sub h45⟩
    exact ⟨isCSRing_of_injective h80, isC2Ring_of_isVonNeumannRegular (P_14.symmetric hregC)⟩

/-- The mirror of `T_101243`. -/
theorem T_101243_mirror : P_14 R ∧ P_110.right R ∧ P_45 R → P_92.left R :=
  fun ⟨h14, h110, h45⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101243 (R := Rᵐᵒᵖ) ⟨P_14.symmetric h14, h110, P_45.symmetric h45⟩)

end DartLean
