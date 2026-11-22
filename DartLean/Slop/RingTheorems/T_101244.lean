module

public import DartLean.Slop.Injectivity.SPRRegularSelfInjective
public import DartLean.Slop.RingProperties.P_45.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101244`: regular ∧ left CS ∧ strongly π-regular ⟹ V ring on both sides

**Statement.**  A von Neumann regular, left CS, strongly π-regular ring is a left and right V
ring.  The planned row had *left continuous* as hypothesis.  Left CS is weaker, and the two agree
for regular rings.

**Proof.**  Goodearl, *Von Neumann Regular Rings* (Pitman 1979), 13.17 splits `R = A × C` along a
central idempotent (`SPRRegularSI.exists_split_abelian`).  `A` is strongly regular, and `C` is
regular and left self-injective (Goodearl 13.18).
* `A` is a V ring on both sides (`T_379`).
* `C` is strongly π-regular as a corner, so it has a full abelian idempotent `G`
  (`SPRRegularSI.exists_full_abelianIdem`; this is bounded index, Goodearl 7.20).  `C` is Morita
  equivalent to the strongly regular ring `G C G`, which is V on both sides, and the V property
  is Morita invariant (`MP_1_P_75`).
* The V property passes to finite products (`MP_5_P_75`).

No single published source states this.  The ingredients are Goodearl 13.17 and Hirano–Park's
structure theorem for self-injective strongly π-regular rings (Faith, *Rings and Things*, 8.4F).
-/

variable {R : Type u} [Ring R]

/-- **T_101244** (matching `T_101244/LOG.yaml`, side codes `0:14 ∧ 2:110 ∧ 0:45 ⟹ 1:75`):
*von Neumann regular ∧ left CS ∧ strongly π-regular ⟹ V ring on the left and right.* -/
@[dart_ring_theorem]
theorem T_101244 : P_14 R ∧ P_110.left R ∧ P_45 R → P_75.left R ∧ P_75.right R := by
  rintro ⟨h14, h110, h45⟩
  obtain ⟨u, hu, huc, h12, hinjC⟩ :=
    SPRRegularSI.exists_split_abelian h14 (isCSRing_of_P_110 h110)
  have hC := SPRRegularSI.P_75_of_P_80_left (Corner.isVonNeumannRegular hu.one_sub h14) hinjC
    (MP_7_P_45 hu.one_sub h45)
  exact ⟨SPRRegularSI.left_of_central_corners MP_5_P_75 hu huc (T_379 h12).1 hC.1,
    SPRRegularSI.right_of_central_corners MP_5_P_75 hu huc (T_379 h12).2 hC.2⟩

/-- The mirror of `T_101244`. -/
theorem T_101244_mirror : P_14 R ∧ P_110.right R ∧ P_45 R → P_75.left R ∧ P_75.right R :=
  fun ⟨h14, h110, h45⟩ =>
    let h := T_101244 (R := Rᵐᵒᵖ) ⟨P_14.symmetric h14, h110, P_45.symmetric h45⟩
    ⟨(RingProperty.left_iff_right_op R).mpr h.2, h.1⟩

end DartLean
