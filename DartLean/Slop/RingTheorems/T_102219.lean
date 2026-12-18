module

public import DartLean.Slop.FPF.FPFOreGraph
public import DartLean.Slop.Localization.OreStructureTheorems

@[expose] public section

/-! # Bilateral FPF rings are Ore on both sides

A trace calculation in the right injective hull shows that a finite family of Ore equations
has a left ideal of multipliers that contains a unit at every simple quotient of either hull.
Central selectors patch these units, and corrections in the two kernels give a multiplier
that is invertible in both hulls. The two hulls detect the two sides of regularity.
-/

namespace DartLean

open BilateralFPF

universe u

variable {R : Type u} [Ring R]

/-- Finitely many left Ore equations in a bilateral FPF ring have a common regular multiplier. -/
theorem T_102219_common (hl : P_79.left R) (hr : P_79.right R) {J : Type*} [Finite J]
    (a s : J → R) (hs : ∀ j, s j ∈ nonZeroDivisors R) :
    ∃ c ∈ nonZeroDivisors R, ∀ j, ∃ b : R, c * a j = b * s j := by
  obtain ⟨L, hL⟩ := exists_leftHull hl
  obtain ⟨H, hH⟩ := exists_rightHull hr
  have hunit (K : OreHull R) (hu : ∀ j, IsUnit (K.hom (s j)))
      (I : TwoSidedIdeal K.B) (hI : IsCoatom I) :
      ∃ c ∈ oreColon a s, IsUnit (K.stalk I c) := by
    let : IsSimpleRing I.ringCon.Quotient :=
      TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
    let : IsSemisimpleRing I.ringCon.Quotient := K.semisimple I hI
    simpa only [zero_add] using exists_unit_add (K.stalk I) (K.stalk_clears I)
      (oreColon a s) (oreColon_annihilator hr (K.stalk I) (K.stalk_clears I) a s hs
        (fun j => (hu j).map I.ringCon.mk')) 0
  obtain ⟨c, hc, hcH, hcL⟩ := H.patch_bilateral L (oreColon a s)
    (hunit H fun j => (hH _).mpr (mem_nonZeroDivisors_iff.mp (hs j)).1)
    (hunit L fun j => (hL _).mpr (mem_nonZeroDivisors_iff.mp (hs j)).2)
  exact ⟨c, mem_nonZeroDivisors_iff.mpr ⟨(hH _).mp hcH, (hL _).mp hcL⟩, hc⟩

@[dart_ring_theorem]
theorem T_102219 : P_79.left R ∧ P_79.right R → P_94.left R := by
  rintro ⟨hl, hr⟩
  apply PIROre.P_94_left_of_forall_exists
  intro a s hs
  obtain ⟨c, hc, heq⟩ := T_102219_common hl hr (fun _ : Unit => a) (fun _ => s) (fun _ => hs)
  exact ⟨c, hc, heq ()⟩

/-- The opposite-ring form gives the right Ore condition. -/
theorem T_102219_right : P_79.left R ∧ P_79.right R → P_94.right R :=
  fun ⟨hl, hr⟩ => T_102219 (R := Rᵐᵒᵖ) ⟨hr, P_79.well_defined (RingEquiv.opOp R) hl⟩

end DartLean
