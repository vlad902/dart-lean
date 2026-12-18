module

public import DartLean.Slop.CSContinuous.QuasiContinuousVFinite
public import DartLean.Slop.Injectivity.VRingCapturedSupport
public import DartLean.Slop.Injectivity.VRingSameSideSummation
public import DartLean.Slop.RingTheorems.T_100621.VRingSocleDuality
public import DartLean.Slop.RingTheorems.T_233

@[expose] public section

/-! # Right V right quasi-continuous rings are directly finite

The semiprimitive quasi-continuous decomposition gives a factor with central
idempotents and a self-injective factor. The former is directly finite.
The latter inherits the V property and is regular. An infinite summation
argument on a simple module fixed by a decreasing family of tail projections
rules out a proper split embedding of its regular module.
-/

namespace DartLean

/-- The nonzero tail projections of a proper split embedding give a simple module to
which the same-sided summation obstruction applies. -/
private theorem finite_leftV_selfInjective {R : Type*} [Ring R]
    (hV : P_75.left R) (hI : Module.Injective R R) (hreg : IsVonNeumannRegular R) :
    IsDedekindFiniteMonoid R := by
  classical
  constructor
  intro u v huv
  by_contra hvu
  obtain ⟨s⟩ := VRingSameSideTail.exists_tailSystem hreg hI huv hvu
  obtain ⟨L, hL, t, ht, _, hgt⟩ := VRingCapturedSupport.exists_simple_fixed (1 : R) s.g
    (fun n => ⟨s.g n, s.hgne n, one_mul _, fun i hi => (s.hnest i n hi).1⟩)
  let : IsSimpleModule R (R ⧸ (L : Submodule R R)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hL)
  exact VRingSameSideSummation.not_injective_of_tailSystem hreg hI s ht hgt
    (P75.baer_of_simple hV).injective

/-- A right V ring that is right quasi-continuous is directly finite. -/
@[dart_ring_theorem]
theorem T_102246 {R : Type*} [Ring R] : P_75.right R ∧ P_109.right R → P_41 R := by
  rintro ⟨hV, hqc⟩
  apply (P_41.symmetric_iff R).mpr
  have hJ : P_6 Rᵐᵒᵖ := hV Rᵐᵒᵖ
  obtain ⟨e, he, hc, hAb, hSI⟩ := QuasiContinuousVFinite.exists_split hJ hqc
  let c := PIRegularSI.cproj he.one_sub (one_sub_mem_center hc)
  have hc' : Function.Surjective c := fun x => ⟨x.val, PIRegularSI.cproj_corner _ _ x⟩
  have hVC := VRingDual.P_75_left_of_surjective c hc' hV
  have hreg := T_233Aux.T_233_vonNeumannRegular_of_selfInjective_of_jacobson_eq_bot
    hSI (hVC he.one_sub.Corner)
  exact QuasiContinuousVFinite.dedekindFinite_of_central_corners he hc (T_146 hAb)
    (finite_leftV_selfInjective hVC hSI hreg)

end DartLean
