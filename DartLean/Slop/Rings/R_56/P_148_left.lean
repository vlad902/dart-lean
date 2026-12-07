module

public import DartLean.Slop.Rings.R_56.JacobsonKernel
public import DartLean.Slop.Rings.R_56.ConjugacyPropertyOp
public import DartLean.Slop.PI.ExistentiallyClosedConjugacy
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.Slop.RingTheorems.T_387
public import DartLean.Slop.Socle.VRingSimpleInjective
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.Rings.R_56.RescoTensor
public import DartLean.Slop.Rings.R_56.Basic

@[expose] public section

/-! # `RING_000056` is a left max ring

Mirror of `P_148_right_R_56`.  `Dᵐᵒᵖ` has the conjugacy property (`HasConjugacyProperty.op`), so
Resco's Theorem for `T = Dᵐᵒᵖ ⊗_F F(x)` makes every simple left `Tᵐᵒᵖ ≅ S`-module Baer
(`opTensorEquiv`); `S` is then a left V ring, hence a left max ring (`T_387`), and the
T-nilpotent square-zero ideal `0 ⊕ D` lifts this to `R` (Koifman/Markov reduction).
-/

namespace DartLean

universe u

open MulOpposite TensorProduct

/-- **`RING_000056` is a left max ring** (`PROP_000148`, `has:2`). -/
@[dart_ring_property]
theorem P_148_left_R_56 (prm : R_56.Param.{u}) : P_148.left (R_56 prm) := by
  set e := opTensorEquiv prm.F prm.D
  have hT : ¬ IsSimpleModule (prm.Dᵐᵒᵖ ⊗[prm.F] RatFunc prm.F)ᵐᵒᵖ
      (prm.Dᵐᵒᵖ ⊗[prm.F] RatFunc prm.F)ᵐᵒᵖ := by
    intro hs
    rw [isSimpleModule_self_iff_isUnit] at hs
    apply R_56.not_isSimpleModule_S prm
    rw [isSimpleModule_self_iff_isUnit]
    refine ⟨inferInstance, fun x hx => ?_⟩
    have h0 : e.symm x ≠ 0 := by simpa using hx
    simpa using (hs.2 _ h0).map e
  have hbaer := (R_56.RescoTensor.baer_and_unique.{u, u, u, u, u}
    (isExistentiallyClosed_hasConjugacyProperty prm.existentiallyClosed).op hT).1
  have hV : P_75.left (prm.Dᵐᵒᵖ ⊗[prm.F] RatFunc prm.F)ᵐᵒᵖ := fun M _ _ =>
    sInf_coatoms_eq_bot_of_baer_quotient (fun J hJ =>
      hbaer (_ ⧸ J) (isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ))) M
  have hmaxS : P_148.left (R_56.S prm) := P_148.well_defined e (T_387 hV)
  change P_148.left (TrivSqZeroExt (R_56.S prm) prm.D)
  refine MarkovMaxPI.P_148_left_of_quotient_of_isLeftTNilpotent
    (RingHom.ker (R_56.fstRingHom prm))
    (P_148.well_defined
      (RingHom.quotientKerEquivOfSurjective (R_56.fstRingHom_surjective prm)).symm hmaxS) ?_
  refine isLeftTNilpotent_of_forall_ofFn fun g hg => ?_
  refine ⟨1, ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have h0 : (g 0).fst = 0 := hg 0
  have h1 : (g 1).fst = 0 := hg 1
  ext
  · simp [h0]
  · simp [h0, h1]

end DartLean
