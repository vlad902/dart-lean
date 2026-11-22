module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.QuasiFrobenius.PIRPrimaryQF
public import DartLean.Slop.Divisibility.PIRSocleFactor

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101204` — left principal ideal ring ∧ right nonsingular ⟹ right simple-injective

**Proof.**  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123,
Springer 1970, Ch. II Thms 4.1, 4.2) `R ≅ ∏ R ⧸ T i` with primary factors, and right
simple-injectivity is decided on the factors `B` with nonzero right socle, which are left Artinian
(`PIRSocleFactor.P_107_right_of_factors`).  Right nonsingularity passes to a factor
(`PIRPrimaryQF.isLeftNonsingular_of_pi`).  In `B`, if `J ≠ 0` then every `x` with `x J = 0` lies in
`J` (by primeness all local columns are isomorphic, so a column outside `J` would force `J = 0`),
hence `J` is an essential right ideal; a nonzero `w` in the right socle has `w J = 0`, so its right
annihilator is essential and `w` is right singular.  So `J = 0`: `B` is semisimple
(`PIRPrimaryQF.isSemisimpleRing_of_nonsingular`), hence right simple-injective.  In fact the proof
shows more: **every primary factor with nonzero right socle is semisimple.**

Citation: none found (cf. Jategaonkar LNM 123,
Nicholson–Yousif *Quasi-Frobenius Rings*); the rule is this project's assembly.
-/

variable {R : Type u} [Ring R]

/-- **T_101204** (matching `T_101204/LOG.yaml`, side codes `2:66 ∧ 3:73 ⟹ 3:107`): *a left
principal ideal ring that is right nonsingular is right simple-injective.* -/
@[dart_ring_theorem]
theorem T_101204 : P_66.left R ∧ P_73.right R → P_107.right R := by
  rintro ⟨h66, h73⟩
  change IsPrincipalIdealRing R at h66
  refine PIRSocleFactor.P_107_right_of_factors fun ι _ T _ φ i W _ s hs hWp hart h100 => ?_
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  let ψ : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun i => R ⧸ T i)
  have hns : IsLeftNonsingular (R ⧸ T i)ᵐᵒᵖ :=
    PIRPrimaryQF.isLeftNonsingular_of_pi (P_73.well_defined ψ h73) i
  have : IsSemisimpleRing (R ⧸ T i) := PIRPrimaryQF.isSemisimpleRing_of_nonsingular
    (PIRPrimaryQF.setup_of_primary W hs hWp) h100 hns
  have : IsSemisimpleRing (R ⧸ T i)ᵐᵒᵖ := inferInstance
  exact SimpleInjectiveRules.P_107_left_of_isSemisimpleRing

/-- **T_101204, mirror** (side codes `3:66 ∧ 2:73 ⟹ 2:107`): `T_101204` at `Rᵐᵒᵖ`. -/
theorem T_101204_right : P_66.right R ∧ P_73.left R → P_107.left R := fun ⟨h66, h73⟩ ↦
  P_107.well_defined (RingEquiv.opOp R).symm
    (T_101204 (R := Rᵐᵒᵖ) ⟨h66, P_73.well_defined (RingEquiv.opOp R) h73⟩)

end DartLean
