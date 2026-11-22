module

public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.QuasiFrobenius.PIRPrimaryQF
public import DartLean.Slop.Divisibility.PIRSocleFactor

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101201` — left principal ideal ring ∧ right CS ⟹ right simple-injective

**Proof.**  By Johnson's decomposition (A. V. Jategaonkar, *Left Principal Ideal Rings*, LNM 123,
Springer 1970, Ch. II Thms 4.1, 4.2) `R ≅ ∏ R ⧸ T i` with primary factors, and right
simple-injectivity is decided on the factors `B` with nonzero right socle, which are left Artinian
(`PIRSocleFactor.P_107_right_of_factors`).  Right CS passes to a factor of a product
(`PIRPrimaryQF.isCSRing_of_pi`).  In `B`: local columns `B e` are uniserial and `l(J) ⊆ r(J)`
(`PIRPrimaryQF.jacobson_mul_eq_zero`, from the corner `eBe` with `eJe = (eBe) j`), `r(J) ⊆ l(J)`,
and right CS makes each `e B` uniform (`NY422.exists_mul_eq_right`).  So both Dieudonné conditions
hold and `B` is quasi-Frobenius (`PIRPrimaryQF.P_19_of_isCSRing_op`), hence right
simple-injective.

Citation: none found (cf. Jategaonkar LNM 123,
Nicholson–Yousif *Quasi-Frobenius Rings*); the rule is this project's assembly.
-/

variable {R : Type u} [Ring R]

/-- **T_101201** (matching `T_101201/LOG.yaml`, side codes `2:66 ∧ 3:110 ⟹ 3:107`): *a left
principal ideal ring that is right CS is right simple-injective.* -/
@[dart_ring_theorem]
theorem T_101201 : P_66.left R ∧ P_110.right R → P_107.right R := by
  rintro ⟨h66, h110⟩
  change IsPrincipalIdealRing R at h66
  have hcs : IsCSRing Rᵐᵒᵖ := isCSRing_of_P_110 (R := Rᵐᵒᵖ) h110
  refine PIRSocleFactor.P_107_right_of_factors fun ι _ T _ φ i W _ s hs hWp hart h100 => ?_
  have : IsPrincipalIdealRing (R ⧸ T i) :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  let ψ : Rᵐᵒᵖ ≃+* ∀ i, (R ⧸ T i)ᵐᵒᵖ :=
    (RingEquiv.op φ).trans (RingEquiv.piMulOpposite fun i => R ⧸ T i)
  have hcs' : IsCSRing (R ⧸ T i)ᵐᵒᵖ :=
    PIRPrimaryQF.isCSRing_of_pi (DartLean.isCSRing_of_ringEquiv' ψ hcs) i
  exact PIRPrimaryQF.P_107_right_of_P_19
    (PIRPrimaryQF.P_19_of_isCSRing_op (PIRPrimaryQF.setup_of_primary W hs hWp) hcs')

/-- **T_101201, mirror** (side codes `3:66 ∧ 2:110 ⟹ 2:107`): `T_101201` at `Rᵐᵒᵖ`. -/
theorem T_101201_right : P_66.right R ∧ P_110.left R → P_107.left R := fun ⟨h66, h110⟩ ↦
  P_107.well_defined (RingEquiv.opOp R).symm
    (T_101201 (R := Rᵐᵒᵖ) ⟨h66, P_110.well_defined (RingEquiv.opOp R) h110⟩)

end DartLean
