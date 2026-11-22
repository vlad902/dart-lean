module

public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.Polynomial.MvPolynomialIntImage
public import DartLean.Slop.Rings.R_55.P_generated
public import DartLean.Slop.Triangular.CenterTwoLocal
public import DartLean.Slop.Framework.FiniteTypeRefutation
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_198.Def
public import DartLean.Slop.Radicals.JacobsonBotProperties
public import DartLean.Slop.RingTheorems.T_96

@[expose] public section

/-! # Hand-written refutations for `P_26` (lift/rad) -/

namespace DartLean

/-- `PROP_000026` (lift/rad) does not pass to quotients (`METAPROP_000004`). Witness:
`ℤ[X_a : a ∈ R_55] ↠ R_55` (`imageOf_mvPolynomial_int`); the polynomial ring has `J = 0`
(`MvPolynomial.jacobson_eq_bot_of_isDomain`), so lifts idempotents trivially, while the
semilocal `R_55 = ℤ_S` (`S = ℤ ∖ ((2) ∪ (3))`) does not (`not_P_26_R_55`). -/
@[dart_metaproperty]
theorem not_MP_4_P_26.{u} : ¬ MP_4.{u} P_26 :=
  (imageOf_mvPolynomial_int R_55).not_MP_4
    (P_26.ulift_iff.mpr (P_26_of_jacobson_eq_bot MvPolynomial.jacobson_eq_bot_of_isDomain))
    (fun h => not_P_26_R_55 (P_26.ulift_iff.mp h))

/-- DaRT-unrecorded: `PROP_000026` (lift/rad) does not pass to the centre (`METAPROP_000010`).
`R = [[ℤ_(2), ℚ], [0, ℤ_(3)]]` is semiperfect (`CenterTwoLocal.P_25_R`), and its centre
`ℤ_(2) ∩ ℤ_(3)` is a domain with two maximal ideals, so the idempotent `3 ≡ (1, 0)` of
`Z/J(Z) ≅ 𝔽₂ × 𝔽₃` does not lift (`CenterTwoLocal.not_P_26_Zc`). First, J. Algebra 381 (2013) §6. -/
@[dart_metaproperty]
theorem not_MP_10_P_26.{u} : ¬ MP_10.{u} P_26 :=
  CenterTwoLocal.not_MP_10_of_R (P_26.ulift_iff.mpr CenterTwoLocal.P_26_R)
    (fun h => CenterTwoLocal.not_P_26_Zc (P_26.ulift_iff.mp h))

/-- `PROP_000026` does not satisfy `METAPROP_000015` (finite-type commutative algebras) —
Rule I: the commutative `¬MP_4` witness `imageOf_mvPolynomial_int R_55`
(`ℤ[X_a : a ∈ R_55] ↠ R_55`) is a finite-type algebra (`ImageOf.not_MP_15`). -/
@[dart_metaproperty]
theorem not_MP_15_P_26.{u} : ¬ MP_15.{u} P_26 :=
  (imageOf_mvPolynomial_int R_55).not_MP_15
    (P_26.ulift_iff.mpr (P_26_of_jacobson_eq_bot MvPolynomial.jacobson_eq_bot_of_isDomain))
    (fun h => not_P_26_R_55 (P_26.ulift_iff.mp h))

/-! ### `MP_11` (locality) is **FALSE** for `P_26` -/

/-- **`MP_11` is FALSE for `P_26` (lift/rad).**  DART-unrecorded.  Every local ring is
semiperfect (`T_96`), hence lift/rad (`T_103`), so the `MP_11` hypothesis holds for every
commutative ring; but `R_55 = ℤ_{(2)} ∩ ℤ_{(3)}` is not lift/rad (`not_P_26_R_55`: its radical
quotient is `𝔽₂ × 𝔽₃` while it is a domain).  See `not_MP_11_of_forall_isLocalRing`. -/
@[dart_metaproperty]
theorem not_MP_11_P_26.{u} : ¬ MP_11.{u} P_26 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_55)
    (fun A _ _ => (T_103.mp (T_96 (inferInstance : IsLocalRing A))).1)
    (fun h => not_P_26_R_55 (P_26.ulift_iff.mp h))

/-! ### `MP_13` (adic completion) is **FALSE** for `P_26` -/

/-- Lift/rad descends along a surjection of commutative rings whose kernel lies in the
radical: `A ⧸ J(A) ≃+* B ⧸ J(B)` (`AdicCompletionEngines.quotJacobsonEquivOfSurjective`), and
the image of an idempotent lift is an idempotent lift. -/
theorem P_26_of_surjective_of_ker_le_jacobson {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson A)
    (hA : P_26.left A) : P_26.left B := by
  intro y hy
  set φ := AdicCompletionEngines.quotJacobsonEquivOfSurjective f hf hker
  obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := hf y0
  have hx : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson A) x) := by
    have := hy.map φ.symm
    rwa [← AdicCompletionEngines.quotJacobsonEquivOfSurjective_mk f hf hker,
      RingEquiv.symm_apply_apply] at this
  obtain ⟨e, he, hex⟩ := hA _ hx
  refine ⟨f e, he.map f, ?_⟩
  rw [← AdicCompletionEngines.quotJacobsonEquivOfSurjective_mk f hf hker, hex]
  rfl

/-- **`MP_13` is FALSE for `P_26` (lift/rad).**  DART-unrecorded.  Let `A = R_55 = ℤ_{(2)} ∩
ℤ_{(3)}` (a domain that is not lift/rad, `not_P_26_R_55`) and `R = A[X]`: `J(A[X]) = 0`
(`jacobson_polynomial_eq_bot`), so `R` is lift/rad trivially.  The `(X)`-adic completion `R̂`
(which is `A⟦X⟧`) surjects onto `R ⧸ (X) ≅ A` with kernel inside `J(R̂)`
(`AdicCompletionEngines.ker_le_jacobson`), and lift/rad descends along such maps
(`P_26_of_surjective_of_ker_le_jacobson`), so `R̂` is not lift/rad. -/
@[dart_metaproperty]
theorem not_MP_13_P_26.{u} : ¬ MP_13.{u} P_26 := by
  intro h
  let A := ULift.{u} R_55
  have : IsDomain A := P_8.ulift_iff.mpr P_8_R_55
  have hR : P_26.left (Polynomial A) := P_26_of_jacobson_eq_bot (jacobson_polynomial_eq_bot A)
  have hI : Ideal.span {(Polynomial.X : Polynomial A)} ≠ ⊤ := fun h' =>
    Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.mp h')
  have hC := h _ hI hR
  have hQ := P_26_of_surjective_of_ker_le_jacobson _ (AdicCompletion.evalOneₐ_surjective _)
    (AdicCompletionEngines.ker_le_jacobson _) hC
  have e : Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A)} ≃+* A :=
    (Ideal.quotEquivOfEq (by simp)).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : A)).toRingEquiv
  exact not_P_26_R_55 (P_26.ulift_iff.mp (P_26.well_defined e hQ))

end DartLean
