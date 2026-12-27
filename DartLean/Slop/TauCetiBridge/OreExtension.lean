module

public import DartLean.Slop.OreExtension.OrePolyDegree
public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.Algebra.OreExtension.Division
public import TauCeti.Algebra.OreExtension.PrincipalIdeal
public import TauCeti.Algebra.OreExtension.Opposite
public import TauCeti.Algebra.OreExtension.OreSet
public import TauCeti.Algebra.OreExtension.SkewPolynomial
public import TauCeti.Algebra.OreExtension.Derivation
public import Mathlib.RingTheory.PrincipalIdealDomain
public import DartLean.Slop.OreExtension.DiffPolyLift

@[expose] public section

universe u

namespace DartLean

namespace OreDerivation

/-- A `σ`-derivation of a ring is a skew derivation in TauCeti's sense over `ℤ`. -/
def toSigmaDerivation {k : Type u} [Ring k] {σ : k →+* k} (δ : OreDerivation k σ) :
    TauCeti.SigmaDerivation σ.toIntAlgHom where
  toLinearMap := AddMonoidHom.toIntLinearMap δ.toAddMonoidHom
  leibniz' a b := by
    change δ (a * b) = σ a * δ b + δ a * b
    exact δ.leibniz a b
  map_one' := by
    change δ 1 = 0
    exact δ.map_one

@[simp] theorem toSigmaDerivation_apply {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) (a : k) : δ.toSigmaDerivation a = δ a := rfl

end OreDerivation

namespace OrePoly

/-- The ring homomorphism `k[t; σ, δ] → k[X; σ, δ]` (TauCeti's model) fixing constants and `t`. -/
noncomputable def toOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) :
    OrePoly δ →+* TauCeti.OreExtension σ.toIntAlgHom δ.toSigmaDerivation :=
  OrePoly.lift δ (TauCeti.OreExtension.CRingHom (σ := σ.toIntAlgHom)
      (δ := δ.toSigmaDerivation))
    (TauCeti.OreExtension.X (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation))
    (fun a => by
      simpa only [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.coe_CRingHom,
        RingHom.toIntAlgHom_apply, OreDerivation.toSigmaDerivation_apply] using
        (TauCeti.OreExtension.X_mul_C (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation) a))

/-- The ring homomorphism `k[X; σ, δ] → k[t; σ, δ]` fixing constants and the variable. -/
noncomputable def ofOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) :
    TauCeti.OreExtension σ.toIntAlgHom δ.toSigmaDerivation →+* OrePoly δ :=
  TauCeti.OreExtension.lift (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation)
    (OrePoly.C δ) (OrePoly.X δ) (fun a => by
      simpa only [RingHom.toIntAlgHom_apply, OreDerivation.toSigmaDerivation_apply] using
        OrePoly.X_mul_C δ a)

theorem ofOreExtension_comp_toOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) :
    (ofOreExtension δ).comp (toOreExtension δ) = RingHom.id (OrePoly δ) := by
  refine OrePoly.ringHom_ext δ (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.id_apply, toOreExtension, OrePoly.lift_C,
      TauCeti.OreExtension.CRingHom_eq_C, ofOreExtension, TauCeti.OreExtension.lift_C]
  · rw [RingHom.comp_apply, RingHom.id_apply, toOreExtension, OrePoly.lift_X,
      ofOreExtension, TauCeti.OreExtension.lift_X]

theorem toOreExtension_comp_ofOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) :
    (toOreExtension δ).comp (ofOreExtension δ) =
      RingHom.id (TauCeti.OreExtension σ.toIntAlgHom δ.toSigmaDerivation) := by
  refine TauCeti.OreExtension.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.id_apply, ofOreExtension, TauCeti.OreExtension.lift_C,
      toOreExtension, OrePoly.lift_C, TauCeti.OreExtension.CRingHom_eq_C]
  · rw [RingHom.comp_apply, RingHom.id_apply, ofOreExtension, TauCeti.OreExtension.lift_X,
      toOreExtension, OrePoly.lift_X]

/-- **`k[t; σ, δ]` is TauCeti's Ore extension**: the identity on the coefficient sequences. -/
noncomputable def equivOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) :
    OrePoly δ ≃+* TauCeti.OreExtension σ.toIntAlgHom δ.toSigmaDerivation where
  toFun := toOreExtension δ
  invFun := ofOreExtension δ
  left_inv p := RingHom.congr_fun (ofOreExtension_comp_toOreExtension δ) p
  right_inv p := RingHom.congr_fun (toOreExtension_comp_ofOreExtension δ) p
  map_mul' := map_mul (toOreExtension δ)
  map_add' := map_add (toOreExtension δ)

@[simp] theorem equivOreExtension_C {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) (a : k) :
    equivOreExtension δ (C δ a) =
      TauCeti.OreExtension.C (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation) a := by
  simp [equivOreExtension, toOreExtension]

@[simp] theorem equivOreExtension_X {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) :
    equivOreExtension δ (X δ) =
      TauCeti.OreExtension.X (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation) := by
  simp [equivOreExtension, toOreExtension]

@[simp] theorem equivOreExtension_symm_C {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) (a : k) :
    (equivOreExtension δ).symm
      (TauCeti.OreExtension.C (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation) a) = C δ a := by
  rw [RingEquiv.symm_apply_eq, equivOreExtension_C]

@[simp] theorem equivOreExtension_symm_X {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) :
    (equivOreExtension δ).symm
      (TauCeti.OreExtension.X (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation)) = X δ := by
  rw [RingEquiv.symm_apply_eq, equivOreExtension_X]

@[simp] theorem coeff_equivOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) (p : OrePoly δ) (n : ℕ) :
    TauCeti.OreExtension.coeff (equivOreExtension δ p) n = OrePoly.coeff δ p n := by
  induction p using OrePoly.induction_linear with
  | zero => simp [equivOreExtension]
  | add p q hp hq => simp [hp, hq]
  | mono n a =>
      conv_lhs => rw [OrePoly.monomial_eq δ n a]
      rw [map_mul, map_pow, equivOreExtension_C, equivOreExtension_X,
        TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
      simp

@[simp] theorem coeff_equivOreExtension_symm {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ)
    (p : TauCeti.OreExtension σ.toIntAlgHom δ.toSigmaDerivation) (n : ℕ) :
    OrePoly.coeff δ ((equivOreExtension δ).symm p) n = TauCeti.OreExtension.coeff p n := by
  rw [← coeff_equivOreExtension δ ((equivOreExtension δ).symm p) n,
    RingEquiv.apply_symm_apply]

@[simp] theorem natDegree_equivOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) (p : OrePoly δ) :
    (equivOreExtension δ p).natDegree = OrePoly.natDegree δ p := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.OreExtension.natDegree_le_iff]
    intro i hi
    rw [coeff_equivOreExtension]
    exact OrePoly.coeff_eq_zero_of_natDegree_lt δ hi
  · rw [OrePoly.natDegree_le_iff]
    intro i hi
    rw [← coeff_equivOreExtension]
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hi

@[simp] theorem natDegree_equivOreExtension_symm {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ)
    (p : TauCeti.OreExtension σ.toIntAlgHom δ.toSigmaDerivation) :
    OrePoly.natDegree δ ((equivOreExtension δ).symm p) = p.natDegree := by
  rw [← natDegree_equivOreExtension δ ((equivOreExtension δ).symm p),
    RingEquiv.apply_symm_apply]

@[simp] theorem leadingCoeff_equivOreExtension {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ) (p : OrePoly δ) :
    (equivOreExtension δ p).leadingCoeff = OrePoly.leadingCoeff δ p := by
  rw [TauCeti.OreExtension.leadingCoeff_def, OrePoly.leadingCoeff,
    natDegree_equivOreExtension, coeff_equivOreExtension]

@[simp] theorem leadingCoeff_equivOreExtension_symm {k : Type u} [Ring k] {σ : k →+* k}
    (δ : OreDerivation k σ)
    (p : TauCeti.OreExtension σ.toIntAlgHom δ.toSigmaDerivation) :
    OrePoly.leadingCoeff δ ((equivOreExtension δ).symm p) = p.leadingCoeff := by
  rw [← leadingCoeff_equivOreExtension δ ((equivOreExtension δ).symm p),
    RingEquiv.apply_symm_apply]

end OrePoly

namespace SkewPolynomial

/-- **Mathlib's `SkewPolynomial R` is TauCeti's Ore extension** for the twist induced by the
`Multiplicative ℕ`-action and zero skew derivation. -/
noncomputable def equivOreExtension (R : Type u) [Ring R]
    [MulSemiringAction (Multiplicative ℕ) R] :
    SkewPolynomial R ≃+*
      TauCeti.OreExtension ((SkewPolynomial.φ : R →+* R).toIntAlgHom)
        (0 : TauCeti.SigmaDerivation (SkewPolynomial.φ : R →+* R).toIntAlgHom) :=
  (TauCeti.OreExtension.skewPolynomialEquiv
    (σ := (SkewPolynomial.φ : R →+* R).toIntAlgHom)
    (fun a => by
      rw [← SkewPolynomial.φ_iterate_apply (n := 1)]
      rfl)).symm

variable {R : Type u} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

@[simp] theorem coeff_equivOreExtension (p : SkewPolynomial R) (n : ℕ) :
    TauCeti.OreExtension.coeff (equivOreExtension R p) n = SkewPolynomial.coeff p n := by
  rw [equivOreExtension, TauCeti.OreExtension.coeff_skewPolynomialEquiv_symm]

@[simp] theorem coeff_equivOreExtension_symm
    (p : TauCeti.OreExtension ((SkewPolynomial.φ : R →+* R).toIntAlgHom)
      (0 : TauCeti.SigmaDerivation (SkewPolynomial.φ : R →+* R).toIntAlgHom)) (n : ℕ) :
    SkewPolynomial.coeff ((equivOreExtension R).symm p) n =
      TauCeti.OreExtension.coeff p n := by
  rw [equivOreExtension, RingEquiv.symm_symm,
    TauCeti.OreExtension.coeff_skewPolynomialEquiv]

end SkewPolynomial

namespace RingDerivation

/-- A derivation of a commutative ring, as a Mathlib `ℤ`-derivation. -/
noncomputable def toDerivation {k : Type u} [CommRing k] (d : RingDerivation k) :
    Derivation ℤ k k :=
  Derivation.mk' d.toAddMonoidHom.toIntLinearMap fun a b => by
    change d (a * b) = a • d b + b • d a
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (d a), add_comm]

@[simp] theorem toDerivation_apply {k : Type u} [CommRing k] (d : RingDerivation k) (a : k) :
    d.toDerivation a = d a := rfl

end RingDerivation

namespace DiffPoly

variable {k : Type u} [CommRing k] (d : RingDerivation k)

/-- The ring homomorphism `k[x; d] → Derivation.OperatorRing d` fixing coefficients and `x`. -/
noncomputable def toOperatorRing :
    DiffPoly d →+* (d.toDerivation).OperatorRing :=
  DiffPoly.lift (d := d)
    (TauCeti.OreExtension.CRingHom (σ := AlgHom.id ℤ k)
      (δ := (d.toDerivation).toSigmaDerivation))
    (TauCeti.OreExtension.X (σ := AlgHom.id ℤ k)
      (δ := (d.toDerivation).toSigmaDerivation))
    (fun a => by
      simpa only [RingDerivation.toDerivation_apply, Derivation.toSigmaDerivation_apply,
        AlgHom.id_apply, TauCeti.OreExtension.CRingHom_eq_C,
        TauCeti.OreExtension.coe_CRingHom] using
        (TauCeti.OreExtension.X_mul_C (σ := AlgHom.id ℤ k)
          (δ := (d.toDerivation).toSigmaDerivation) a))

/-- The ring homomorphism `Derivation.OperatorRing d → k[x; d]` fixing coefficients and `x`. -/
noncomputable def ofOperatorRing :
    (d.toDerivation).OperatorRing →+* DiffPoly d :=
  TauCeti.OreExtension.lift (σ := AlgHom.id ℤ k)
    (δ := (d.toDerivation).toSigmaDerivation)
    (DiffPoly.C d) (DiffPoly.X d) (fun a => by
      simpa only [RingDerivation.toDerivation_apply, Derivation.toSigmaDerivation_apply,
        AlgHom.id_apply] using DiffPoly.X_mul_C d a)

theorem ofOperatorRing_comp_toOperatorRing :
    (ofOperatorRing d).comp (toOperatorRing d) = RingHom.id (DiffPoly d) := by
  refine DiffPoly.ringHom_ext (d := d) (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.id_apply, toOperatorRing, DiffPoly.lift_C,
      TauCeti.OreExtension.CRingHom_eq_C, ofOperatorRing, TauCeti.OreExtension.lift_C]
  · rw [RingHom.comp_apply, RingHom.id_apply, toOperatorRing, DiffPoly.lift_X,
      ofOperatorRing, TauCeti.OreExtension.lift_X]

theorem toOperatorRing_comp_ofOperatorRing :
    (toOperatorRing d).comp (ofOperatorRing d) =
      RingHom.id (d.toDerivation).OperatorRing := by
  refine TauCeti.OreExtension.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.id_apply, ofOperatorRing, TauCeti.OreExtension.lift_C,
      toOperatorRing, DiffPoly.lift_C, TauCeti.OreExtension.CRingHom_eq_C]
  · rw [RingHom.comp_apply, RingHom.id_apply, ofOperatorRing, TauCeti.OreExtension.lift_X,
      toOperatorRing, DiffPoly.lift_X]

/-- **`k[x; d]` is the commutative differential operator ring of `d`** when `k` is commutative. -/
noncomputable def equivOperatorRing :
    DiffPoly d ≃+* (d.toDerivation).OperatorRing where
  toFun := toOperatorRing d
  invFun := ofOperatorRing d
  left_inv p := RingHom.congr_fun (ofOperatorRing_comp_toOperatorRing d) p
  right_inv p := RingHom.congr_fun (toOperatorRing_comp_ofOperatorRing d) p
  map_mul' := map_mul (toOperatorRing d)
  map_add' := map_add (toOperatorRing d)

@[simp] theorem equivOperatorRing_C (a : k) :
    equivOperatorRing d (DiffPoly.C d a) =
      TauCeti.OreExtension.C (σ := AlgHom.id ℤ k)
        (δ := (d.toDerivation).toSigmaDerivation) a := by
  change toOperatorRing d (DiffPoly.C d a) =
    TauCeti.OreExtension.C (σ := AlgHom.id ℤ k)
      (δ := (d.toDerivation).toSigmaDerivation) a
  unfold toOperatorRing
  rw [DiffPoly.lift_C, TauCeti.OreExtension.CRingHom_eq_C]

@[simp] theorem equivOperatorRing_X :
    equivOperatorRing d (DiffPoly.X d) =
      TauCeti.OreExtension.X (σ := AlgHom.id ℤ k)
        (δ := (d.toDerivation).toSigmaDerivation) := by
  change toOperatorRing d (DiffPoly.X d) =
    TauCeti.OreExtension.X (σ := AlgHom.id ℤ k)
      (δ := (d.toDerivation).toSigmaDerivation)
  unfold toOperatorRing
  rw [DiffPoly.lift_X]

end DiffPoly

end DartLean
