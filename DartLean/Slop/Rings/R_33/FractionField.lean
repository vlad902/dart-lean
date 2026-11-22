module

public import DartLean.Slop.Rings.R_33.Def
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace DartLean

/-! # The fraction field of the algebraic integers is the field of algebraic numbers

`R_33 = integralClosure ℤ ℂ`.  Its fraction field is `𝔸 = algebraicClosure ℚ ℂ`, the field of
algebraic numbers, because `R_33` **is** the integral closure of `ℤ` in `𝔸`
(`IsIntegralClosure R_33 ℤ A33`) and `𝔸` is algebraic over `ℤ`
(`IsIntegralClosure.isFractionRing_of_algebraic`).

Two consequences, both needed for `PROP_000138` (N-2):

* `R_33` is **integrally closed** (`IsIntegrallyClosed R_33`) — an element of `𝔸` integral over
  `R_33` is integral over `ℤ` by transitivity, hence lies in `R_33`;
* `FractionRing R_33` is **algebraically closed** — `𝔸` is (Mathlib's
  `algebraicClosure.isAlgClosure`), and `IsAlgClosed` transports along the canonical ring
  equivalence `FractionRing R_33 ≃ 𝔸`.
-/

/-- `𝔸`, the field of algebraic numbers, as the algebraic closure of `ℚ` inside `ℂ`. -/
abbrev A33 : Type := ↥(algebraicClosure ℚ ℂ)

/-- An algebraic integer is an algebraic number. -/
theorem R_33_isIntegral_rat (r : R_33) : IsIntegral ℚ (r : ℂ) :=
  IsIntegral.tower_top (A := ℚ) r.property

/-- The inclusion `R_33 ↪ 𝔸`. -/
def R_33_toA33 : R_33 →+* A33 where
  toFun r := ⟨(r : ℂ), R_33_isIntegral_rat r⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem R_33_toA33_coe (r : R_33) : ((R_33_toA33 r : A33) : ℂ) = (r : ℂ) := rfl

instance : Algebra R_33 A33 := R_33_toA33.toAlgebra

@[simp] theorem algebraMap_R_33_A33_coe (r : R_33) :
    ((algebraMap R_33 A33 r : A33) : ℂ) = (r : ℂ) := rfl

instance : IsScalarTower ℤ R_33 A33 :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)

theorem R_33_toA33_injective : Function.Injective (algebraMap R_33 A33) := by
  intro a b hab
  have h : ((a : ℂ)) = (b : ℂ) := congrArg (fun z : A33 => (z : ℂ)) hab
  exact Subtype.ext h

/-- **`R_33` is the integral closure of `ℤ` in `𝔸`.** -/
instance : IsIntegralClosure R_33 ℤ A33 where
  algebraMap_injective := R_33_toA33_injective
  isIntegral_iff := by
    intro x
    constructor
    · intro hx
      have hxC : IsIntegral ℤ (x : ℂ) :=
        hx.map ((IntermediateField.val (algebraicClosure ℚ ℂ)).restrictScalars ℤ)
      exact ⟨⟨(x : ℂ), hxC⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      have hyC : IsIntegral ℤ ((algebraMap R_33 A33 y : A33) : ℂ) := by
        rw [algebraMap_R_33_A33_coe]; exact y.property
      exact (isIntegral_algHom_iff
        ((IntermediateField.val (algebraicClosure ℚ ℂ)).restrictScalars ℤ)
        (IntermediateField.val _).injective).mp hyC

instance : Algebra.IsAlgebraic ℤ A33 :=
  (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := A33)).mpr (algebraicClosure.isAlgClosure ℚ ℂ).isAlgebraic

/-- **`𝔸` is the fraction field of the algebraic integers.** -/
instance R_33_isFractionRing : IsFractionRing R_33 A33 :=
  IsIntegralClosure.isFractionRing_of_algebraic ℤ R_33
    (fun x hx => by
      have : ((algebraMap ℤ A33 x : A33) : ℂ) = 0 := by rw [hx]; rfl
      have h2 : ((x : ℂ)) = 0 := by
        rw [← this]
        norm_cast
      exact_mod_cast h2)

/-- **`R_33` is integrally closed.**  An `x ∈ 𝔸` integral over `R_33` is integral over `ℤ`
(`R_33` is integral over `ℤ`), hence lies in `R_33` = the integral closure of `ℤ` in `𝔸`. -/
instance : IsIntegrallyClosed R_33 := by
  rw [isIntegrallyClosed_iff (K := A33)]
  intro x hx
  have hZ : IsIntegral ℤ x := isIntegral_trans _ hx
  exact IsIntegralClosure.isIntegral_iff.mp hZ

instance : IsAlgClosed A33 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

/-- The canonical isomorphism `FractionRing R_33 ≃ 𝔸`. -/
def R_33_fractionRingEquiv : FractionRing R_33 ≃+* A33 :=
  (IsLocalization.algEquiv (nonZeroDivisors R_33) (FractionRing R_33) A33).toRingEquiv

/-- **The fraction field of the algebraic integers is algebraically closed.** -/
instance R_33_fractionRing_isAlgClosed : IsAlgClosed (FractionRing R_33) :=
  IsAlgClosed.of_ringEquiv (k := A33) (FractionRing R_33) R_33_fractionRingEquiv.symm

end DartLean
