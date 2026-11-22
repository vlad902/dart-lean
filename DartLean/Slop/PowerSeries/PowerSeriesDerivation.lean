module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

/-! # Coefficientwise derivations of power series rings

A derivation `D : A → A` (over `R`) extends to `A⟦X⟧` coefficientwise:
`PowerSeries.mapDerivation D (∑ aₙ Xⁿ) = ∑ D(aₙ) Xⁿ`.  It sends `C a ↦ C (D a)` and `X ↦ 0`. -/

namespace PowerSeries

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- The coefficientwise extension of a derivation `D` of `A` to `A⟦X⟧`. -/
noncomputable def mapDerivation (D : Derivation R A A) : Derivation R A⟦X⟧ A⟦X⟧ :=
  Derivation.mk'
    { toFun := fun f ↦ mk fun n ↦ D (coeff n f)
      map_add' := fun f g ↦ by ext n; simp
      map_smul' := fun r f ↦ by ext n; simp }
    (fun f g ↦ by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, smul_eq_mul, map_add, coeff_mul,
        map_sum, Derivation.leibniz, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      simp)

@[simp]
theorem coeff_mapDerivation (D : Derivation R A A) (f : A⟦X⟧) (n : ℕ) :
    coeff n (mapDerivation D f) = D (coeff n f) := by
  simp [mapDerivation]

@[simp]
theorem mapDerivation_C (D : Derivation R A A) (a : A) : mapDerivation D (C a) = C (D a) := by
  ext n
  rw [coeff_mapDerivation, coeff_C, coeff_C]
  split_ifs <;> simp

@[simp]
theorem mapDerivation_X (D : Derivation R A A) : mapDerivation D (X : A⟦X⟧) = 0 := by
  ext n
  rw [coeff_mapDerivation, coeff_X]
  split_ifs <;> simp

end PowerSeries
