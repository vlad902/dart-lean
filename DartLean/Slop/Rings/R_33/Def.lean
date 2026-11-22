module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import DartLean.Attributes
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

open Cardinal

namespace DartLean

/-- `RING_000033`, "Algebraic integers": the integral closure of `ℤ` in `ℂ`. Mathlib's
`integralClosure R A` is exactly this construction, packaged as a `Subalgebra R A` (hence
automatically a commutative ring). -/
@[implicit_reducible]
def R_33 := integralClosure ℤ ℂ

instance : CommRing R_33 := by unfold R_33; infer_instance

/-- `IsDomain (integralClosure R S)` is a global Mathlib instance whenever `S` is a domain
(a subring of a domain is a domain); `ℂ` is a domain. -/
instance : IsDomain R_33 := by unfold R_33; infer_instance

/-- Every element of `integralClosure R A` is integral over `R` by construction. -/
instance : Algebra.IsIntegral ℤ R_33 := by unfold R_33; infer_instance

/-- The inclusion `R_33 ↪ ℂ` (the `Subalgebra` coercion) is injective, being a subtype
coercion. -/
theorem R_33_val_injective : Function.Injective ((integralClosure ℤ ℂ).val) :=
  fun _ _ h => Subtype.ext h

/-- `algebraMap ℤ R_33` is injective: composed with the (injective) inclusion `R_33 ↪ ℂ` it is
`algebraMap ℤ ℂ`, which is injective since `ℂ` has characteristic zero. -/
theorem R_33_algebraMap_injective : Function.Injective (algebraMap ℤ R_33) := by
  have htower : (algebraMap ℤ ℂ) = ((integralClosure ℤ ℂ).val.toRingHom).comp
      (algebraMap ℤ R_33) := (IsScalarTower.algebraMap_eq ℤ R_33 ℂ)
  have hzc : Function.Injective (algebraMap ℤ ℂ) := by
    have heq : (algebraMap ℤ ℂ : ℤ → ℂ) = Int.cast := by ext n; simp
    rw [heq]; exact Int.cast_injective
  intro a b hab
  apply hzc
  rw [htower]
  simp only [RingHom.comp_apply, hab]

/-- `ℤ` is not a field, and an integral extension of a domain by an injective algebra map is a
field iff the base is: contrapositive gives `R_33` is not a field either (`1/2` is not an
algebraic integer). -/
theorem R_33_not_isField : ¬ IsField R_33 := fun h =>
  Int.not_isField (isField_of_isIntegral_of_isField R_33_algebraMap_injective h)

/-- `ℤ` has Krull dimension `≤ 1` (it's a PID), and `Ring.DimensionLEOne` transfers along the
integral extension `ℤ ⊆ R_33` (`Ring.DimensionLEOne.integralClosure`, a ready-made Mathlib
instance for exactly `integralClosure R A`). -/
instance : Ring.DimensionLEOne R_33 := by unfold R_33; infer_instance

attribute [dart_ring] R_33

end DartLean
