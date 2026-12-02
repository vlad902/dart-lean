module

public import DartLean.Slop.QuasiFrobenius.BezoutCogeneratorSplitPairs
public import DartLean.Slop.RingTheorems.T_100808
public import DartLean.Slop.RingTheorems.T_593

@[expose] public section

/-! # Directly finite Bézout cogenerators are pseudo-Frobenius

Direct finiteness kills the properly infinite factor of the Jacobson quotient.
The remaining semisimple quotient makes the ring semilocal. A semilocal
cogenerator is pseudo-Frobenius. No published source for this implication
was found.
-/

namespace DartLean

open BezoutCogenerator

universe u

variable {R : Type u} [Ring R]

/-- Direct finiteness descends to the Jacobson quotient. -/
private theorem dedekindFinite_jacobson_quotient [IsDedekindFiniteMonoid R] :
    IsDedekindFiniteMonoid (R ⧸ Ring.jacobson R) := by
  refine ⟨fun {a b} hab => ?_⟩
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change π x * π y = 1 at hab
  change π y * π x = 1
  have huv : π (x * y) = 1 := by rw [map_mul, hab]
  obtain ⟨U, hU⟩ := isUnit_of_isUnit_quotient_jacobson R (huv ▸ isUnit_one)
  have hUbar : π (U : R) = 1 := hU ▸ huv
  have hUinv : π (↑U⁻¹ : R) = 1 := by
    have h := congrArg π U.inv_mul
    rwa [map_mul, hUbar, mul_one, map_one] at h
  have hxy : ((↑U⁻¹ : R) * x) * y = 1 := by
    rw [mul_assoc, ← hU, U.inv_mul]
  have hyx := congrArg π (IsDedekindFiniteMonoid.mul_eq_one_symm hxy)
  simpa only [map_mul, map_one, hUinv, one_mul] using hyx

/-- A directly finite left Bézout left cogenerator is left PF. -/
theorem T_101814_left : P_67.left R ∧ P_102.{u}.left R ∧ P_41 R → P_78.left R := by
  rintro ⟨hB, hcog, hdf⟩
  let : IsBezout R := hB
  let : IsDedekindFiniteMonoid R := hdf
  let : IsDedekindFiniteMonoid (R ⧸ Ring.jacobson R) := dedekindFinite_jacobson_quotient
  obtain ⟨B, C, _, _, ⟨e⟩, hB, ⟨a, b, c, d, hab, hcd, had, hcb⟩⟩ :=
    jacobson_decomposition hcog
  have : IsDedekindFiniteMonoid (B × C) :=
    (MulEquivClass.isDedekindFiniteMonoid_iff e).mp inferInstance
  have hba : b * a = 1 := by
    have h : ((1, a) : B × C) * (1, b) = 1 := Prod.ext (one_mul 1) hab
    exact congrArg Prod.snd (IsDedekindFiniteMonoid.mul_eq_one_symm h)
  have hd0 : d = 0 := by
    calc
      d = (b * a) * d := by rw [hba, one_mul]
      _ = 0 := by rw [mul_assoc, had, mul_zero]
  have hC : Subsingleton C := subsingleton_of_zero_eq_one (by simpa only [hd0, mul_zero] using hcd)
  let eB : B × C ≃+* B :=
    RingEquiv.ofBijective (RingHom.fst B C)
      ⟨fun x y h => Prod.ext h (Subsingleton.elim _ _), fun x => ⟨(x, 0), rfl⟩⟩
  have : IsSemisimpleRing B := hB
  have : IsArtinianRing B := inferInstance
  have h24 : P_24 R := (e.trans eB).symm.isArtinianRing
  exact T_100808.mp ⟨T_593 h24, hcog⟩

/-- A directly finite right Bézout right cogenerator is right PF. -/
@[dart_ring_theorem]
theorem T_101814 : P_67.right R ∧ P_102.{u}.right R ∧ P_41 R → P_78.right R :=
  fun ⟨hB, hcog, hdf⟩ => T_101814_left (R := Rᵐᵒᵖ) ⟨hB, hcog, P_41.symmetric hdf⟩

end DartLean
