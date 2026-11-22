module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_4.Def
public import DartLean.Slop.Rings.R_5.Def
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

namespace DartLean

namespace RR_10

/-- The quaternion `i`, as an element of `ℍ[ℝ] = R_5`. -/
noncomputable def qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

theorem qI_sq : qI * qI = -1 := by
  ext <;> simp [qI, QuaternionAlgebra.mk_mul_mk]

/-- The embedding `ℂ ↪ ℍ[ℝ]`, `a + bi ↦ a + bI`, from the universal property `Complex.lift`. -/
noncomputable def emb : ℂ →+* R_5 := (Complex.lift ⟨qI, qI_sq⟩ : ℂ →ₐ[ℝ] Quaternion ℝ).toRingHom

end RR_10

/-- `RINGRELATION_000010`: `RING_000004` (ℂ) `SUBRING_OF` `RING_000005` (ℍ). `RR_10.emb` is
injective since `ℂ` is a division ring. -/
@[dart_ring_rel]
theorem RR_10 : SubringOf R_4 R_5 :=
  ⟨RR_10.emb, RingHom.injective _⟩

end DartLean
