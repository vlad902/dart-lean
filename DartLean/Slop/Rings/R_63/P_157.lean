module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Modules.PruferTwoExtra
public import DartLean.Slop.Idealization.TrivialExtensionBezout
public import DartLean.Slop.Rings.R_63.Def

@[expose] public section

universe u

open _root_.TrivSqZeroExt

namespace DartLean

namespace R_63

open Pru2

/-- `a = (0, e₃)`, with `e₃` of order `8`. -/
noncomputable def a : TrivSqZeroExt ℤ PruferTwo.{u} := inr (PruferTwo.e 3)

/-- `b = (0, 3 e₃)`. -/
noncomputable def b : TrivSqZeroExt ℤ PruferTwo.{u} := inr ((3 : ℤ) • PruferTwo.e 3)

theorem eight_smul : (8 : ℤ) • (PruferTwo.e 3 : PruferTwo.{u}) = 0 :=
  (PruferTwo.smul_e_eq_zero_iff 3 8).mpr ⟨1, by norm_num⟩

theorem inl_mul_a : (inl 3 : TrivSqZeroExt ℤ PruferTwo.{u}) * a = b := by
  rw [a, b, TrivInt.mul_inr, fst_inl]

theorem inl_mul_b : (inl 3 : TrivSqZeroExt ℤ PruferTwo.{u}) * b = a := by
  rw [a, b, TrivInt.mul_inr, fst_inl, smul_smul]
  congr 1
  have h9 : (9 : ℤ) • (PruferTwo.e 3 : PruferTwo.{u}) = (8 : ℤ) • PruferTwo.e 3 + PruferTwo.e 3 := by
    rw [show (9 : ℤ) = 8 + 1 by norm_num, add_smul, one_smul]
  rw [show (3 : ℤ) * 3 = 9 by norm_num, h9, eight_smul, zero_add]

/-- `RING_000063` is not a left UGP ring (`PROP_000157`). -/
theorem not_left : ¬ P_157.left (TrivSqZeroExt ℤ PruferTwo.{u}) := by
  intro h
  have hset : {x : TrivSqZeroExt ℤ PruferTwo.{u} | ∃ r : TrivSqZeroExt ℤ PruferTwo.{u}, x = r * a} =
      {x : TrivSqZeroExt ℤ PruferTwo.{u} | ∃ r : TrivSqZeroExt ℤ PruferTwo.{u}, x = r * b} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * inl 3, by rw [mul_assoc, inl_mul_b]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * inl 3, by rw [mul_assoc, inl_mul_a]⟩
  obtain ⟨u, hu, hab⟩ := h a b hset
  have hfst : IsUnit (fst u) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hu
  have hmul : u * b = inr (fst u • ((3 : ℤ) • PruferTwo.e 3)) := by
    rw [b, TrivInt.mul_inr]
  rw [hmul] at hab
  have h2 := congrArg TrivSqZeroExt.snd hab
  rw [a, snd_inr, snd_inr] at h2
  have h3 : (fst u * 3 - 1) • (PruferTwo.e 3 : PruferTwo.{u}) = 0 := by
    rw [sub_smul, mul_smul, one_smul, ← h2, sub_self]
  have h4 := (PruferTwo.smul_e_eq_zero_iff 3 _).mp h3
  rcases Int.isUnit_iff.mp hfst with h1 | h1 <;> rw [h1] at h4 <;> omega

end R_63

/-- `RING_000063` is not a right UGP ring (`PROP_000157`): it is commutative. -/
@[dart_ring_property]
theorem not_P_157_right_R_63 : ¬ P_157.right R_63.{u} := fun h =>
  R_63.not_left (P_157.well_defined (RingEquiv.toOpposite R_63.{u}).symm h)

end DartLean
