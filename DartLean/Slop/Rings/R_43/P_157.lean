module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_43.Socle

@[expose] public section

open _root_.TrivSqZeroExt

namespace DartLean

namespace R_43

/-- The prime `5`. -/
def five : Nat.Primes := ⟨5, by decide⟩

theorem five_val : ((five : Nat.Primes) : ℕ) = 5 := rfl

/-- `a = (0, e₅)`. -/
noncomputable def a : TrivSqZeroExt ℤ R_43M := inr (R_43M.single five 1)

/-- `b = (0, 2 e₅)`. -/
noncomputable def b : TrivSqZeroExt ℤ R_43M := inr (R_43M.single five 2)

theorem inl_mul_a (n : ℤ) :
    (inl n : TrivSqZeroExt ℤ R_43M) * a = inr (R_43M.single five (n • 1)) := by
  rw [a, TrivInt.mul_inr, fst_inl, R_43.single_zsmul]

theorem inl_mul_b (n : ℤ) :
    (inl n : TrivSqZeroExt ℤ R_43M) * b = inr (R_43M.single five (n • 2)) := by
  rw [b, TrivInt.mul_inr, fst_inl, R_43.single_zsmul]

theorem b_eq : (inl 2 : TrivSqZeroExt ℤ R_43M) * a = b := by
  rw [inl_mul_a, b]
  congr 2

theorem a_eq : (inl 3 : TrivSqZeroExt ℤ R_43M) * b = a := by
  rw [inl_mul_b, a]
  congr 2

end R_43

/-- `RING_000043` is not a left UGP ring (`PROP_000157`): `a = (0, e₅)` and `b = (0, 2 e₅)`
generate the same principal ideal (`b = 2a`, `a = 3b`) but `a = u b` forces the unit `u = (±1, m')`
to satisfy `±2 ≡ 1 (mod 5)`. -/
theorem R_43.not_left : ¬ P_157.left (TrivSqZeroExt ℤ R_43M) := by
  intro h
  have hset : {x : TrivSqZeroExt ℤ R_43M | ∃ r : TrivSqZeroExt ℤ R_43M, x = r * R_43.a} =
      {x : TrivSqZeroExt ℤ R_43M | ∃ r : TrivSqZeroExt ℤ R_43M, x = r * R_43.b} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * inl 3, by rw [mul_assoc, R_43.a_eq]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * inl 2, by rw [mul_assoc, R_43.b_eq]⟩
  obtain ⟨u, hu, hab⟩ := h R_43.a R_43.b hset
  have hfst : IsUnit (fst (u : TrivSqZeroExt ℤ R_43M)) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hu
  have hmul : (u : TrivSqZeroExt ℤ R_43M) * R_43.b
      = inr (R_43M.single R_43.five (fst (u : TrivSqZeroExt ℤ R_43M) • 2)) := by
    rw [R_43.b, TrivInt.mul_inr, R_43.single_zsmul]
  have hab' : (R_43.a : R_43) = _ := hab
  rw [hmul] at hab'
  have h2 := congrArg TrivSqZeroExt.snd hab'
  rw [R_43.a, snd_inr, snd_inr] at h2
  have h3 : R_43M.single R_43.five (1 - fst (u : TrivSqZeroExt ℤ R_43M) • 2) = 0 := by
    have hsub : R_43M.single R_43.five (1 - fst (u : TrivSqZeroExt ℤ R_43M) • 2)
        = R_43M.single R_43.five 1
          - R_43M.single R_43.five (fst (u : TrivSqZeroExt ℤ R_43M) • 2) :=
      map_sub (DirectSum.of (fun p : Nat.Primes => ZMod (p : ℕ)) R_43.five) _ _
    rw [hsub, h2, sub_self]
  rw [R_43M.single_eq_zero_iff] at h3
  rcases Int.isUnit_iff.mp hfst with h1 | h1
  · rw [h1] at h3
    revert h3
    decide
  · rw [h1] at h3
    revert h3
    decide

/-- `RING_000043` is not a right UGP ring (`PROP_000157`): it is commutative, so `R ≅ Rᵐᵒᵖ`. -/
@[dart_ring_property]
theorem not_P_157_right_R_43 : ¬ P_157.right R_43 := fun h =>
  R_43.not_left (P_157.well_defined (RingEquiv.toOpposite R_43).symm h)

end DartLean
