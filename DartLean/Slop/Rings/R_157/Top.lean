module

public import DartLean.Slop.Rings.R_157.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

namespace R_157

/-! # `RING_000157 = 𝔽₂[S₄]`: the nontrivial idempotent, and the augmentation

`S₄` is not a `2`-group, and that is the whole content of both `PROP_000023 = false` (local) and
`PROP_000029 = false` (top simple) for this ring.  Concretely, `σ = (0 1 2)` has order `3`, and
`3` is invertible mod `2`, so `e = 1 + σ + σ²` is an idempotent of `𝔽₂[S₄]` other than `0` and
`1`.  A local ring has no such idempotent, and — via the augmentation `𝔽₂[S₄] ↠ 𝔽₂` onto a
*division ring* — "not local" upgrades to "not top simple". -/

/-- The `3`-cycle `(0 1 2) ∈ S₄`. -/
def σ3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem σ3_pow_three : σ3 ^ 3 = 1 := by decide

theorem σ3_ne_one : σ3 ≠ 1 := by decide

theorem σ3_sq_ne_σ3 : σ3 * σ3 ≠ σ3 := by decide

theorem one_ne_σ3 : (1 : Equiv.Perm (Fin 4)) ≠ σ3 := fun h => σ3_ne_one h.symm

/-- `2 = 0` in `𝔽₂[S₄]`. -/
theorem two_eq_zero : (2 : R_157) = 0 := by
  have h : ((2 : ℕ) : R_157) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) R_157) 2, show ((2 : ℕ) : ZMod 2) = 0 by decide,
      map_zero]
  simpa using h

/-- The group element `σ = (0 1 2)` inside `𝔽₂[S₄]`. -/
noncomputable def s3 : R_157 := MonoidAlgebra.single σ3 1

theorem s3_pow_three : s3 ^ 3 = 1 := by
  rw [s3, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  rw [show σ3 * σ3 * σ3 = σ3 ^ 3 by rw [pow_succ, pow_two], σ3_pow_three]
  simp only [mul_one]
  exact MonoidAlgebra.one_def.symm

/-- **The nontrivial idempotent** `e = 1 + σ + σ²` of `𝔽₂[S₄]`. -/
noncomputable def e3 : R_157 := 1 + s3 + s3 ^ 2

theorem e3_isIdempotentElem : IsIdempotentElem e3 := by
  have hexp : e3 * e3 = 1 + 2 * s3 + 3 * s3 ^ 2 + 2 * s3 ^ 3 + s3 ^ 3 * s3 := by
    rw [e3]; noncomm_ring
  have h2 : (2 : R_157) = 0 := two_eq_zero
  have h3 : (3 : R_157) = 1 := by
    have : (3 : R_157) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  unfold IsIdempotentElem
  rw [hexp, s3_pow_three, h2, h3, e3]
  noncomm_ring

/-- The coefficient functional at `σ`, as an additive hom. -/
noncomputable def cf3 : R_157 →+ ZMod 2 where
  toFun x := MonoidAlgebra.coeff x σ3
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cf3_single (m : Equiv.Perm (Fin 4)) (r : ZMod 2) :
    cf3 (MonoidAlgebra.single m r) = if m = σ3 then r else 0 := by
  change (Finsupp.single m r) σ3 = if m = σ3 then r else 0
  rw [Finsupp.single_apply]
  by_cases h : m = σ3
  · subst h; simp
  · simp [h, Ne.symm h]

theorem s3_sq_eq : s3 ^ 2 = MonoidAlgebra.single (σ3 * σ3) 1 := by
  rw [s3, pow_two, MonoidAlgebra.single_mul_single, one_mul]

/-- The coefficient of `σ` distinguishes `e` from both `0` and `1`. -/
theorem cf3_e3 : cf3 e3 = 1 := by
  rw [e3, s3_sq_eq, s3, MonoidAlgebra.one_def, map_add, map_add, cf3_single, cf3_single,
    cf3_single, ite_eq_right σ3_ne_one.symm, ite_eq_left rfl, ite_eq_right σ3_sq_ne_σ3]
  norm_num

theorem e3_ne_zero : e3 ≠ 0 := by
  intro h
  have hc := cf3_e3
  rw [h, map_zero] at hc
  exact zero_ne_one hc

theorem e3_ne_one : e3 ≠ 1 := by
  intro h
  have hc := cf3_e3
  rw [h, MonoidAlgebra.one_def, cf3_single, ite_eq_right σ3_ne_one.symm] at hc
  exact zero_ne_one hc

/-- The augmentation `𝔽₂[S₄] ↠ 𝔽₂`, `σ ↦ 1` for every `σ ∈ S₄`. -/
noncomputable def aug157 : R_157 →+* ZMod 2 :=
  (MonoidAlgebra.lift (ZMod 2) (ZMod 2) (Equiv.Perm (Fin 4)) 1).toRingHom

theorem aug157_surjective : Function.Surjective aug157 := by
  intro c
  refine ⟨algebraMap (ZMod 2) R_157 c, ?_⟩
  exact (MonoidAlgebra.lift (ZMod 2) (ZMod 2) (Equiv.Perm (Fin 4)) 1).commutes c

end R_157

end DartLean
