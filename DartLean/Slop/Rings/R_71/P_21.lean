module

public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Rings.R_71.Local
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open MvPolynomial

namespace DartLean

/-- The augmentation `R_71 → 𝔽₂` (evaluation of every variable at `0`). -/
noncomputable def ev_71 : R_71 →+* ZMod 2 :=
  Ideal.Quotient.lift I_71 (eval (fun _ : ℕ => (0 : ZMod 2))) fun _ ha => I_71_le_ker_eval_zero ha

@[simp] theorem ev_71_mk (f : MvPolynomial ℕ (ZMod 2)) :
    ev_71 (Ideal.Quotient.mk I_71 f) = eval (fun _ : ℕ => (0 : ZMod 2)) f := rfl

theorem ev_71_surjective : Function.Surjective ev_71 := fun c =>
  ⟨Ideal.Quotient.mk I_71 (C c), by simp⟩

instance R_71_ker_ev_isMaximal : (RingHom.ker ev_71).IsMaximal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact RingHom.ker_isMaximal_of_surjective _ ev_71_surjective

/-- Every element of `J(R_71)` lifts to a polynomial with zero constant term. -/
theorem R_71_ev_eq_zero_of_mem_jacobson {x : R_71} (hx : x ∈ Ring.jacobson R_71) :
    ev_71 x = 0 :=
  RingHom.mem_ker.mp (Ring.jacobson_le_of_isMaximal (RingHom.ker ev_71) hx)

/-- Any three elements of the augmentation ideal of `R_71` have zero product: `M₇₁³ ⊆ I₇₁`. -/
theorem R_71_mul_mul_eq_zero {x y z : R_71} (hx : ev_71 x = 0) (hy : ev_71 y = 0)
    (hz : ev_71 z = 0) : x * y * z = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_71) x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_71) y
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_71) z
  have hmem : ∀ p : MvPolynomial ℕ (ZMod 2),
      eval (fun _ : ℕ => (0 : ZMod 2)) p = 0 → p ∈ M_71 := by
    intro p hp
    have hcc : constantCoeff p = 0 := by
      rw [← hp]; simp [MvPolynomial.constantCoeff_eq]
    have := sub_constantCoeff_mem_M_71 p
    rwa [hcc, map_zero, sub_zero] at this
  have hprod : f * g * h ∈ I_71 := by
    refine M_71_pow_three_le_I_71 ?_
    have hpow : M_71 ^ 3 = M_71 * M_71 * M_71 := by rw [pow_succ, pow_succ, pow_one]
    rw [hpow]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (hmem f (by simpa using hx))
      (hmem g (by simpa using hy))) (hmem h (by simpa using hz))
  rw [← map_mul, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hprod

/-- **DART's `PROP_000021` (nilpotent radical) for `RING_000071`.**

DART's reason: *"`J(R)³ = {0}`, by construction"*.  `R_71` is local with maximal ideal the
augmentation ideal `(x₁, x₂, …)`, and `M₇₁³ ⊆ I₇₁` (`M_71_pow_three_le_I_71`). -/
@[dart_ring_property]
theorem P_21_R_71 : P_21 R_71 :=
  RadicalShape.P_21_of_mul_mul_eq_zero fun _ hx _ hy _ hz =>
    R_71_mul_mul_eq_zero (R_71_ev_eq_zero_of_mem_jacobson hx)
      (R_71_ev_eq_zero_of_mem_jacobson hy) (R_71_ev_eq_zero_of_mem_jacobson hz)

end DartLean
