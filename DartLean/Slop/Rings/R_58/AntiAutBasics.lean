module

public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace DartLean

/-! # Anti-automorphisms of `ℚ`-algebras: basic transport facts

For a ring `R` with a `ℚ`-algebra structure and a ring isomorphism `σ : R ≃+* Rᵐᵒᵖ`, write
`s x := unop (σ x)`, an anti-automorphism of `R`.  Then

* `s` fixes `algebraMap ℚ R q` (two ring homomorphisms out of `ℚ` agree), so it is `ℚ`-linear;
* `s (aeval x p) = aeval (s x) p` for every `p : ℚ[X]`;
* `s` reverses products, preserves commutation, and maps units to units (`R_58.sU`, an
  anti-homomorphism `Rˣ → Rˣ`).

Used in the proof that `R_58` has no anti-automorphism (`not_P_162_R_58`). -/

namespace R_58

variable {R : Type*} [Ring R] (σ : R ≃+* Rᵐᵒᵖ)

/-- The anti-automorphism underlying `σ`. -/
def s (x : R) : R := MulOpposite.unop (σ x)

/-- Its inverse. -/
def sInv (y : R) : R := σ.symm (MulOpposite.op y)

@[simp] theorem s_sInv (y : R) : s σ (sInv σ y) = y := by simp [s, sInv]

@[simp] theorem sInv_s (x : R) : sInv σ (s σ x) = x := by simp [s, sInv]

theorem s_injective : Function.Injective (s σ) := fun x y h => by
  rw [← sInv_s σ x, h, sInv_s]

theorem s_mul (x y : R) : s σ (x * y) = s σ y * s σ x := by simp [s]

theorem s_add (x y : R) : s σ (x + y) = s σ x + s σ y := by simp [s]

theorem s_sub (x y : R) : s σ (x - y) = s σ x - s σ y := by simp [s]

@[simp] theorem s_one : s σ 1 = 1 := by simp [s]

@[simp] theorem s_zero : s σ 0 = 0 := by simp [s]

theorem s_pow (x : R) (n : ℕ) : s σ (x ^ n) = s σ x ^ n := by simp [s]

theorem sInv_mul (x y : R) : sInv σ (x * y) = sInv σ y * sInv σ x := by
  apply s_injective σ
  rw [s_mul, s_sInv, s_sInv, s_sInv]

section Algebra

variable [Algebra ℚ R]

/-- `s` fixes the scalars `ℚ`. -/
@[simp] theorem s_algebraMap (q : ℚ) : s σ (algebraMap ℚ R q) = algebraMap ℚ R q := by
  have h : (σ : R →+* Rᵐᵒᵖ).comp (algebraMap ℚ R) =
      (algebraMap ℚ R).toOpposite fun x _ => Algebra.commutes x _ :=
    RingHom.ext_rat _ _
  exact congrArg (fun f : ℚ →+* Rᵐᵒᵖ => MulOpposite.unop (f q)) h

theorem s_aeval (x : R) (p : Polynomial ℚ) :
    s σ (Polynomial.aeval x p) = Polynomial.aeval (s σ x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, s_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, s_mul, s_pow, s_algebraMap,
      Algebra.commutes]

end Algebra

theorem commute_s_iff {x y : R} : Commute (s σ x) (s σ y) ↔ Commute x y := by
  constructor
  · intro h
    apply s_injective σ
    rw [s_mul, s_mul]
    exact h.symm.eq
  · intro h
    change s σ x * s σ y = s σ y * s σ x
    rw [← s_mul, ← s_mul, h.eq]

theorem isIdempotentElem_s {e : R} (he : IsIdempotentElem e) : IsIdempotentElem (s σ e) := by
  change s σ e * s σ e = s σ e
  rw [← s_mul, he.eq]

/-- `s` on units: an anti-homomorphism `Rˣ → Rˣ`. -/
def sU (u : Rˣ) : Rˣ where
  val := s σ u
  inv := s σ ↑u⁻¹
  val_inv := by rw [← s_mul, Units.inv_mul, s_one]
  inv_val := by rw [← s_mul, Units.mul_inv, s_one]

@[simp] theorem val_sU (u : Rˣ) : (sU σ u : R) = s σ u := rfl

theorem sU_mul (u v : Rˣ) : sU σ (u * v) = sU σ v * sU σ u := Units.ext (s_mul σ _ _)

@[simp] theorem sU_one : sU σ 1 = 1 := Units.ext (s_one σ)

/-- `sInv` maps units to units. -/
theorem isUnit_sInv {y : R} (h : IsUnit y) : IsUnit (sInv σ y) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨⟨sInv σ u, sInv σ ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← sInv_mul, Units.inv_mul]; simp [sInv]
  · rw [← sInv_mul, Units.mul_inv]; simp [sInv]

end R_58

end DartLean
