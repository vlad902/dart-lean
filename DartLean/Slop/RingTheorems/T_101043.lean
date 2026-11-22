module

public import DartLean.Slop.Regular.IdempotentCancellation
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingTheorems.T_100278
public import DartLean.Slop.RingTheorems.T_131


@[expose] public section

universe u

namespace DartLean

/-! # `T_101043` — IC ∧ semiregular ∧ nil radical ⟹ co-Hopfian on both sides

**Proof.**  Elementary; no literature source is known (the rule is this project's own).

1. *Core lemma* (`isUnit_of_left_regular_of_isNilpotent`): if `x` is left regular (`y x = 0 ⟹
   y = 0`) and `x² - x` is nilpotent, then `x` is a unit.  In `ℤ[X]`, `X` and `X - 1` are coprime,
   so `p Xᵏ + q (X - 1)ᵏ = 1` for some `p, q`; take `k ≥ 1` with `(x² - x)ᵏ = 0`.  Evaluating at
   `x`, `q(x) (x - 1)ᵏ xᵏ = q(x) (x² - x)ᵏ = 0`, and left regularity of `x` (hence of `xᵏ`) gives
   `q(x) (x - 1)ᵏ = 0`, so `p(x) xᵏ = 1 = xᵏ p(x)` and `x` is a unit.  (No idempotent lifting is required.)
2. *`R ⧸ J(R)` unit regular, `J(R)` nil ⟹ left co-Hopfian*
   (`P_83_left_of_isUnitRegular_quotient_jacobson`): given `x` left regular, write
   `x̄ = x̄ ū x̄` with `ū` a unit of `R ⧸ J`, and lift `ū` to `v ∈ R` (a unit, since units lift
   modulo `J`).  Then `z = x v` is left regular and `z² - z ∈ J` is nilpotent, so `z` and hence
   `x = z v⁻¹` is a unit.
3. *IC ∧ semiregular ⟹ `R ⧸ J` unit regular*: semiregular ⟹ exchange (`T_131`), exchange ∧ IC ⟹
   stable range 1 (Khurana–Lam, `T100278.P_27_of_P_47_of_P_158`), stable range 1 passes to `R ⧸ J`
   (`isStableRange1_of_surjective`), and a von Neumann regular ring of stable range 1 is unit
   regular (Goodearl 4.12, `isUnitRegular_of_isVonNeumannRegular_of_isStableRange1`).
4. The right-hand conclusion is the left one for `Rᵐᵒᵖ`, all three hypotheses being symmetric.

Each hypothesis is needed: without IC, R_101459; without semiregular, `C(Cantor set, ℝ)`;
without nil radical, `ℤ_(p)`.  In the presence of semiregularity, IC can be replaced by stable
range 1 (equivalent for exchange rings), and the proof only uses "`R ⧸ J(R)` unit regular ∧
`J(R)` nil", which no DaRT property names. -/

namespace T101043

variable {R : Type u} [Ring R]

/-- Left regularity of `x` passes to its powers. -/
theorem eq_zero_of_mul_pow_eq_zero {x : R} (hx : ∀ y : R, y * x = 0 → y = 0) :
    ∀ (k : ℕ) (y : R), y * x ^ k = 0 → y = 0
  | 0, y, h => by simpa using h
  | k + 1, y, h => eq_zero_of_mul_pow_eq_zero hx k y (hx _ (by rw [mul_assoc, ← pow_succ, h]))

/-- **Core lemma.**  A left regular element `x` with `x² - x` nilpotent is a unit. -/
theorem isUnit_of_left_regular_of_isNilpotent {x : R} (hx : ∀ y : R, y * x = 0 → y = 0)
    (hn : IsNilpotent (x * x - x)) : IsUnit x := by
  open Polynomial in
  obtain ⟨m, hm⟩ := hn
  set k := m + 1 with hk
  have hk0 : (x * x - x) ^ k = 0 := by rw [hk, pow_succ, hm, zero_mul]
  have hcop : IsCoprime ((X : ℤ[X]) ^ k) ((X - 1) ^ k) :=
    IsCoprime.pow ⟨1, -1, by ring⟩
  obtain ⟨p, q, hpq⟩ := hcop
  have hev := congrArg (aeval x) hpq
  simp only [map_add, map_mul, map_pow, aeval_X, map_one, map_sub] at hev
  have hq : aeval x q * (x - 1) ^ k * x ^ k = 0 := by
    have h1 : aeval x ((X - 1) ^ k * X ^ k : ℤ[X]) = (x * x - x) ^ k := by
      rw [show ((X - 1) ^ k * X ^ k : ℤ[X]) = (X * X - X) ^ k by rw [← mul_pow]; ring]
      simp
    have h2 : aeval x ((X - 1) ^ k * X ^ k : ℤ[X]) = (x - 1) ^ k * x ^ k := by simp
    rw [mul_assoc, ← h2, h1, hk0, mul_zero]
  have hq0 : aeval x q * (x - 1) ^ k = 0 := eq_zero_of_mul_pow_eq_zero hx k _ hq
  rw [hq0, add_zero] at hev
  have hcomm : x ^ k * aeval x p = aeval x p * x ^ k := by
    have := congrArg (aeval x) (mul_comm (X ^ k : ℤ[X]) p)
    simpa using this
  have hu : IsUnit (x ^ k) := ⟨⟨x ^ k, aeval x p, by rw [hcomm, hev], hev⟩, rfl⟩
  exact (isUnit_pow_iff (by omega)).mp hu

/-- Stable range 1 passes along surjective ring homomorphisms. -/
theorem isStableRange1_of_surjective {S : Type*} [Ring S] (h : IsStableRange1 R) (f : R →+* S)
    (hf : Function.Surjective f) : IsStableRange1 S := by
  intro a b x hab
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨x', rfl⟩ := hf x
  have hb : b = f (1 - x' * a') := by rw [map_sub, map_one, map_mul, ← hab]; abel
  obtain ⟨y, hy⟩ := h a' (1 - x' * a') x' (by abel)
  exact ⟨f y, by simpa [hb] using hy.map f⟩

/-- **`R ⧸ J(R)` unit regular ∧ `J(R)` nil ⟹ left co-Hopfian.** -/
theorem P_83_left_of_isUnitRegular_quotient_jacobson
    (hur : IsUnitRegular (R ⧸ Ring.jacobson R)) (hnil : P_22 R) : P_83.left R := by
  intro x hx
  set f := Ideal.Quotient.mk (Ring.jacobson R) with hf
  obtain ⟨u, hu⟩ := hur (f x)
  obtain ⟨v, hv⟩ : ∃ v : R, f v = ↑u := Ideal.Quotient.mk_surjective _
  have hvu : IsUnit v := isUnit_of_isUnit_quotient_jacobson R (by
    change IsUnit (f v)
    rw [hv]; exact u.isUnit)
  obtain ⟨V, rfl⟩ := hvu
  have hz : ∀ y : R, y * (x * V) = 0 → y = 0 := fun y hy =>
    hx y (by simpa [mul_assoc] using congrArg (· * (↑V⁻¹ : R)) hy)
  have hJ : x * V * (x * V) - x * V ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change f (x * ↑V * (x * ↑V) - x * ↑V) = 0
    rw [map_sub, map_mul, map_mul, hv]
    calc f x * ↑u * (f x * ↑u) - f x * ↑u = (f x * ↑u * f x) * ↑u - f x * ↑u := by noncomm_ring
      _ = 0 := by rw [← hu, sub_self]
  have hzu := isUnit_of_left_regular_of_isNilpotent hz (hnil _ hJ)
  simpa using hzu.mul (Units.isUnit V⁻¹)

/-- **IC ∧ semiregular ⟹ `R ⧸ J(R)` unit regular.** -/
theorem isUnitRegular_quotient_jacobson (hic : P_158 R) (hsr : P_50 R) :
    IsUnitRegular (R ⧸ Ring.jacobson R) :=
  isUnitRegular_of_isVonNeumannRegular_of_isStableRange1 hsr.2
    (isStableRange1_of_surjective (T100278.P_27_of_P_47_of_P_158 (T_131 hsr) hic) _
      Ideal.Quotient.mk_surjective)

theorem P_83_left (hic : P_158 R) (hsr : P_50 R) (hnil : P_22 R) : P_83.left R :=
  P_83_left_of_isUnitRegular_quotient_jacobson (isUnitRegular_quotient_jacobson hic hsr) hnil

end T101043

/-- **T_101043**: *IC ∧ semiregular ∧ nil Jacobson radical ⟹ co-Hopfian on the left and on the
right.* -/
@[dart_ring_theorem]
theorem T_101043 {R : Type u} [Ring R] :
    P_158 R ∧ P_50 R ∧ P_22 R → P_83.left R ∧ P_83.right R := by
  rintro ⟨hic, hsr, hnil⟩
  exact ⟨T101043.P_83_left hic hsr hnil,
    T101043.P_83_left (R := Rᵐᵒᵖ) ((SymmetricRingProperty.symmetric_iff R P_158).mp hic)
      ((SymmetricRingProperty.symmetric_iff R P_50).mp hsr)
      ((SymmetricRingProperty.symmetric_iff R P_22).mp hnil)⟩

end DartLean
