module

public import DartLean.Slop.RingProperties.P_84.Meta
public import Mathlib.RingTheory.PowerSeries.Basic
public import DartLean.Slop.Rings.R_110.Def
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist

@[expose] public section

/-! # Duo polynomial / power series rings force square-zero elements to be central

If `R[X]` or `R⟦X⟧` is (left) duo (`P_84`, in the elementwise form `P_84_iff`:
`∀ x r, ∃ s, x * r = s * x`), then every `a ∈ R` with `a² = 0` is central.  Apply duo to
`x = a + X`, `r = b` (constant) and compare coefficients of `(a + X)·b = s·(a + X)`:

  `ab = s₀a`,  `b = s₁a + s₀`,  `0 = s_{n+1}a + sₙ` for `n ≥ 1`.

The tail recursion gives `sₙ = s_{n+2}a² = 0` for `n ≥ 1`, whence `s₀ = b` and `ab = ba`.

Witness (`MP_12`, `MP_14` of `P_84`): `(Dual k)ᵐᵒᵖ ≅ R_110 = k[x; σ]/(x²)` is left duo
(`SkewSquareZero.op_dual_duo`), and `x = opair 0 1` is square-zero but does not commute with
`opair c 0` for any `c` with `σ c ≠ c` (such `c` exists since `σ` is not onto). -/

namespace DartLean

universe u

/-- The coefficient recursion shared by `R[X]` and `R⟦X⟧`. -/
theorem commute_of_coeff_recursion {R : Type*} [Ring R] {a b : R} (ha : a * a = 0)
    (s : ℕ → R) (h0 : a * b = s 0 * a) (h1 : b = s 1 * a + s 0)
    (hn : ∀ n, 1 ≤ n → 0 = s (n + 1) * a + s n) : a * b = b * a := by
  have hs : ∀ n, 1 ≤ n → s n = 0 := by
    intro n hn1
    have e1 : s n = -(s (n + 1) * a) := by
      have := hn n hn1; rw [eq_comm, add_comm, add_eq_zero_iff_eq_neg] at this; exact this
    have e2 : s (n + 1) = -(s (n + 2) * a) := by
      have := hn (n + 1) (by omega); rw [eq_comm, add_comm, add_eq_zero_iff_eq_neg] at this
      exact this
    rw [e1, e2, neg_mul, neg_neg, mul_assoc, ha, mul_zero]
  rw [hs 1 le_rfl, zero_mul, zero_add] at h1
  rw [h0, h1]

/-- **`R⟦X⟧` duo ⟹ square-zero elements of `R` are central.** -/
theorem commute_of_sq_eq_zero_of_P_84_powerSeries {R : Type*} [Ring R]
    (h : P_84.left (PowerSeries R)) {a : R} (ha : a * a = 0) (b : R) : a * b = b * a := by
  obtain ⟨s, hs⟩ := (P_84_iff _).mp h (PowerSeries.C a + PowerSeries.X) (PowerSeries.C b)
  have hc : ∀ n, PowerSeries.coeff n ((PowerSeries.C a + PowerSeries.X) * PowerSeries.C b)
      = PowerSeries.coeff n (s * (PowerSeries.C a + PowerSeries.X)) := fun n => by rw [hs]
  refine commute_of_coeff_recursion ha (fun n => PowerSeries.coeff n s) ?_ ?_ ?_
  · have := hc 0
    simpa [mul_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_C] using this
  · have := hc 1
    simpa [mul_add, add_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_C, PowerSeries.coeff_X,
      PowerSeries.coeff_succ_mul_X] using this
  · intro n hn
    have := hc (n + 1)
    have hn0 : n + 1 ≠ 1 := by omega
    have hn1 : n ≠ 0 := by omega
    simpa [mul_add, add_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_C, PowerSeries.coeff_X,
      PowerSeries.coeff_succ_mul_X, hn0, hn1] using this

/-- **`R[X]` duo ⟹ square-zero elements of `R` are central.** -/
theorem commute_of_sq_eq_zero_of_P_84_polynomial {R : Type*} [Ring R]
    (h : P_84.left (Polynomial R)) {a : R} (ha : a * a = 0) (b : R) : a * b = b * a := by
  obtain ⟨s, hs⟩ := (P_84_iff _).mp h (Polynomial.C a + Polynomial.X) (Polynomial.C b)
  have hc : ∀ n, ((Polynomial.C a + Polynomial.X) * Polynomial.C b).coeff n
      = (s * (Polynomial.C a + Polynomial.X)).coeff n := fun n => by rw [hs]
  refine commute_of_coeff_recursion ha (fun n => s.coeff n) ?_ ?_ ?_
  · have := hc 0
    simpa [mul_add, add_mul, Polynomial.coeff_mul_C, Polynomial.coeff_C] using this
  · have := hc 1
    simpa [mul_add, add_mul, Polynomial.coeff_mul_C, Polynomial.coeff_C, Polynomial.coeff_X]
      using this
  · intro n hn
    have := hc (n + 1)
    have hn0 : n + 1 ≠ 1 := by omega
    have hn1 : n ≠ 0 := by omega
    simpa [mul_add, add_mul, Polynomial.coeff_mul_C, Polynomial.coeff_C, Polynomial.coeff_X,
      hn0, hn1] using this

namespace SkewSquareZero

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-- In the left duo ring `(Dual k)ᵐᵒᵖ ≅ k[x; φ]/(x²)`, `x = opair 0 1` is square-zero, and is
not central once `φ` is not onto. -/
theorem exists_sq_zero_not_commute_op_dual
    (hφ : ¬ Function.Surjective ⇑(SkewPolynomial.φ : k →+* k)) :
    ∃ a b : (Dual k)ᵐᵒᵖ, a * a = 0 ∧ a * b ≠ b * a := by
  obtain ⟨v, hv⟩ := exists_not_mem_range hφ
  refine ⟨opair 0 1, opair v 0, ?_, ?_⟩
  · rw [opair_mul]; simp
  · rw [opair_mul, opair_mul]
    intro h
    have := congrArg (fun z => (TrivSqZeroExt.snd z.unop).val) h
    exact hv v (by simpa using this)

end SkewSquareZero

/-- The witness ring `(Dual k)ᵐᵒᵖ` for `k` the coefficient field of an `R_110` parameter:
it is left duo but has a non-central square-zero element. -/
theorem exists_P_84_sq_zero_not_commute :
    ∃ (R : Type u) (_ : Ring R), P_84.left R ∧ ∃ a b : R, a * a = 0 ∧ a * b ≠ b * a := by
  let prm : R_110.Param.{u} := R_110.Param.nonempty.some
  refine ⟨(SkewSquareZero.Dual (R_110A prm))ᵐᵒᵖ, inferInstance, SkewSquareZero.op_dual_duo, ?_⟩
  refine SkewSquareZero.exists_sq_zero_not_commute_op_dual ?_
  refine SkewSquareZero.not_surjective_of_not_finiteDimensional ?_
  rw [phi_powersMulSemiringAction]
  exact prm.infinite_index

end DartLean
