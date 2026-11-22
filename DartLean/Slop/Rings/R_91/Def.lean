module

public import DartLean.Slop.Polynomial.MvPolynomialFinTwoPolyEquiv
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import DartLean.Attributes

@[expose] public section

open MvPolynomial
open scoped nonZeroDivisors

namespace DartLean

/-! # DART `RING_000091`: the real circle ring `ℝ[x, y]/(x² + y² − 1)`

The one real input is that `x² + y² − 1` is **prime** in `ℝ[x, y]`. Transporting along
`mvPolyFinTwoEquiv` (`ℝ[x, y] ≃ (ℝ[y])[x]`) turns it into `x² + (y² − 1)`, which is Eisenstein
at the prime `(y − 1)` of `ℝ[y]`: the constant term `y² − 1 = (y − 1)(y + 1)` lies in `(y − 1)`
but not in `(y − 1)²`, and the polynomial is monic. Eisenstein plus Gauss (`(ℝ[y])[x]` is a
UFD) gives primality. -/

/-- `x² + y² − 1 ∈ ℝ[x, y]`, the defining equation of the unit circle. -/
noncomputable def f_91 : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 - 1

/-- `y² − 1 ∈ ℝ[y]`, the constant term of `g_91` as a polynomial in `x`. -/
noncomputable def c_91 : Polynomial ℝ := Polynomial.X ^ 2 - 1

/-- The same polynomial read in `(ℝ[y])[x]`: `x² + (y² − 1)`. -/
noncomputable def g_91 : Polynomial (Polynomial ℝ) := Polynomial.X ^ 2 + Polynomial.C c_91

theorem mvPolyFinTwoEquiv_f_91 : mvPolyFinTwoEquiv ℝ f_91 = g_91 := by
  rw [f_91, g_91, c_91, map_sub, map_add, map_pow, map_pow, map_one, mvPolyFinTwoEquiv_X_zero,
    mvPolyFinTwoEquiv_X_one, map_sub, map_pow, Polynomial.C_1]
  ring

/-- The prime `(y − 1) ⊆ ℝ[y]` at which `g_91` is Eisenstein. -/
noncomputable def q_91 : Ideal (Polynomial ℝ) := Ideal.span {Polynomial.X - Polynomial.C (1 : ℝ)}

instance q_91_isPrime : q_91.IsPrime := by
  rw [q_91, Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero 1)]
  exact Polynomial.prime_X_sub_C 1

theorem g_91_monic : g_91.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)

theorem g_91_natDegree : g_91.natDegree = 2 := Polynomial.natDegree_X_pow_add_C

theorem g_91_coeff_zero : g_91.coeff 0 = c_91 := by
  simp [g_91, Polynomial.coeff_X_pow]

theorem g_91_coeff_one : g_91.coeff 1 = 0 := by
  simp [g_91, Polynomial.coeff_X_pow]

theorem g_91_isEisensteinAt : g_91.IsEisensteinAt q_91 where
  leading := by
    rw [g_91_monic.leadingCoeff, q_91, Ideal.mem_span_singleton]
    intro h
    have hu := isUnit_of_dvd_one h
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_X_sub_C] at hu
    simp at hu
  mem {n} hn := by
    rw [g_91_natDegree] at hn
    interval_cases n
    · rw [g_91_coeff_zero, q_91, Ideal.mem_span_singleton]
      exact ⟨Polynomial.X + Polynomial.C 1, by rw [c_91]; simp only [Polynomial.C_1]; ring⟩
    · rw [g_91_coeff_one]
      exact Submodule.zero_mem _
  notMem := by
    rw [g_91_coeff_zero, q_91, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h : (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X + Polynomial.C 1)
        = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 * c := by
      rw [← hc, c_91]; simp only [Polynomial.C_1]; ring
    have h2 : (Polynomial.X + Polynomial.C (1 : ℝ)) = (Polynomial.X - Polynomial.C 1) * c :=
      mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) (by rw [h]; ring)
    have h3 := congrArg (Polynomial.eval (1 : ℝ)) h2
    simp at h3

theorem g_91_irreducible : Irreducible g_91 :=
  g_91_isEisensteinAt.irreducible q_91_isPrime g_91_monic.isPrimitive
    (by rw [g_91_natDegree]; norm_num)

theorem g_91_prime : Prime g_91 :=
  (UniqueFactorizationMonoid.irreducible_iff_prime).mp g_91_irreducible

theorem f_91_prime : Prime f_91 :=
  (MulEquiv.prime_iff (mvPolyFinTwoEquiv ℝ)).mp (by rw [mvPolyFinTwoEquiv_f_91]; exact g_91_prime)

theorem f_91_ne_zero : f_91 ≠ 0 := f_91_prime.ne_zero

/-- The defining ideal `(x² + y² − 1) ⊆ ℝ[x, y]`. -/
noncomputable def I_91 : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {f_91}

instance I_91_isPrime : I_91.IsPrime :=
  (Ideal.span_singleton_prime f_91_ne_zero).mpr f_91_prime

/-- DART `RING_000091`, the coordinate ring `ℝ[x, y]/(x² + y² − 1)` of the real circle
("ring of trigonometric functions"). -/
@[implicit_reducible]
noncomputable def R_91 := MvPolynomial (Fin 2) ℝ ⧸ I_91

noncomputable instance : CommRing R_91 := by unfold R_91; infer_instance

theorem isDomain_quotient_I_91 : IsDomain (MvPolynomial (Fin 2) ℝ ⧸ I_91) :=
  Ideal.Quotient.isDomain I_91

instance R_91_isDomain : IsDomain R_91 := isDomain_quotient_I_91

instance : Nontrivial R_91 := R_91_isDomain.toNontrivial

/-- The residue map `ℝ[x, y] → R_91`. -/
noncomputable def π_91 : MvPolynomial (Fin 2) ℝ →+* R_91 := Ideal.Quotient.mk I_91

theorem π_91_surjective : Function.Surjective π_91 := Ideal.Quotient.mk_surjective

/-! ### Evaluation at points of the circle

`(0, 1)` and `(1, 0)` both lie on `x² + y² = 1`, so evaluation at either one descends to
`R_91 → ℝ`. These are the only "computational" handles used below. -/

theorem I_91_le_ker_eval {p : Fin 2 → ℝ} (hp : MvPolynomial.eval p f_91 = 0) :
    I_91 ≤ RingHom.ker (MvPolynomial.eval p) := by
  rw [I_91, Ideal.span_le]
  rintro _ rfl
  simpa [RingHom.mem_ker] using hp

theorem eval_f_91_zero_one : MvPolynomial.eval ![(0 : ℝ), 1] f_91 = 0 := by
  simp [f_91]

theorem eval_f_91_one_zero : MvPolynomial.eval ![(1 : ℝ), 0] f_91 = 0 := by
  simp [f_91]

/-- Evaluation at `(0, 1)`, descended to `R_91`. -/
noncomputable def ev01_91 : R_91 →+* ℝ :=
  Ideal.Quotient.lift I_91 (MvPolynomial.eval ![(0 : ℝ), 1])
    fun _ ha ↦ I_91_le_ker_eval eval_f_91_zero_one ha

/-- Evaluation at `(1, 0)`, descended to `R_91`. -/
noncomputable def ev10_91 : R_91 →+* ℝ :=
  Ideal.Quotient.lift I_91 (MvPolynomial.eval ![(1 : ℝ), 0])
    fun _ ha ↦ I_91_le_ker_eval eval_f_91_one_zero ha

@[simp]
theorem ev01_91_π (p : MvPolynomial (Fin 2) ℝ) :
    ev01_91 (π_91 p) = MvPolynomial.eval ![(0 : ℝ), 1] p := rfl

@[simp]
theorem ev10_91_π (p : MvPolynomial (Fin 2) ℝ) :
    ev10_91 (π_91 p) = MvPolynomial.eval ![(1 : ℝ), 0] p := rfl

/-! ### `R_91` is not a field

The class of `x − 1` is nonzero (it does not vanish at `(0, 1)`) but is not a unit (it does
vanish at `(1, 0)`). -/

theorem R_91_not_isField : ¬ IsField R_91 := by
  rintro ⟨-, -, h⟩
  set u : R_91 := π_91 (X 0 - 1) with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have := congrArg ev01_91 h0
    rw [hu, ev01_91_π] at this
    simp at this
  obtain ⟨b, hb⟩ := h hu0
  have := congrArg ev10_91 hb
  rw [map_mul, hu, ev10_91_π] at this
  simp at this

/-! ### Krull dimension `1` -/

theorem ringKrullDim_mvPolynomial_fin_two_real :
    ringKrullDim (MvPolynomial (Fin 2) ℝ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-! ### Subsets DART records -/

/-! ### Cardinality -/

/-- The constants inject into `R_91`: evaluation at `(0, 1)` retracts them. -/
theorem π_91_C_injective : Function.Injective (fun r : ℝ ↦ π_91 (C r)) := by
  intro a b hab
  have hev := congrArg ev01_91 hab
  simpa using hev

theorem R_91_not_countable : ¬ Countable R_91 := by
  intro h
  have : Countable R_91 := h
  exact Uncountable.not_countable (α := ℝ) π_91_C_injective.countable

attribute [dart_ring] R_91

end DartLean
