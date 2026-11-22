module

public import DartLean.Slop.Rings.R_91.Def
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.KrullDimension.Zero

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # DART `RING_000202`: the real 2-sphere ring `ℝ[x, y, z]/(x² + y² + z² − 1)`

The one real input is that `x² + y² + z² − 1` is **prime** in `ℝ[x, y, z]`.  Peeling off the
variable `x` with `MvPolynomial.finSuccEquiv` turns it into `X² + (y² + z² − 1)` in
`(ℝ[y, z])[X]`, which is Eisenstein at the prime `(y² + z² − 1)` of `ℝ[y, z]` — that constant
term is prime there, which is exactly `R_91`'s `f_91_prime` (the *circle* equation, one variable
down).  Eisenstein plus Gauss (`(ℝ[y, z])[X]` is a UFD) gives primality, one dimension up from
the `R_91` argument. -/

/-- `x² + y² + z² − 1 ∈ ℝ[x, y, z]`, the defining equation of the unit 2-sphere. -/
noncomputable def f_202 : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1

/-- The same polynomial read in `(ℝ[y, z])[x]`: `x² + (y² + z² − 1)`. -/
noncomputable def g_202 : Polynomial (MvPolynomial (Fin 2) ℝ) :=
  Polynomial.X ^ 2 + Polynomial.C f_91

theorem finSuccEquiv_f_202 : MvPolynomial.finSuccEquiv ℝ 2 f_202 = g_202 := by
  have h1 : (1 : Fin 3) = Fin.succ (0 : Fin 2) := rfl
  have h2 : (2 : Fin 3) = Fin.succ (1 : Fin 2) := rfl
  rw [f_202, g_202, f_91, map_sub, map_add, map_add, map_pow, map_pow, map_pow, map_one,
    MvPolynomial.finSuccEquiv_X_zero, h1, h2, MvPolynomial.finSuccEquiv_X_succ,
    MvPolynomial.finSuccEquiv_X_succ, map_sub, map_add, map_pow, map_pow, map_one]
  ring

/-- The prime `(y² + z² − 1) ⊆ ℝ[y, z]` at which `g_202` is Eisenstein: the circle equation,
which `R_91` proves prime. -/
noncomputable def q_202 : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {f_91}

instance q_202_isPrime : q_202.IsPrime :=
  (Ideal.span_singleton_prime f_91_ne_zero).mpr f_91_prime

theorem g_202_monic : g_202.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)

theorem g_202_natDegree : g_202.natDegree = 2 := Polynomial.natDegree_X_pow_add_C

theorem g_202_coeff_zero : g_202.coeff 0 = f_91 := by
  simp [g_202, Polynomial.coeff_X_pow]

theorem g_202_coeff_one : g_202.coeff 1 = 0 := by
  simp [g_202, Polynomial.coeff_X_pow]

theorem g_202_isEisensteinAt : g_202.IsEisensteinAt q_202 where
  leading := by
    rw [g_202_monic.leadingCoeff]
    intro h
    exact q_202_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  mem {n} hn := by
    rw [g_202_natDegree] at hn
    interval_cases n
    · rw [g_202_coeff_zero, q_202]
      exact Ideal.mem_span_singleton_self _
    · rw [g_202_coeff_one]
      exact Submodule.zero_mem _
  notMem := by
    rw [g_202_coeff_zero, q_202, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h : f_91 * (1 - f_91 * c) = 0 := by rw [pow_two] at hc; linear_combination hc
    rcases mul_eq_zero.mp h with h0 | h0
    · exact f_91_ne_zero h0
    · exact f_91_prime.not_isUnit (IsUnit.of_mul_eq_one c (by linear_combination -h0))

theorem g_202_irreducible : Irreducible g_202 :=
  g_202_isEisensteinAt.irreducible q_202_isPrime g_202_monic.isPrimitive
    (by rw [g_202_natDegree]; norm_num)

theorem g_202_prime : Prime g_202 :=
  (UniqueFactorizationMonoid.irreducible_iff_prime).mp g_202_irreducible

theorem f_202_prime : Prime f_202 :=
  (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv ℝ 2).toRingEquiv.toMulEquiv).mp
    (by rw [show ((MvPolynomial.finSuccEquiv ℝ 2).toRingEquiv.toMulEquiv f_202) =
      MvPolynomial.finSuccEquiv ℝ 2 f_202 from rfl, finSuccEquiv_f_202]; exact g_202_prime)

theorem f_202_ne_zero : f_202 ≠ 0 := f_202_prime.ne_zero

/-- The defining ideal `(x² + y² + z² − 1) ⊆ ℝ[x, y, z]`. -/
noncomputable def I_202 : Ideal (MvPolynomial (Fin 3) ℝ) := Ideal.span {f_202}

instance I_202_isPrime : I_202.IsPrime :=
  (Ideal.span_singleton_prime f_202_ne_zero).mpr f_202_prime

/-- DART `RING_000202`, the coordinate ring `ℝ[x, y, z]/(x² + y² + z² − 1)` of the real
2-sphere. -/
@[implicit_reducible]
noncomputable def R_202 := MvPolynomial (Fin 3) ℝ ⧸ I_202

noncomputable instance : CommRing R_202 :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) ℝ ⧸ I_202))

instance R_202_isDomain : IsDomain R_202 :=
  inferInstanceAs (IsDomain (MvPolynomial (Fin 3) ℝ ⧸ I_202))

instance : Nontrivial R_202 := R_202_isDomain.toNontrivial

instance R_202_isNoetherianRing : IsNoetherianRing R_202 :=
  inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 3) ℝ ⧸ I_202))

noncomputable instance : Algebra ℝ R_202 :=
  inferInstanceAs (Algebra ℝ (MvPolynomial (Fin 3) ℝ ⧸ I_202))

/-- The residue map `ℝ[x, y, z] → R_202`. -/
noncomputable def π_202 : MvPolynomial (Fin 3) ℝ →+* R_202 := Ideal.Quotient.mk I_202

theorem π_202_surjective : Function.Surjective π_202 := Ideal.Quotient.mk_surjective

instance R_202_finiteType : Algebra.FiniteType ℝ R_202 :=
  inferInstanceAs (Algebra.FiniteType ℝ (MvPolynomial (Fin 3) ℝ ⧸ I_202))

instance R_202_isJacobsonRing : IsJacobsonRing R_202 :=
  inferInstanceAs (IsJacobsonRing (MvPolynomial (Fin 3) ℝ ⧸ I_202))

/-! ### Evaluation at points of the sphere

`(1, 0, 0)` and `(0, 0, 1)` both lie on `x² + y² + z² = 1`, so evaluation at either descends to
`R_202 → ℝ`.  They witness that the class of `x` is nonzero but not a unit. -/

theorem I_202_le_ker_eval {p : Fin 3 → ℝ} (hp : MvPolynomial.eval p f_202 = 0) :
    I_202 ≤ RingHom.ker (MvPolynomial.eval p) := by
  rw [I_202, Ideal.span_le]
  rintro _ rfl
  simpa [RingHom.mem_ker] using hp

theorem eval_f_202_one_zero_zero : MvPolynomial.eval ![(1 : ℝ), 0, 0] f_202 = 0 := by
  simp [f_202]

theorem eval_f_202_zero_zero_one : MvPolynomial.eval ![(0 : ℝ), 0, 1] f_202 = 0 := by
  simp [f_202]

/-- Evaluation at the point `(1, 0, 0)` of the sphere. -/
noncomputable def ev100_202 : R_202 →+* ℝ :=
  Ideal.Quotient.lift I_202 (MvPolynomial.eval ![(1 : ℝ), 0, 0])
    fun _ ha ↦ I_202_le_ker_eval eval_f_202_one_zero_zero ha

/-- Evaluation at the point `(0, 0, 1)` of the sphere. -/
noncomputable def ev001_202 : R_202 →+* ℝ :=
  Ideal.Quotient.lift I_202 (MvPolynomial.eval ![(0 : ℝ), 0, 1])
    fun _ ha ↦ I_202_le_ker_eval eval_f_202_zero_zero_one ha

@[simp]
theorem ev100_202_π (p : MvPolynomial (Fin 3) ℝ) :
    ev100_202 (π_202 p) = MvPolynomial.eval ![(1 : ℝ), 0, 0] p := rfl

@[simp]
theorem ev001_202_π (p : MvPolynomial (Fin 3) ℝ) :
    ev001_202 (π_202 p) = MvPolynomial.eval ![(0 : ℝ), 0, 1] p := rfl

/-- `R_202` is not a field: the class of `x` is nonzero (it is `1` at `(1, 0, 0)`) but not a unit
(it vanishes at `(0, 0, 1)`). -/
theorem R_202_not_isField : ¬ IsField R_202 := by
  rintro ⟨-, -, h⟩
  set u : R_202 := π_202 (X 0) with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have := congrArg ev100_202 h0
    rw [hu, ev100_202_π] at this
    simp at this
  obtain ⟨b, hb⟩ := h hu0
  have := congrArg ev001_202 hb
  rw [map_mul, hu, ev001_202_π] at this
  simp at this

/-! ### Subsets DART records -/

attribute [dart_ring] R_202

end DartLean
