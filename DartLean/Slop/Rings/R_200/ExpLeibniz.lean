module

public import DartLean.Slop.Rings.R_200.Exp
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public noncomputable section

/-! # `RING_000200`: the Leibniz rule for `exp(-Δ)` against Makar-Limanov's product

With `X = ∂/∂q₁`, `Y = ∂/∂p₁` (Euler form, `2m` generators), `Δ = XY` and `T = exp(-Δ)`:

  `T (∑ᵢ 1/i! Xⁱa · Yⁱb) = ∑ⱼ (-1)ʲ/j! · Yʲ(T a) · Xʲ(T b)`      (`expDN_twN`).

In operator language: on `a ⊗ b`, `Δ ∘ μ = μ ∘ (x₀ + x₂)(x₁ + x₃)` where `x₀ = X ⊗ 1`,
`x₁ = Y ⊗ 1`, `x₂ = 1 ⊗ X`, `x₃ = 1 ⊗ Y` commute; so both sides are
`μ ∘ exp(-(x₀x₁ + x₁x₂ + x₂x₃))`.  We encode the commuting operators by the polynomial ring
`MvPolynomial (Fin 4) F` acting through `Ψ m u v : x^e ↦ X^{e₀}Y^{e₁}u · X^{e₂}Y^{e₃}v`, and compare
both sides degree by degree (`hsum_eq_of_fiber`), where the degree-`n` parts are
`Ψ(-(x₀x₁ + x₁x₂ + x₂x₃))ⁿ/n!`.
-/

namespace DartLean.R_200

open HahnSeries Finset SummableFamily MvPolynomial
open scoped Pointwise

variable {F : Type*} [Field F] [CharZero F]

/-- `X = ∂/∂q₁` (Euler form). -/
abbrev Xo (F : Type*) [Field F] (m : ℕ) : Module.End F F⟦Γ⟧ := DN F true (2 * m)
/-- `Y = ∂/∂p₁` (Euler form). -/
abbrev Yo (F : Type*) [Field F] (m : ℕ) : Module.End F F⟦Γ⟧ := DN F false (2 * m)

theorem XY_comm (m : ℕ) : Commute (Xo F m) (Yo F m) := DN_commute true (2 * m)

/-- The monomial operator `x^e ↦ X^{e₀}Y^{e₁}u · X^{e₂}Y^{e₃}v`. -/
def mono (m : ℕ) (u v : F⟦Γ⟧) (e : Fin 4 →₀ ℕ) : F⟦Γ⟧ :=
  (Xo F m ^ e 0) ((Yo F m ^ e 1) u) * (Xo F m ^ e 2) ((Yo F m ^ e 3) v)

/-- `Ψ m u v`: the action of the commuting operators `x₀, …, x₃` on `u ⊗ v`, followed by the
product. -/
def Ψ (m : ℕ) (u v : F⟦Γ⟧) : MvPolynomial (Fin 4) F →ₗ[F] F⟦Γ⟧ :=
  Finsupp.linearCombination F (mono m u v) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv F (S := F) (M := Fin 4 →₀ ℕ)).toLinearMap

omit [CharZero F] in
theorem Ψ_monomial (m : ℕ) (u v : F⟦Γ⟧) (e : Fin 4 →₀ ℕ) (c : F) :
    Ψ m u v (monomial e c) = c • mono m u v e := by
  simp [Ψ, monomial]

omit [CharZero F] in
theorem Ψ_one (m : ℕ) (u v : F⟦Γ⟧) : Ψ m u v 1 = u * v := by
  rw [← C_1, MvPolynomial.C_apply, Ψ_monomial, one_smul]
  simp [mono]

omit [CharZero F] in
theorem Ψ_X_mul_of {m : ℕ} {u v u' v' : F⟦Γ⟧} (i : Fin 4)
    (h : ∀ e, mono m u v (Finsupp.single i 1 + e) = mono m u' v' e) (f : MvPolynomial (Fin 4) F) :
    Ψ m u v (X i * f) = Ψ m u' v' f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [X, monomial_mul_monomial, one_mul, Ψ_monomial, Ψ_monomial, h]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]

theorem single_add_apply (i j : Fin 4) (e : Fin 4 →₀ ℕ) :
    ((Finsupp.single i 1 + e : Fin 4 →₀ ℕ) j) = (if i = j then 1 else 0) + e j := by
  simp [Finsupp.single_apply, eq_comm]

theorem Ψ_X0_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) :
    Ψ m u v (X 0 * f) = Ψ m (Xo F m u) v f :=
  Ψ_X_mul_of 0 (fun e => by
    simp only [mono, single_add_apply]
    simp only [↓reduceIte, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide, zero_add, add_comm 1, pow_succ, mul_apply_eq_comp]
    rw [← mul_apply_eq_comp (Yo F m ^ e 1), ← ((XY_comm m).pow_right (e 1)).eq,
      mul_apply_eq_comp]) f

omit [CharZero F] in
theorem Ψ_X1_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) :
    Ψ m u v (X 1 * f) = Ψ m (Yo F m u) v f :=
  Ψ_X_mul_of 1 (fun e => by
    simp only [mono, single_add_apply]
    simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (1 : Fin 4) ≠ 3 by decide, zero_add, add_comm 1, pow_succ, mul_apply_eq_comp]) f

theorem Ψ_X2_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) :
    Ψ m u v (X 2 * f) = Ψ m u (Xo F m v) f :=
  Ψ_X_mul_of 2 (fun e => by
    simp only [mono, single_add_apply]
    simp only [↓reduceIte, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (2 : Fin 4) ≠ 3 by decide, zero_add, add_comm 1, pow_succ, mul_apply_eq_comp]
    rw [← mul_apply_eq_comp (Yo F m ^ e 3), ← ((XY_comm m).pow_right (e 3)).eq,
      mul_apply_eq_comp]) f

omit [CharZero F] in
theorem Ψ_X3_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) :
    Ψ m u v (X 3 * f) = Ψ m u (Yo F m v) f :=
  Ψ_X_mul_of 3 (fun e => by
    simp only [mono, single_add_apply]
    simp only [↓reduceIte, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, zero_add, add_comm 1, pow_succ, mul_apply_eq_comp]) f

theorem Ψ_X0_pow_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) (i : ℕ) :
    Ψ m u v (X 0 ^ i * f) = Ψ m ((Xo F m ^ i) u) v f := by
  induction i generalizing u with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, Ψ_X0_mul, ih, pow_succ, mul_apply_eq_comp]

omit [CharZero F] in
theorem Ψ_X1_pow_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) (i : ℕ) :
    Ψ m u v (X 1 ^ i * f) = Ψ m ((Yo F m ^ i) u) v f := by
  induction i generalizing u with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, Ψ_X1_mul, ih, pow_succ, mul_apply_eq_comp]

theorem Ψ_X2_pow_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) (i : ℕ) :
    Ψ m u v (X 2 ^ i * f) = Ψ m u ((Xo F m ^ i) v) f := by
  induction i generalizing v with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, Ψ_X2_mul, ih, pow_succ, mul_apply_eq_comp]

omit [CharZero F] in
theorem Ψ_X3_pow_mul (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) (i : ℕ) :
    Ψ m u v (X 3 ^ i * f) = Ψ m u ((Yo F m ^ i) v) f := by
  induction i generalizing v with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, Ψ_X3_mul, ih, pow_succ, mul_apply_eq_comp]

/-- `X ∘ μ = μ ∘ (x₀ + x₂)`. -/
theorem Xo_Ψ (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) :
    Xo F m (Ψ m u v f) = Ψ m u v ((X 0 + X 2) * f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [add_mul, map_add, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul,
      Ψ_monomial, Ψ_monomial, Ψ_monomial, map_smul, ← smul_add]
    congr 1
    simp only [mono, single_add_apply]
    simp only [↓reduceIte, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide, zero_add, add_comm 1,
      pow_succ', mul_apply_eq_comp, DN_mul]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, map_add]

/-- `Y ∘ μ = μ ∘ (x₁ + x₃)`. -/
theorem Yo_Ψ (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) :
    Yo F m (Ψ m u v f) = Ψ m u v ((X 1 + X 3) * f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [add_mul, map_add, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul,
      Ψ_monomial, Ψ_monomial, Ψ_monomial, map_smul, ← smul_add]
    congr 1
    simp only [mono, single_add_apply]
    simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, zero_add, add_comm 1,
      pow_succ', mul_apply_eq_comp, DN_mul]
    rw [← mul_apply_eq_comp (Yo F m) (Xo F m ^ e 0), ← ((XY_comm m).pow_left (e 0)).eq,
      ← mul_apply_eq_comp (Yo F m) (Xo F m ^ e 2), ← ((XY_comm m).pow_left (e 2)).eq]
    rfl
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, map_add]

/-- The polynomial of `Δ` acting on a product. -/
def Qpoly (F : Type*) [Field F] : MvPolynomial (Fin 4) F := (X 0 + X 2) * (X 1 + X 3)

theorem Dl_pow_Ψ (m : ℕ) (u v : F⟦Γ⟧) (f : MvPolynomial (Fin 4) F) (k : ℕ) :
    (Dl F m ^ k) (Ψ m u v f) = Ψ m u v (Qpoly F ^ k * f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Dl, mul_apply_eq_comp, Yo_Ψ, Xo_Ψ, Qpoly,
      pow_succ']
    ring_nf

/-! ### The polynomial identities -/

theorem polyL (n : ℕ) :
    ∑ p ∈ antidiagonal n, MvPolynomial.C ((-1 : F) ^ p.1 * (p.1.factorial : F)⁻¹ *
        (p.2.factorial : F)⁻¹) * (Qpoly F ^ p.1 * (X 0 * X 3) ^ p.2) =
      MvPolynomial.C ((n.factorial : F)⁻¹) * (-(X 0 * X 1 + X 1 * X 2 + X 2 * X 3)) ^ n := by
  have h := sum_antidiagonal_exp (F := F) (-Qpoly F) (X 0 * X 3) n
  simp only [smul_eq_C_mul] at h
  rw [show -(X 0 * X 1 + X 1 * X 2 + X 2 * X 3 : MvPolynomial (Fin 4) F) =
    -Qpoly F + X 0 * X 3 by rw [Qpoly]; ring, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

theorem polyR (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2,
        MvPolynomial.C (σ := Fin 4) ((-1 : F) ^ p.1 * (p.1.factorial : F)⁻¹ *
          ((-1 : F) ^ q.1 * (q.1.factorial : F)⁻¹ * ((-1 : F) ^ q.2 * (q.2.factorial : F)⁻¹))) *
          ((X 1 * X 2) ^ p.1 * (X 0 * X 1) ^ q.1 * (X 2 * X 3) ^ q.2) =
      MvPolynomial.C ((n.factorial : F)⁻¹) * (-(X 0 * X 1 + X 1 * X 2 + X 2 * X 3)) ^ n := by
  have h := sum_antidiagonal_exp (F := F) (-(X 1 * X 2 : MvPolynomial (Fin 4) F))
    (-(X 0 * X 1) + -(X 2 * X 3)) n
  simp only [smul_eq_C_mul] at h
  rw [show -(X 0 * X 1 + X 1 * X 2 + X 2 * X 3 : MvPolynomial (Fin 4) F) =
    -(X 1 * X 2) + (-(X 0 * X 1) + -(X 2 * X 3)) by ring, ← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 := sum_antidiagonal_exp (F := F) (-(X 0 * X 1 : MvPolynomial (Fin 4) F))
    (-(X 2 * X 3)) p.2
  simp only [smul_eq_C_mul] at h2
  rw [show ∀ (x y : F) (A B : MvPolynomial (Fin 4) F), MvPolynomial.C (x * y) * (A * B) =
    (MvPolynomial.C x * A) * (MvPolynomial.C y * B) from fun x y A B => by rw [map_mul]; ring,
    ← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-! ### The two sides as families -/

omit [CharZero F] in
theorem C_mul_eq_smul' (c : F) (f : MvPolynomial (Fin 4) F) : MvPolynomial.C c * f = c • f :=
  (smul_eq_C_mul f c).symm

/-- The family of `T (a ∗ b)`: `(k, i) ↦ (-1)ᵏ/k! Δᵏ (1/i! Xⁱa · Yⁱb)`. -/
def Lfam (m : ℕ) (a b : F⟦Γ⟧) : SummableFamily Γ F (ℕ × ℕ) :=
  mkFam m (fun ki => expTerm F m (-1) (twTerm F m true a b ki.2) ki.1) (fun ki => ki.1 + ki.2)
    finite_le_add (a.support + b.support) (a.isPWO_support.add b.isPWO_support)
    fun ki => (Bnd_expTerm m (-1) (Bnd_twTerm m true (Bnd_self m a) (Bnd_self m b) ki.2)
      ki.1).deg (by omega)

/-- The terms of the sign-twisted opposite product `∑ⱼ (-1)ʲ/j! Yʲx · Xʲy`. -/
def negTerm (F : Type*) [Field F] (m : ℕ) (x y : F⟦Γ⟧) (j : ℕ) : F⟦Γ⟧ :=
  ((-1 : F) ^ j * (j.factorial : F)⁻¹) • ((Yo F m ^ j) x * (Xo F m ^ j) y)

/-- The family of `∑ⱼ (-1)ʲ/j! Yʲx · Xʲy`. -/
def negFam (m : ℕ) (x y : F⟦Γ⟧) : SummableFamily Γ F ℕ :=
  mkFam m (negTerm F m x y) id finite_le_id (x.support + y.support)
    (x.isPWO_support.add y.isPWO_support)
    fun j => ((((Bnd_self m x).dn_pow false j).mul ((Bnd_self m y).dn_pow true j)).smul _).deg
      (by simp [δ])

/-- The family of the right side: `(j, k, l) ↦ (-1)ʲ/j! Yʲ((-1)ᵏ/k! Δᵏa) · Xʲ((-1)ˡ/l! Δˡb)`. -/
def Rfam (m : ℕ) (a b : F⟦Γ⟧) : SummableFamily Γ F (ℕ × ℕ × ℕ) :=
  mkFam m (fun t => ((-1 : F) ^ t.1 * (t.1.factorial : F)⁻¹) •
      ((Yo F m ^ t.1) (expTerm F m (-1) a t.2.1) * (Xo F m ^ t.1) (expTerm F m (-1) b t.2.2)))
    (fun t => t.1 + t.2.1 + t.2.2) finite_le_add3 (a.support + b.support)
    (a.isPWO_support.add b.isPWO_support)
    fun t => ((((Bnd_expTerm m (-1) (Bnd_self m a) t.2.1).dn_pow false t.1).mul
      ((Bnd_expTerm m (-1) (Bnd_self m b) t.2.2).dn_pow true t.1)).smul _).deg
      (by simp [δ]; omega)

theorem expDN_twN_eq_Lfam (m : ℕ) (a b : F⟦Γ⟧) :
    expDN m (-1) (twN m true a b) = (Lfam m a b).hsum := by
  refine hsum_row _ _ fun k => ?_
  rw [expFam_apply, expTerm, twN, ← hsum_DlFam]
  symm
  exact hsum_smul_const _ _ _ fun i => by
    rw [row_apply, DlFam_apply]
    rfl

omit [CharZero F] in
theorem negFam_eq_Rfam (m : ℕ) (a b : F⟦Γ⟧) :
    (negFam m (expDN m (-1) a) (expDN m (-1) b)).hsum = (Rfam m a b).hsum := by
  refine hsum_row _ _ fun j => ?_
  change negTerm F m _ _ j = _
  rw [negTerm, expDN, expDN, ← hsum_DNfam_iterate, ← hsum_DNfam_iterate,
    ← HahnSeries.SummableFamily.hsum_mul]
  symm
  exact hsum_smul_const _ _ _ fun kl => by
    rw [row_apply, HahnSeries.SummableFamily.mul_toFun, DNfam_iterate_apply,
      DNfam_iterate_apply]
    rfl

/-- The triple fibers `j + (k + l) = n`. -/
def fib3 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((antidiagonal n).sigma fun p => antidiagonal p.2).image fun x => (x.1.1, x.2)

theorem mem_fib3 (t : ℕ × ℕ × ℕ) (n : ℕ) : t ∈ fib3 n ↔ t.1 + (t.2.1 + t.2.2) = n := by
  obtain ⟨j, k, l⟩ := t
  simp only [fib3, Finset.mem_image, Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal, Sigma.exists,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨j', r, k', l', ⟨h1, h2⟩, rfl, rfl, rfl⟩
    omega
  · intro h
    exact ⟨j, k + l, k, l, ⟨h, rfl⟩, rfl, rfl, rfl⟩

theorem sum_fib3 {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ × ℕ → M) (n : ℕ) :
    ∑ t ∈ fib3 n, f t = ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, f (p.1, q) := by
  rw [fib3, Finset.sum_image, Finset.sum_sigma]
  rintro ⟨⟨j, r⟩, k, l⟩ hx ⟨⟨j', r'⟩, k', l'⟩ hy h
  simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, HasAntidiagonal.mem_antidiagonal] at hx hy
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain rfl : r = r' := by omega
  rfl

omit [CharZero F] in
theorem Ψ_C_mul (m : ℕ) (u v : F⟦Γ⟧) (c : F) (f : MvPolynomial (Fin 4) F) :
    Ψ m u v (MvPolynomial.C c * f) = c • Ψ m u v f := by
  rw [C_mul_eq_smul', map_smul]

theorem Lfam_apply (m : ℕ) (a b : F⟦Γ⟧) (ki : ℕ × ℕ) :
    Lfam m a b ki = Ψ m a b (MvPolynomial.C ((-1 : F) ^ ki.1 * (ki.1.factorial : F)⁻¹ *
      (ki.2.factorial : F)⁻¹) * (Qpoly F ^ ki.1 * (X 0 * X 3) ^ ki.2)) := by
  obtain ⟨k, i⟩ := ki
  change expTerm F m (-1) (twTerm F m true a b i) k = _
  have h : (DN F true (2 * m) ^ i) a * (DN F (!true) (2 * m) ^ i) b =
      Ψ m a b ((X 0 * X 3) ^ i) := by
    rw [mul_pow, ← mul_one (X 3 ^ i), Ψ_X0_pow_mul, Ψ_X3_pow_mul, Ψ_one]
    rfl
  rw [expTerm, twTerm, map_smul, h, Dl_pow_Ψ, smul_smul, ← Ψ_C_mul, ← mul_assoc]

theorem Rfam_apply (m : ℕ) (a b : F⟦Γ⟧) (t : ℕ × ℕ × ℕ) :
    Rfam m a b t = Ψ m a b (MvPolynomial.C ((-1 : F) ^ t.1 * (t.1.factorial : F)⁻¹ *
          ((-1 : F) ^ t.2.1 * (t.2.1.factorial : F)⁻¹ *
            ((-1 : F) ^ t.2.2 * (t.2.2.factorial : F)⁻¹))) *
        ((X 1 * X 2) ^ t.1 * (X 0 * X 1) ^ t.2.1 * (X 2 * X 3) ^ t.2.2)) := by
  obtain ⟨j, k, l⟩ := t
  change ((-1 : F) ^ j * (j.factorial : F)⁻¹) •
      ((Yo F m ^ j) (expTerm F m (-1) a k) * (Xo F m ^ j) (expTerm F m (-1) b l)) = _
  have h : (Yo F m ^ j) ((Dl F m ^ k) a) * (Xo F m ^ j) ((Dl F m ^ l) b) =
      Ψ m a b ((X 1 * X 2) ^ j * (X 0 * X 1) ^ k * (X 2 * X 3) ^ l) := by
    rw [show ((X 1 * X 2) ^ j * (X 0 * X 1) ^ k * (X 2 * X 3) ^ l : MvPolynomial (Fin 4) F) =
      X 1 ^ k * (X 0 ^ k * (X 1 ^ j * (X 3 ^ l * (X 2 ^ l * (X 2 ^ j * 1))))) by ring,
      Ψ_X1_pow_mul, Ψ_X0_pow_mul, Ψ_X1_pow_mul, Ψ_X3_pow_mul, Ψ_X2_pow_mul, Ψ_X2_pow_mul,
      Ψ_one, Dl_pow, Dl_pow, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [expTerm, map_smul, smul_mul_smul_comm, h, smul_smul, Ψ_C_mul]

/-- **Leibniz rule for `exp(-Δ)`**: `T(a ∗ b) = ∑ⱼ (-1)ʲ/j! Yʲ(Ta) · Xʲ(Tb)`, `T = exp(-Δ)`. -/
theorem expDN_twN (m : ℕ) (a b : F⟦Γ⟧) :
    expDN m (-1) (twN m true a b) =
      (negFam m (expDN m (-1) a) (expDN m (-1) b)).hsum := by
  rw [expDN_twN_eq_Lfam, negFam_eq_Rfam]
  refine hsum_eq_of_fiber _ _ antidiagonal (fun ki => ki.1 + ki.2) mem_antidiagonal' fib3
    (fun t => t.1 + (t.2.1 + t.2.2)) mem_fib3 fun n => ?_
  simp only [Lfam_apply, Rfam_apply, sum_fib3, ← map_sum]
  rw [polyL, polyR]

end DartLean.R_200
