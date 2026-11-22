module

public import DartLean.Slop.Framework.CountabilityTools

@[expose] public section

namespace DartLean

open Finset

/-! # Skew (twisted) formal power series `A[[x; σ]]`

Mathlib has skew *polynomials* (`Mathlib/Algebra/SkewPolynomial/Basic.lean`, built on
`SkewMonoidAlgebra`, hence **finitely supported** coefficient families) but no skew *power
series*: `PowerSeries`, `MvPowerSeries` and `HahnSeries` all hard-code the untwisted convolution
and expose no twisting hook.  This file supplies the missing construction, in the form needed by
`RING_000153` (Puninski's 2-dimensional uniserial domain).

## Convention

Following Puninski (and DART's transcription of him) the coefficients are written to the **right**
of the powers of `x`, and the twisting rule is `a * x = x * σ a`.  So an element is a formal sum
`∑ₙ xⁿ aₙ` and

`(∑ₚ xᵖ fₚ) (∑_q x^q g_q) = ∑ₙ xⁿ (∑_{p+q=n} σ^q(fₚ) g_q)`.

(The other common convention, coefficients on the left, is the image of this one under
`Aᵐᵒᵖ`; nothing here depends on the choice.)

Note that `σ` is only required to be a ring **endomorphism**, not an automorphism.

## Design

`SkewPowerSeries A σ` is a one-field structure wrapping `ℕ → A`, indexed by the twisting
endomorphism `σ` so that `Ring (SkewPowerSeries A σ)` is a legitimate instance (the twisting is
recoverable from the type).  The additive structure is `Pi`'s; the only real work is
`mul_assoc`, which is the usual reindexing of a doubly-nested `Finset.antidiagonal` sum
(`Finset.sum_sigma'` + `Finset.sum_nbij'`).
-/

/-- The **skew formal power series ring** `A[[x; σ]]`: formal sums `∑ₙ xⁿ aₙ` with
multiplication twisted by the ring endomorphism `σ` via `a * x = x * σ a`. -/
structure SkewPowerSeries (A : Type*) [Ring A] (σ : A →+* A) where
  /-- Build a skew power series from its coefficient sequence. -/
  ofCoeff ::
  /-- The coefficient sequence of a skew power series: `coeff f n` is the coefficient of `xⁿ`,
  written on the right of `xⁿ`. -/
  coeff : ℕ → A

namespace SkewPowerSeries

variable {A : Type*} [Ring A] {σ : A →+* A}

@[ext]
theorem ext {f g : SkewPowerSeries A σ} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; simpa using funext h

theorem coeff_injective : Function.Injective (coeff : SkewPowerSeries A σ → ℕ → A) := by
  rintro ⟨f⟩ ⟨g⟩ h; simpa using h

@[simp] theorem coeff_ofCoeff (f : ℕ → A) (n : ℕ) :
    (ofCoeff f : SkewPowerSeries A σ).coeff n = f n := rfl

/-! ### The additive structure (pointwise) -/

instance : Zero (SkewPowerSeries A σ) := ⟨⟨fun _ => 0⟩⟩
instance : Add (SkewPowerSeries A σ) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
instance : Neg (SkewPowerSeries A σ) := ⟨fun f => ⟨fun n => -f.coeff n⟩⟩
instance : Sub (SkewPowerSeries A σ) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩

@[simp] theorem coeff_zero (n : ℕ) : (0 : SkewPowerSeries A σ).coeff n = 0 := rfl
@[simp] theorem coeff_add (f g : SkewPowerSeries A σ) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] theorem coeff_neg (f : SkewPowerSeries A σ) (n : ℕ) : (-f).coeff n = -f.coeff n := rfl
@[simp] theorem coeff_sub (f g : SkewPowerSeries A σ) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

instance : AddCommGroup (SkewPowerSeries A σ) where
  add_assoc _ _ _ := by ext n; simp [add_assoc]
  zero_add _ := by ext n; simp
  add_zero _ := by ext n; simp
  add_comm _ _ := by ext n; simp [add_comm]
  neg_add_cancel _ := by ext n; simp
  sub_eq_add_neg _ _ := by ext n; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-! ### Iterates of the twisting endomorphism -/

theorem iterate_map_sum (k : ℕ) {ι : Type*} (s : Finset ι) (F : ι → A) :
    (⇑σ)^[k] (∑ i ∈ s, F i) = ∑ i ∈ s, (⇑σ)^[k] (F i) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_sum]

/-! ### Multiplication -/

instance : One (SkewPowerSeries A σ) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩

@[simp] theorem coeff_one (n : ℕ) :
    (1 : SkewPowerSeries A σ).coeff n = if n = 0 then 1 else 0 := rfl

instance : Mul (SkewPowerSeries A σ) :=
  ⟨fun f g => ⟨fun n => ∑ pq ∈ antidiagonal n, (⇑σ)^[pq.2] (f.coeff pq.1) * g.coeff pq.2⟩⟩

theorem coeff_mul (f g : SkewPowerSeries A σ) (n : ℕ) :
    (f * g).coeff n = ∑ pq ∈ antidiagonal n, (⇑σ)^[pq.2] (f.coeff pq.1) * g.coeff pq.2 := rfl

/-- The constant coefficient of a product is untwisted: the `q = 0` slot is the only one. -/
@[simp] theorem coeff_zero_mul (f g : SkewPowerSeries A σ) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_zero]
  simp

theorem one_mul' (f : SkewPowerSeries A σ) : 1 * f = f := by
  ext n
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    have hp : p ≠ 0 := by
      rintro rfl
      rw [Finset.mem_antidiagonal] at hpq
      exact hne (by simp at hpq ⊢; omega)
    simp [hp]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

theorem mul_one' (f : SkewPowerSeries A σ) : f * 1 = f := by
  ext n
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    have hq : q ≠ 0 := by
      rintro rfl
      rw [Finset.mem_antidiagonal] at hpq
      exact hne (by simp at hpq ⊢; omega)
    simp [hq]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

/-- The associativity computation.  Both `(f * g) * h` and `f * (g * h)` expand to the sum of
`σ^{q+j}(f_p) · σ^j(g_q) · h_j` over all triples `p + q + j = n`. -/
theorem mul_assoc' (f g h : SkewPowerSeries A σ) : f * g * h = f * (g * h) := by
  ext n
  -- both sides as a double sum over `p + q + j = n`
  have hL : (f * g * h).coeff n =
      ∑ mj ∈ antidiagonal n, ∑ pq ∈ antidiagonal mj.1,
        (⇑σ)^[mj.2 + pq.2] (f.coeff pq.1) * (⇑σ)^[mj.2] (g.coeff pq.2) * h.coeff mj.2 := by
    rw [coeff_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨m, j⟩ _
    rw [coeff_mul, iterate_map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨p, q⟩ _
    rw [_root_.iterate_map_mul, ← Function.iterate_add_apply]
  have hR : (f * (g * h)).coeff n =
      ∑ pk ∈ antidiagonal n, ∑ qj ∈ antidiagonal pk.2,
        (⇑σ)^[qj.1 + qj.2] (f.coeff pk.1) * (⇑σ)^[qj.2] (g.coeff qj.1) * h.coeff qj.2 := by
    rw [coeff_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨p, k⟩ _
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨q, j⟩ hqj
    simp only [Finset.mem_antidiagonal] at hqj
    subst hqj
    rw [mul_assoc]
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (i := fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (j := fun y => ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, j⟩, ⟨p, q⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
    omega
  · rintro ⟨⟨p, k⟩, ⟨q, j⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hy ⊢
    omega
  · rintro ⟨⟨m, j⟩, ⟨p, q⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨p, k⟩, ⟨q, j⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
    omega
  · rintro ⟨⟨m, j⟩, ⟨p, q⟩⟩ _
    simp only [Nat.add_comm]

instance : Ring (SkewPowerSeries A σ) :=
  { (inferInstance : AddCommGroup (SkewPowerSeries A σ)),
    (inferInstance : Mul (SkewPowerSeries A σ)),
    (inferInstance : One (SkewPowerSeries A σ)) with
  left_distrib := fun f g h => by
    ext n
    simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_add]
  right_distrib := fun f g h => by
    ext n
    simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [iterate_map_add, add_mul]
  zero_mul := fun f => by ext n; simp [coeff_mul]
  mul_zero := fun f => by ext n; simp [coeff_mul]
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one' }

instance [Nontrivial A] : Nontrivial (SkewPowerSeries A σ) :=
  ⟨(0 : SkewPowerSeries A σ), (1 : SkewPowerSeries A σ),
    fun hh => by simpa using congrArg (fun f => coeff f 0) hh⟩

/-! ### The embedding `A → A[[x; σ]]` and the variable `x` -/

/-- The constant skew power series. -/
def C (a : A) : SkewPowerSeries A σ := ⟨fun n => if n = 0 then a else 0⟩

@[simp] theorem coeff_C (a : A) (n : ℕ) :
    (C a : SkewPowerSeries A σ).coeff n = if n = 0 then a else 0 := rfl

/-- The variable `x`. -/
def X : SkewPowerSeries A σ := ⟨fun n => if n = 1 then 1 else 0⟩

@[simp] theorem coeff_X (n : ℕ) :
    (X : SkewPowerSeries A σ).coeff n = if n = 1 then 1 else 0 := rfl

/-- `C` is a ring homomorphism. -/
def CHom : A →+* SkewPowerSeries A σ where
  toFun := C
  map_one' := by ext n; simp
  map_mul' a b := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [coeff_C, ite_eq_right hn, coeff_mul, eq_comm]
      refine Finset.sum_eq_zero ?_
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne q 0 with rfl | hq
      · have hp : p ≠ 0 := by omega
        simp [hp]
      · simp [hq]
  map_zero' := by ext n; simp
  map_add' a b := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]

@[simp] theorem CHom_apply (a : A) : (CHom a : SkewPowerSeries A σ) = C a := rfl

/-- The twisting rule: `C a * X = X * C (σ a)`. -/
theorem C_mul_X (a : A) : (C a : SkewPowerSeries A σ) * X = X * C (σ a) := by
  ext n
  rw [coeff_mul, coeff_mul]
  rcases eq_or_ne n 1 with rfl | h
  · rw [Finset.sum_eq_single (0, 1), Finset.sum_eq_single (1, 0)]
    · simp
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne q 0 with rfl | hq
      · exact absurd (by simp at hpq ⊢; omega) hne
      · simp [hq]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne p 0 with rfl | hp
      · exact absurd (by simp at hpq ⊢; omega) hne
      · simp [hp]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · rintro ⟨p, q⟩ hpq
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne p 1 with rfl | hp
      · have : q ≠ 0 := by omega
        simp [this]
      · simp [hp]
    · rintro ⟨p, q⟩ hpq
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne q 1 with rfl | hq
      · have : p ≠ 0 := by omega
        simp [this]
      · simp [hq]

/-- Multiplying by `x` on the left shifts coefficients up by one. -/
theorem coeff_succ_X_mul (f : SkewPowerSeries A σ) (n : ℕ) :
    ((X : SkewPowerSeries A σ) * f).coeff (n + 1) = f.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (1, n)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    simp only [Finset.mem_antidiagonal] at hpq
    rcases eq_or_ne p 1 with rfl | hp
    · exact absurd (by simp only [Prod.mk.injEq, true_and]; omega) hne
    · simp [hp]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (1, n))).mpr (by omega)) hmem

/-! ### Order, and the domain property

If `A` has no zero divisors and `σ` is injective then neither does `A[[x; σ]]`: the lowest
nonvanishing coefficient of a product is the product of the lowest nonvanishing coefficients,
twisted. -/

theorem exists_coeff_ne_zero {f : SkewPowerSeries A σ} (hf : f ≠ 0) : ∃ n, f.coeff n ≠ 0 := by
  by_contra hcon
  exact hf (by ext n; simpa using not_not.mp (not_exists.mp hcon n))

/-- Every nonzero skew power series has an **order**: a least index with nonvanishing
coefficient. -/
theorem exists_ord {f : SkewPowerSeries A σ} (hf : f ≠ 0) :
    ∃ n, f.coeff n ≠ 0 ∧ ∀ q < n, f.coeff q = 0 := by
  classical
  have h := exists_coeff_ne_zero hf
  exact ⟨Nat.find h, Nat.find_spec h, fun q hq => not_not.mp (Nat.find_min h hq)⟩

/-- The lowest nonvanishing coefficient of a product: with `a` a lower bound for the order of
`f` and `b` one for the order of `g`, the `(a + b)`-th coefficient of `f * g` is
`σ^b(f_a) · g_b`. -/
theorem coeff_add_ord_mul {f g : SkewPowerSeries A σ} {a b : ℕ}
    (hfa : ∀ p < a, f.coeff p = 0) (hgb : ∀ q < b, g.coeff q = 0) :
    (f * g).coeff (a + b) = (⇑σ)^[b] (f.coeff a) * g.coeff b := by
  rw [coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨p, q⟩ hpq hne
    simp only [Finset.mem_antidiagonal] at hpq
    rcases lt_trichotomy q b with hq | rfl | hq
    · simp [hgb q hq]
    · exact absurd (by simp only [Prod.mk.injEq, and_true]; omega) hne
    · have hp : p < a := by omega
      simp [hfa p hp]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (a, b))).mpr rfl) hmem

theorem noZeroDivisors_of_injective [NoZeroDivisors A] (hs : Function.Injective σ) :
    NoZeroDivisors (SkewPowerSeries A σ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    classical
    by_contra hcon
    have hf : f ≠ 0 := fun h => hcon (Or.inl h)
    have hg : g ≠ 0 := fun h => hcon (Or.inr h)
    have hfe := exists_coeff_ne_zero hf
    have hge := exists_coeff_ne_zero hg
    have key := coeff_add_ord_mul (f := f) (g := g) (a := Nat.find hfe) (b := Nat.find hge)
      (fun p hp => by simpa using Nat.find_min hfe hp)
      (fun q hq => by simpa using Nat.find_min hge hq)
    rw [hfg, coeff_zero] at key
    rcases mul_eq_zero.mp key.symm with h | h
    · exact Nat.find_spec hfe (hs.iterate (Nat.find hge) (by simpa using h))
    · exact Nat.find_spec hge h

theorem isDomain_of_injective [IsDomain A] (hs : Function.Injective σ) :
    IsDomain (SkewPowerSeries A σ) :=
  letI := noZeroDivisors_of_injective (σ := σ) hs
  NoZeroDivisors.to_isDomain _

/-! ### The constant-term map, and `X` is not a unit

`coeff_zero_mul` already says the constant term of a product is untwisted — so it is a ring
homomorphism. -/

/-- **The constant-term map `A[[x; σ]] → A`, `f ↦ f.coeff 0`, is a ring homomorphism.** -/
def constantCoeff : SkewPowerSeries A σ →+* A where
  toFun f := f.coeff 0
  map_one' := by simp
  map_mul' := coeff_zero_mul
  map_zero' := coeff_zero 0
  map_add' f g := coeff_add f g 0

@[simp] theorem constantCoeff_apply (f : SkewPowerSeries A σ) : constantCoeff f = f.coeff 0 := rfl

/-- **`X` is not a unit of `A[[x; σ]]`** (`A` nontrivial): its constant term is `0`, and a unit's
image under the ring hom `constantCoeff` would have to be a unit of `A`. -/
theorem not_isUnit_X [Nontrivial A] : ¬ IsUnit (X : SkewPowerSeries A σ) := by
  intro h
  have hu := h.map (constantCoeff (A := A) (σ := σ))
  simp only [constantCoeff_apply, coeff_X] at hu
  exact not_isUnit_zero hu

theorem X_ne_zero [Nontrivial A] : (X : SkewPowerSeries A σ) ≠ 0 := fun h => by
  have := congrArg (·.coeff 1) h
  simp at this

/-! ### Division

`A[[x; σ]]` divides like a discrete valuation ring on **both** sides, as soon as the leading
coefficient of the divisor is invertible: if `b` has order `m` (`b.coeff q = 0` for `q < m`) with
`b.coeff m` invertible, then every `a` of order at least `m` is both a left and a right multiple of
`b`.  The quotient is produced by the usual coefficient recursion.

Two features matter downstream (`RING_000153`, whose ring is cut out of `A[[x; σ]]` by a condition
on the *constant* term):

* the left quotient needs a section `τ` of `σ` — the recursion has to undo the `σ^[m]` twist that
  multiplying `x^m` on the right applies to a coefficient — whereas the right quotient needs none;
* each statement records the **constant coefficient** of the quotient, which is exactly the datum
  that decides membership in such a subring: `τ^[m] (a.coeff m * β)` on the left and
  `β * a.coeff m` on the right, where `β` inverts `b.coeff m`. -/

/-- `σ^[m]` undoes `τ^[m]` whenever `τ` is a section of `σ`. -/
theorem iterate_section {τ : A → A} (hτ : ∀ y, σ (τ y) = y) (m : ℕ) (y : A) :
    (⇑σ)^[m] (τ^[m] y) = y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply' τ, Function.iterate_succ_apply, hτ, ih]

/-- The coefficients of the **left** quotient `c` of `a` by `b`, where `b` has order `m` and `β`
is a left inverse of `b.coeff m`.  See `exists_mul_eq_left`. -/
noncomputable def leftDivAux (τ : A → A) (a b : SkewPowerSeries A σ) (m : ℕ) (β : A) : ℕ → A
  | N => τ^[m] ((a.coeff (N + m) -
      ∑ pq ∈ antidiagonal (N + m),
        if _ : pq.1 < N then (⇑σ)^[pq.2] (leftDivAux τ a b m β pq.1) * b.coeff pq.2 else 0) * β)
  termination_by N => N

/-- The coefficients of the **right** quotient `c` of `a` by `b`, where `b` has order `m` and `β`
is a right inverse of `b.coeff m`.  See `exists_mul_eq_right`. -/
noncomputable def rightDivAux (a b : SkewPowerSeries A σ) (m : ℕ) (β : A) : ℕ → A
  | N => (⇑σ)^[N] β * (a.coeff (N + m) -
      ∑ pq ∈ antidiagonal (N + m),
        if _ : pq.2 < N then (⇑σ)^[pq.2] (b.coeff pq.1) * rightDivAux a b m β pq.2 else 0)
  termination_by N => N

theorem leftDivAux_zero (τ : A → A) (a b : SkewPowerSeries A σ) (m : ℕ) (β : A) :
    leftDivAux τ a b m β 0 = τ^[m] (a.coeff m * β) := by
  rw [leftDivAux]
  simp

theorem rightDivAux_zero (a b : SkewPowerSeries A σ) (m : ℕ) (β : A) :
    rightDivAux a b m β 0 = β * a.coeff m := by
  rw [rightDivAux]
  simp

/-- **Left division.**  If `b` has order `m` with `β * b.coeff m = 1`, `τ` is a section of `σ` and
`a` has order at least `m`, then `a = c * b` for the explicit `c`, whose constant coefficient is
`τ^[m] (a.coeff m * β)`. -/
theorem exists_mul_eq_left {τ : A → A} (hτ : ∀ y, σ (τ y) = y) (a b : SkewPowerSeries A σ)
    (m : ℕ) (β : A) (hβ : β * b.coeff m = 1) (hblt : ∀ q < m, b.coeff q = 0)
    (halt : ∀ q < m, a.coeff q = 0) :
    ∃ c : SkewPowerSeries A σ, c * b = a ∧ c.coeff 0 = τ^[m] (a.coeff m * β) := by
  classical
  refine ⟨ofCoeff (leftDivAux τ a b m β), ?_, by rw [coeff_ofCoeff, leftDivAux_zero]⟩
  ext j
  rcases lt_or_ge j m with hj | hj
  · rw [coeff_mul, halt j hj]
    refine Finset.sum_eq_zero ?_
    rintro ⟨p, q⟩ hpq
    rw [Finset.mem_antidiagonal] at hpq
    rw [hblt q (by omega), mul_zero]
  · obtain ⟨N, rfl⟩ : ∃ N, j = N + m := ⟨j - m, by omega⟩
    set S : A := ∑ pq ∈ antidiagonal (N + m),
      if _ : pq.1 < N then (⇑σ)^[pq.2] (leftDivAux τ a b m β pq.1) * b.coeff pq.2 else 0 with hS
    have hmem : ((N, m) : ℕ × ℕ) ∈ antidiagonal (N + m) := Finset.mem_antidiagonal.mpr rfl
    have hSerase : S = ∑ pq ∈ (antidiagonal (N + m)).erase (N, m),
        (⇑σ)^[pq.2] ((ofCoeff (leftDivAux τ a b m β) : SkewPowerSeries A σ).coeff pq.1) *
          b.coeff pq.2 := by
      rw [hS, ← Finset.add_sum_erase _ _ hmem, dite_eq_right (lt_irrefl N), zero_add]
      refine Finset.sum_congr rfl ?_
      rintro ⟨p, q⟩ hpq
      have hne := Finset.ne_of_mem_erase hpq
      have hpq' := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hpq)
      by_cases hlt : p < N
      · rw [dite_eq_left hlt, coeff_ofCoeff]
      · have hq : q < m := by
          rcases Nat.lt_or_ge q m with h | h
          · exact h
          · exact absurd (Prod.ext (by omega : p = N) (by omega : q = m)) hne
        rw [dite_eq_right hlt, hblt q hq, mul_zero]
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem, ← hSerase, coeff_ofCoeff]
    rw [leftDivAux]
    dsimp only
    rw [← hS, iterate_section hτ, mul_assoc, hβ, mul_one, sub_add_cancel]

/-- **Right division.**  If `b` has order `m` with `b.coeff m * β = 1` and `a` has order at least
`m`, then `a = b * c` for the explicit `c`, whose constant coefficient is `β * a.coeff m`. -/
theorem exists_mul_eq_right (a b : SkewPowerSeries A σ) (m : ℕ) (β : A)
    (hβ : b.coeff m * β = 1) (hblt : ∀ q < m, b.coeff q = 0) (halt : ∀ q < m, a.coeff q = 0) :
    ∃ c : SkewPowerSeries A σ, b * c = a ∧ c.coeff 0 = β * a.coeff m := by
  classical
  refine ⟨ofCoeff (rightDivAux a b m β), ?_, by rw [coeff_ofCoeff, rightDivAux_zero]⟩
  ext j
  rcases lt_or_ge j m with hj | hj
  · rw [coeff_mul, halt j hj]
    refine Finset.sum_eq_zero ?_
    rintro ⟨p, q⟩ hpq
    rw [Finset.mem_antidiagonal] at hpq
    rw [hblt p (by omega), _root_.iterate_map_zero, zero_mul]
  · obtain ⟨N, rfl⟩ : ∃ N, j = N + m := ⟨j - m, by omega⟩
    set S : A := ∑ pq ∈ antidiagonal (N + m),
      if _ : pq.2 < N then (⇑σ)^[pq.2] (b.coeff pq.1) * rightDivAux a b m β pq.2 else 0 with hS
    have hmem : ((m, N) : ℕ × ℕ) ∈ antidiagonal (N + m) := Finset.mem_antidiagonal.mpr (by omega)
    have hSerase : S = ∑ pq ∈ (antidiagonal (N + m)).erase (m, N),
        (⇑σ)^[pq.2] (b.coeff pq.1) *
          (ofCoeff (rightDivAux a b m β) : SkewPowerSeries A σ).coeff pq.2 := by
      rw [hS, ← Finset.add_sum_erase _ _ hmem, dite_eq_right (lt_irrefl N), zero_add]
      refine Finset.sum_congr rfl ?_
      rintro ⟨p, q⟩ hpq
      have hne := Finset.ne_of_mem_erase hpq
      have hpq' := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hpq)
      by_cases hlt : q < N
      · rw [dite_eq_left hlt, coeff_ofCoeff]
      · have hp : p < m := by
          rcases Nat.lt_or_ge p m with h | h
          · exact h
          · exact absurd (Prod.ext (by omega : p = m) (by omega : q = N)) hne
        rw [dite_eq_right hlt, hblt p hp, _root_.iterate_map_zero, zero_mul]
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem, ← hSerase]
    change (⇑σ)^[N] (b.coeff m) * rightDivAux a b m β N + S = a.coeff (N + m)
    rw [rightDivAux]
    dsimp only
    rw [← hS, ← mul_assoc, ← _root_.iterate_map_mul, hβ, _root_.iterate_map_one,
      one_mul, sub_add_cancel]


/-! ### Division by a divisor whose leading coefficient need only *divide*

`exists_mul_eq_right` asks the leading coefficient `b.coeff m` of the divisor to be invertible.
That is more than the coefficient recursion needs: the step producing the `N`-th coefficient of
the quotient divides by `σ^N (b.coeff m)`, so only the **first** step, `N = 0`, has to be solved
in `A` — from then on it is enough that the twisted leading coefficients `σ^{N+1}(b.coeff m)` are
invertible.  This is exactly the situation in `RING_000111`, whose coefficient ring is a valuation
domain in which every *nonzero value of the twist* is a unit. -/

/-- The `(N + m)`-th coefficient of `b * c`, with the term the `N`-th coefficient of `c` has to
solve for split off, for a divisor `b` of order at least `m`. -/
theorem coeff_mul_ofCoeff_split (b : SkewPowerSeries A σ) (c : ℕ → A) (m N : ℕ)
    (hblt : ∀ q < m, b.coeff q = 0) :
    (b * ofCoeff c).coeff (N + m)
      = (⇑σ)^[N] (b.coeff m) * c N
        + ∑ pq ∈ antidiagonal (N + m),
            if _ : pq.2 < N then (⇑σ)^[pq.2] (b.coeff pq.1) * c pq.2 else 0 := by
  classical
  have hmem : ((m, N) : ℕ × ℕ) ∈ antidiagonal (N + m) := Finset.mem_antidiagonal.mpr (by omega)
  have hS : (∑ pq ∈ antidiagonal (N + m),
        if _ : pq.2 < N then (⇑σ)^[pq.2] (b.coeff pq.1) * c pq.2 else 0)
      = ∑ pq ∈ (antidiagonal (N + m)).erase (m, N),
          (⇑σ)^[pq.2] (b.coeff pq.1) * (ofCoeff c : SkewPowerSeries A σ).coeff pq.2 := by
    rw [← Finset.add_sum_erase _ _ hmem, dite_eq_right (lt_irrefl N), zero_add]
    refine Finset.sum_congr rfl ?_
    rintro ⟨p, q⟩ hpq
    have hne := Finset.ne_of_mem_erase hpq
    have hpq' := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hpq)
    by_cases hlt : q < N
    · rw [dite_eq_left hlt, coeff_ofCoeff]
    · have hp : p < m := by
        rcases Nat.lt_or_ge p m with h | h
        · exact h
        · exact absurd (Prod.ext (by omega : p = m) (by omega : q = N)) hne
      rw [dite_eq_right hlt, hblt p hp, _root_.iterate_map_zero, zero_mul]
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem, hS, coeff_ofCoeff]

/-- The coefficients of the right quotient of `a` by `b` when only the first division step is
solvable in `A`: `c₀` solves it, and `u N` inverts `σ^{N+1}(b.coeff m)`.  See
`exists_mul_eq_right_of_dvd`. -/
noncomputable def rightDivAux' (a b : SkewPowerSeries A σ) (m : ℕ) (u : ℕ → A) (c₀ : A) : ℕ → A
  | 0 => c₀
  | N + 1 => u N * (a.coeff (N + 1 + m) -
      ∑ pq ∈ antidiagonal (N + 1 + m),
        if _ : pq.2 < N + 1 then (⇑σ)^[pq.2] (b.coeff pq.1) * rightDivAux' a b m u c₀ pq.2 else 0)
  termination_by N => N

@[simp] theorem rightDivAux'_zero (a b : SkewPowerSeries A σ) (m : ℕ) (u : ℕ → A) (c₀ : A) :
    rightDivAux' a b m u c₀ 0 = c₀ := by
  rw [rightDivAux']

theorem rightDivAux'_succ (a b : SkewPowerSeries A σ) (m : ℕ) (u : ℕ → A) (c₀ : A) (N : ℕ) :
    rightDivAux' a b m u c₀ (N + 1)
      = u N * (a.coeff (N + 1 + m) -
          ∑ pq ∈ antidiagonal (N + 1 + m),
            if _ : pq.2 < N + 1 then
              (⇑σ)^[pq.2] (b.coeff pq.1) * rightDivAux' a b m u c₀ pq.2 else 0) := by
  rw [rightDivAux']

/-- **Right division, leading coefficient only assumed to divide.**  If `b` has order `m`, `a` has
order at least `m`, the first step `b.coeff m * c₀ = a.coeff m` is solvable in `A`, and each
`σ^{N+1}(b.coeff m)` is invertible, then `a = b * c`. -/
theorem exists_mul_eq_right_of_dvd (a b : SkewPowerSeries A σ) (m : ℕ) (u : ℕ → A) (c₀ : A)
    (hu : ∀ N, (⇑σ)^[N + 1] (b.coeff m) * u N = 1) (hc₀ : b.coeff m * c₀ = a.coeff m)
    (hblt : ∀ q < m, b.coeff q = 0) (halt : ∀ q < m, a.coeff q = 0) :
    ∃ c : SkewPowerSeries A σ, b * c = a := by
  classical
  refine ⟨ofCoeff (rightDivAux' a b m u c₀), ?_⟩
  ext j
  rcases lt_or_ge j m with hj | hj
  · rw [coeff_mul, halt j hj]
    refine Finset.sum_eq_zero ?_
    rintro ⟨p, q⟩ hpq
    rw [Finset.mem_antidiagonal] at hpq
    rw [hblt p (by omega), _root_.iterate_map_zero, zero_mul]
  · obtain ⟨N, rfl⟩ : ∃ N, j = N + m := ⟨j - m, by omega⟩
    rw [coeff_mul_ofCoeff_split b _ m N hblt]
    cases N with
    | zero =>
        have hsum : (∑ pq ∈ antidiagonal (0 + m),
            if _ : pq.2 < 0 then (⇑σ)^[pq.2] (b.coeff pq.1) * rightDivAux' a b m u c₀ pq.2
            else 0) = 0 :=
          Finset.sum_eq_zero fun pq _ => dite_eq_right (Nat.not_lt_zero pq.2)
        rw [hsum, add_zero, Function.iterate_zero_apply, rightDivAux'_zero, hc₀, zero_add]
    | succ N =>
        rw [rightDivAux'_succ, ← mul_assoc, hu N, one_mul, sub_add_cancel]

/-! ### Cardinality

`SkewPowerSeries A σ` is, on coefficient sequences, the same data as `ℕ → A` — `ofCoeff` and
`coeff` are mutually inverse — so it is uncountable whenever `A` has at least two elements,
regardless of `σ`. Used by `RING_000111`, whose coefficient ring `A` carries no countability
hypothesis. -/

theorem ofCoeff_injective : Function.Injective (ofCoeff : (ℕ → A) → SkewPowerSeries A σ) :=
  fun f g h => funext fun n => by simpa using congrArg (fun x => coeff x n) h

/-- **`SkewPowerSeries A σ` is uncountable whenever `A` is nontrivial.** -/
theorem uncountable [Nontrivial A] : Uncountable (SkewPowerSeries A σ) := by
  have := uncountable_nat_arrow (A := A)
  exact ofCoeff_injective.uncountable

end SkewPowerSeries

end DartLean
