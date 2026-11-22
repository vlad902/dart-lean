module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.NatAntidiagonal

@[expose] public section

namespace DartLean

open Finset

/-! # Skew (twisted) formal power series `A[[x; α]]`, **left** coefficients

`DartLean/Slop/PowerSeries/SkewPowerSeries.lean` builds the skew power series ring in the **right**-coefficient
convention: elements are `∑ₙ xⁿ aₙ` and the twisting rule is `a * x = x * σ a`.  This file is the
mirror image, the **left**-coefficient convention: elements are `∑ₙ aₙ xⁿ` and

`x * a = α(a) * x`,   equivalently   `xⁱ a = αⁱ(a) xⁱ`.

That is the convention of Dischinger–Müller, *Left PF is not right PF*, Comm. Algebra **14**
(1986) 1223–1227 (p. 1223: "`R = K[[X; α]]` … i.e. `Xⁱk = αⁱ(k)Xⁱ`"), which is also the one
DaRT transcribes for `RING_000115` ("`S = K[X;α]` … with `Xk := α(k)X`").

The product rule is
`(∑ᵢ fᵢ xⁱ) (∑ⱼ gⱼ xʲ) = ∑ₘ (∑_{i+j=m} fᵢ αⁱ(gⱼ)) xᵐ`,
i.e. `coeff (f * g) m = ∑_{i+j=m} f i * α^[i] (g j)`.

For a **commutative** `A` this ring is `(SkewPowerSeries A α)ᵐᵒᵖ`, but the direct construction
below works for any ring `A` and keeps the coefficient formula in the form the Dischinger–Müller
bimodule (`DartLean/Slop/Rings/R_115/SkewInversePolynomials.lean`) is written in, so that file does not have
to carry `MulOpposite.unop` everywhere.

`α` is only required to be a ring **endomorphism**, not an automorphism — that is the whole point
of the Dischinger–Müller example.

## Design

`LeftSkewPowerSeries A α` is a one-field structure wrapping `ℕ → A`, indexed by the twisting
endomorphism `α` so that `Ring (LeftSkewPowerSeries A α)` is a legitimate instance.  The additive
structure is `Pi`'s; the only real work is `mul_assoc`, the usual reindexing of a doubly-nested
`Finset.antidiagonal` sum (`Finset.sum_sigma'` + `Finset.sum_nbij'`); both sides expand to the sum
of `f_p · αᵖ(g_q) · α^{p+q}(h_j)` over the triples `p + q + j = n`.
-/

/-- The **left-coefficient skew formal power series ring** `A[[x; α]]`: formal sums `∑ₙ aₙ xⁿ`
with multiplication twisted by the ring endomorphism `α` via `x * a = α a * x`. -/
structure LeftSkewPowerSeries (A : Type*) [Ring A] (α : A →+* A) where
  /-- Build a left-coefficient skew power series from its coefficient sequence. -/
  ofCoeff ::
  /-- The coefficient sequence: `coeff f n` is the coefficient of `xⁿ`, written on the **left**
  of `xⁿ`. -/
  coeff : ℕ → A

namespace LeftSkewPowerSeries

variable {A : Type*} [Ring A] {α : A →+* A}

@[ext]
theorem ext {f g : LeftSkewPowerSeries A α} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; simpa using funext h

theorem coeff_injective : Function.Injective (coeff : LeftSkewPowerSeries A α → ℕ → A) := by
  rintro ⟨f⟩ ⟨g⟩ h; simpa using h

@[simp] theorem coeff_ofCoeff (f : ℕ → A) (n : ℕ) :
    (ofCoeff f : LeftSkewPowerSeries A α).coeff n = f n := rfl

/-! ### The additive structure (pointwise) -/

instance : Zero (LeftSkewPowerSeries A α) := ⟨⟨fun _ => 0⟩⟩
instance : Add (LeftSkewPowerSeries A α) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
instance : Neg (LeftSkewPowerSeries A α) := ⟨fun f => ⟨fun n => -f.coeff n⟩⟩
instance : Sub (LeftSkewPowerSeries A α) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩

@[simp] theorem coeff_zero (n : ℕ) : (0 : LeftSkewPowerSeries A α).coeff n = 0 := rfl
@[simp] theorem coeff_add (f g : LeftSkewPowerSeries A α) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] theorem coeff_neg (f : LeftSkewPowerSeries A α) (n : ℕ) : (-f).coeff n = -f.coeff n := rfl
@[simp] theorem coeff_sub (f g : LeftSkewPowerSeries A α) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

instance : AddCommGroup (LeftSkewPowerSeries A α) where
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
    (⇑α)^[k] (∑ i ∈ s, F i) = ∑ i ∈ s, (⇑α)^[k] (F i) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_sum]

theorem iterate_map_add' (k : ℕ) (a b : A) :
    (⇑α)^[k] (a + b) = (⇑α)^[k] a + (⇑α)^[k] b := iterate_map_add α k a b

/-! ### Multiplication -/

instance : One (LeftSkewPowerSeries A α) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩

@[simp] theorem coeff_one (n : ℕ) :
    (1 : LeftSkewPowerSeries A α).coeff n = if n = 0 then 1 else 0 := rfl

instance : Mul (LeftSkewPowerSeries A α) :=
  ⟨fun f g => ⟨fun n => ∑ ij ∈ antidiagonal n, f.coeff ij.1 * (⇑α)^[ij.1] (g.coeff ij.2)⟩⟩

theorem coeff_mul (f g : LeftSkewPowerSeries A α) (n : ℕ) :
    (f * g).coeff n = ∑ ij ∈ antidiagonal n, f.coeff ij.1 * (⇑α)^[ij.1] (g.coeff ij.2) := rfl

/-- The constant coefficient of a product is untwisted: the `i = 0` slot is the only one. -/
@[simp] theorem coeff_zero_mul (f g : LeftSkewPowerSeries A α) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_zero]
  simp

theorem one_mul' (f : LeftSkewPowerSeries A α) : 1 * f = f := by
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

theorem mul_one' (f : LeftSkewPowerSeries A α) : f * 1 = f := by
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
`f_p · αᵖ(g_q) · α^{p+q}(h_j)` over all triples `p + q + j = n`. -/
theorem mul_assoc' (f g h : LeftSkewPowerSeries A α) : f * g * h = f * (g * h) := by
  ext n
  have hL : (f * g * h).coeff n =
      ∑ mj ∈ antidiagonal n, ∑ pq ∈ antidiagonal mj.1,
        f.coeff pq.1 * (⇑α)^[pq.1] (g.coeff pq.2) *
          (⇑α)^[pq.1 + pq.2] (h.coeff mj.2) := by
    rw [coeff_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨m, j⟩ _
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_antidiagonal] at hpq
    subst hpq
    rfl
  have hR : (f * (g * h)).coeff n =
      ∑ pk ∈ antidiagonal n, ∑ qj ∈ antidiagonal pk.2,
        f.coeff pk.1 * (⇑α)^[pk.1] (g.coeff qj.1) *
          (⇑α)^[pk.1 + qj.1] (h.coeff qj.2) := by
    rw [coeff_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨p, k⟩ _
    rw [coeff_mul, iterate_map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨q, j⟩ _
    rw [_root_.iterate_map_mul, ← Function.iterate_add_apply, ← mul_assoc]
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
    rfl

instance : Ring (LeftSkewPowerSeries A α) :=
  { (inferInstance : AddCommGroup (LeftSkewPowerSeries A α)),
    (inferInstance : Mul (LeftSkewPowerSeries A α)),
    (inferInstance : One (LeftSkewPowerSeries A α)) with
  left_distrib := fun f g h => by
    ext n
    simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [iterate_map_add', mul_add]
  right_distrib := fun f g h => by
    ext n
    simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [add_mul]
  zero_mul := fun f => by ext n; simp [coeff_mul]
  mul_zero := fun f => by ext n; simp [coeff_mul]
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one' }

instance [Nontrivial A] : Nontrivial (LeftSkewPowerSeries A α) :=
  ⟨(0 : LeftSkewPowerSeries A α), (1 : LeftSkewPowerSeries A α),
    fun hh => by simpa using congrArg (fun f => coeff f 0) hh⟩

/-! ### The embedding `A → A[[x; α]]` and the variable `x` -/

/-- The constant skew power series. -/
def C (a : A) : LeftSkewPowerSeries A α := ⟨fun n => if n = 0 then a else 0⟩

@[simp] theorem coeff_C (a : A) (n : ℕ) :
    (C a : LeftSkewPowerSeries A α).coeff n = if n = 0 then a else 0 := rfl

/-- The variable `x`. -/
def X : LeftSkewPowerSeries A α := ⟨fun n => if n = 1 then 1 else 0⟩

@[simp] theorem coeff_X (n : ℕ) :
    (X : LeftSkewPowerSeries A α).coeff n = if n = 1 then 1 else 0 := rfl

/-- `C` is a ring homomorphism. -/
def CHom : A →+* LeftSkewPowerSeries A α where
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
      rcases eq_or_ne p 0 with rfl | hp
      · have hq : q ≠ 0 := by omega
        simp [hq]
      · simp [hp]
  map_zero' := by ext n; simp
  map_add' a b := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]

@[simp] theorem CHom_apply (a : A) : (CHom a : LeftSkewPowerSeries A α) = C a := rfl

/-- **The defining twisting rule**, in DaRT's own wording for `RING_000115`
(`Xk := α(k)X`): `x * C a = C (α a) * x`. -/
theorem X_mul_C (a : A) : (X : LeftSkewPowerSeries A α) * C a = C (α a) * X := by
  ext n
  rw [coeff_mul, coeff_mul]
  rcases eq_or_ne n 1 with rfl | h
  · rw [Finset.sum_eq_single (1, 0), Finset.sum_eq_single (0, 1)]
    · simp
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne p 0 with rfl | hp
      · exact absurd (by simp at hpq ⊢; omega) hne
      · simp [hp]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne q 0 with rfl | hq
      · exact absurd (by simp at hpq ⊢; omega) hne
      · simp [hq]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · rintro ⟨p, q⟩ hpq
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne p 0 with rfl | hp
      · have hq : q ≠ 1 := by omega
        simp [hq]
      · simp [hp]
    · rintro ⟨p, q⟩ hpq
      rw [Finset.mem_antidiagonal] at hpq
      rcases eq_or_ne p 1 with rfl | hp
      · have hq : q ≠ 0 := by omega
        simp [hq]
      · simp [hp]

/-- `xⁱ * C a = C (αⁱ a) * xⁱ`, the iterated form of `X_mul_C`
(Dischinger–Müller p. 1223, `Xⁱk = αⁱ(k)Xⁱ`). -/
theorem X_pow_mul_C (i : ℕ) (a : A) :
    (X : LeftSkewPowerSeries A α) ^ i * C a = C ((⇑α)^[i] a) * X ^ i := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, X_mul_C, ← mul_assoc, ih, mul_assoc,
      Function.iterate_succ_apply]

end LeftSkewPowerSeries

end DartLean
