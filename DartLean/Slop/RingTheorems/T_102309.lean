module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.RingTheory.Polynomial.Opposites
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Semicommutative left Ikeda–Nakayama rings are right McCoy

The proof uses the annihilator identity only for principal left ideals. It eliminates the
nonconstant coefficients of the right polynomial from a triangular system of coefficient
equations. When the constant coefficient of that polynomial is nonzero, its principal left ideal
contains a nonzero common right annihilator of the left polynomial's coefficients.

No published source for this implication is known; the proof is this project's own.
-/

namespace DartLean
namespace IkedaNakayamaMcCoy

open Polynomial
open scoped BigOperators

variable {R : Type*} [Ring R]

/-- The principal-ideal case of the left Ikeda–Nakayama identity. -/
def PrincipalLeftIN (R : Type*) [Ring R] : Prop :=
  ∀ x y a : R, (∀ r s : R, r * x = s * y → (r * x) * a = 0) →
    ∃ b c : R, x * b = 0 ∧ y * c = 0 ∧ a = b + c

private theorem principal_of_left (h : P_106.left R) : PrincipalLeftIN R := by
  intro x y a ha
  have hann : ∀ z ∈ Ideal.span {x} ⊓ Ideal.span {y}, z * a = 0 := by
    intro z hz
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hz).1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Submodule.mem_inf.mp hz).2
    simpa only [hr] using ha r s (hr.trans hs.symm)
  obtain ⟨b, c, hb, hc, hbc⟩ := (h _ _ a).mp hann
  exact ⟨b, c, hb _ (Ideal.mem_span_singleton_self x), hc _ (Ideal.mem_span_singleton_self y), hbc⟩

private theorem eliminate (hsc : P_32 R) (hin : PrincipalLeftIN R) {Y γ a : R}
    (h₀ : ∀ r s : R, r * (Y * γ) = s * Y → (r * Y) * a = 0)
    (h₁ : ∀ r s : R, r * (Y + Y * γ) = s * Y → (r * Y) * a = 0) :
    Y * a = 0 := by
  have insert (r : R) (h : (r * Y) * a = 0) : (r * (Y * γ)) * a = 0 := by
    simpa only [mul_assoc] using hsc _ _ h γ
  obtain ⟨b, c, hb, hc, habc⟩ := hin (Y * γ) Y a fun r s h => insert r (h₀ r s h)
  have he₀ : (Y * γ) * a = 0 := by rw [habc, mul_add, hb, hsc _ _ hc γ, add_zero]
  obtain ⟨b', c', hb', hc', habc'⟩ := hin (Y + Y * γ) Y a fun r s h => by
    rw [mul_add, add_mul, h₁ r s h, insert r (h₁ r s h), add_zero]
  have he₁ : (Y + Y * γ) * a = 0 := by
    rw [habc', mul_add, hb', add_mul, hc', hsc _ _ hc' γ, add_zero, add_zero]
  simpa only [add_mul, he₀, add_zero] using he₁

private structure Row {n : ℕ} (w : Fin n → R) (b : R) where
  coeff : Fin n → R
  rhs : R
  equation : ∑ j, coeff j * w j = rhs * b

private def Row.truncate {n : ℕ} {w : Fin (n + 1) → R} {b : R}
    (e f : Row w b) (r s : R)
    (h : r * e.coeff (Fin.last n) + s * f.coeff (Fin.last n) = 0) :
    Row (fun j => w j.castSucc) b where
  coeff j := r * e.coeff j.castSucc + s * f.coeff j.castSucc
  rhs := r * e.rhs + s * f.rhs
  equation := by
    have he := e.equation
    have hf := f.equation
    rw [Fin.sum_univ_castSucc, ← eq_sub_iff_add_eq] at he hf
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, he, hf, mul_sub]
    calc
      _ = (r * e.rhs + s * f.rhs) * b -
          (r * e.coeff (Fin.last n) + s * f.coeff (Fin.last n)) * w (Fin.last n) := by
            noncomm_ring
      _ = _ := by rw [h, zero_mul, sub_zero, add_mul, mul_assoc, mul_assoc]

/-- Every equation in the same unknowns has its right-hand coefficient in the annihilator
if each successive diagonal position has a family of rows that detects that annihilator. -/
private theorem triangular (hsc : P_32 R) (hin : PrincipalLeftIN R) {b t : R} {n : ℕ}
    (w : Fin n → R)
    (hrows : ∀ (i : Fin n) (z : R),
      (∀ e : Row w b, e.rhs * t = 0 →
        (∀ j, j < i → e.coeff j * t = 0) → e.coeff i * (z * t) = 0) → z * t = 0)
    (e : Row w b) (hbt : ∀ x : R, x * b = 0 → x * t = 0) : e.rhs * t = 0 := by
  induction n with
  | zero =>
    apply hbt
    simpa using e.equation.symm
  | succ n ih =>
    let last := Fin.last n
    let shorten (f : Row w b)
        (g : Row w b) (r s : R)
        (hcancel : (r * f.coeff last) * g.coeff last + s * f.coeff last = 0) :=
      g.truncate f (r * f.coeff last) s hcancel
    have detect (γ δ : R)
        (h : ∀ (f : Row w b), f.rhs * t = 0 →
          (∀ j, j < last → f.coeff j * t = 0) →
          ∀ r s : R, (r * f.coeff last) * γ + s * f.coeff last = 0 →
            (r * f.coeff last) * (δ * t) = 0) : δ * t = 0 := by
      apply hrows last δ
      intro f hp hf
      let Y := f.coeff last
      apply eliminate hsc hin
      · intro r s hs
        apply h f hp hf r (-s)
        rw [neg_mul, mul_assoc, hs, add_neg_cancel]
      · intro r s hs
        apply h f hp hf r (r - s)
        rw [← sub_eq_zero] at hs
        convert hs using 1
        noncomm_ring
    have hshort : ∀ (i : Fin n) (z : R),
        (∀ d : Row (fun j => w j.castSucc) b, d.rhs * t = 0 →
          (∀ j, j < i → d.coeff j * t = 0) → d.coeff i * (z * t) = 0) → z * t = 0 := by
      intro i z hz
      apply hrows i.castSucc z
      intro g hq hg
      rw [← mul_assoc]
      apply detect (g.coeff last)
      intro f hp hf r s hcancel
      let d := shorten f g r s hcancel
      have hq' : d.rhs * t = 0 := by
        change ((r * f.coeff last) * g.rhs + s * f.rhs) * t = 0
        simp [add_mul, mul_assoc, hq, hp]
      have hd' (j : Fin n) (hj : j < i) : d.coeff j * t = 0 := by
        change ((r * f.coeff last) * g.coeff j.castSucc + s * f.coeff j.castSucc) * t = 0
        simp [add_mul, mul_assoc, hg j.castSucc (by simpa using hj), hf _ (Fin.castSucc_lt_last j)]
      have hz' := hz d hq' hd'
      change ((r * f.coeff last) * g.coeff i.castSucc + s * f.coeff i.castSucc) * (z * t) = 0 at hz'
      have hfi := hsc _ _ (hf _ (Fin.castSucc_lt_last i)) z
      simpa only [add_mul, mul_assoc, show f.coeff i.castSucc * (z * t) = 0 by
        simpa only [mul_assoc] using hfi, mul_zero, add_zero] using hz'
    apply detect (e.coeff last)
    intro f hp hf r s hcancel
    have h := ih _ hshort (shorten f e r s hcancel)
    change ((r * f.coeff last) * e.rhs + s * f.rhs) * t = 0 at h
    simpa only [add_mul, mul_assoc, hp, mul_zero, add_zero] using h

private def coefficientRow {f g : R[X]} (hfg : f * g = 0) (k : ℕ) :
    Row (fun j : Fin g.natDegree => g.coeff (j.val + 1)) (g.coeff 0) where
  coeff j := if j.val + 1 ≤ k then f.coeff (k - (j.val + 1)) else 0
  rhs := -f.coeff k
  equation := by
    have hg : g = C (g.coeff 0) +
        ∑ j : Fin g.natDegree, C (g.coeff (j.val + 1)) * X ^ (j.val + 1) := by
      conv_lhs => rw [g.as_sum_range_C_mul_X_pow, Finset.sum_range_succ']
      rw [Fin.sum_univ_eq_sum_range (fun j => C (g.coeff (j + 1)) * X ^ (j + 1))]
      simp [add_comm]
    have hg' : f * (C (g.coeff 0) +
        ∑ j : Fin g.natDegree, C (g.coeff (j.val + 1)) * X ^ (j.val + 1)) = 0 := by
      rw [← hg, hfg]
    have hs := congrArg (fun p : R[X] => p.coeff k) hg'
    change ((f * _) : R[X]).coeff k = (0 : R[X]).coeff k at hs
    simp only [mul_add, Finset.mul_sum, coeff_add, coeff_mul_C, finsetSum_coeff, coeff_zero,
      ← mul_assoc, coeff_mul_X_pow'] at hs
    rw [neg_mul, eq_neg_iff_add_eq_zero]
    rw [add_comm]
    convert hs using 2
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- With the principal left Ikeda–Nakayama identity, even the principal left ideal generated
by the right factor's constant coefficient contains a nonzero common right annihilator. -/
theorem exists_mul_coeff_zero (hsc : P_32 R) (hin : PrincipalLeftIN R) {f g : R[X]}
    (hg : g.coeff 0 ≠ 0) (hfg : f * g = 0) :
    ∃ u : R, u * g.coeff 0 ≠ 0 ∧ f * C (u * g.coeff 0) = 0 := by
  by_contra! h
  let b := g.coeff 0
  have hzero (u : R) (hu : ∀ j, f.coeff j * (u * b) = 0) : u * b = 0 := by
    by_contra hne
    apply h u hne
    ext j
    simpa only [coeff_mul_C, coeff_zero] using hu j
  have threshold (k : ℕ) (u : R) (hu : ∀ j, k ≤ j → f.coeff j * (u * b) = 0) :
      u * b = 0 := by
    induction k generalizing u with
    | zero => exact hzero u fun j => hu j (Nat.zero_le j)
    | succ k ih =>
      have hdiag (z : R) (hz : f.coeff k * (z * (u * b)) = 0) : z * (u * b) = 0 := by
        rw [← mul_assoc z u b]
        apply ih
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hj
        · simpa only [mul_assoc] using hz
        · simpa only [mul_assoc] using hsc _ _ (hu j hj) z
      have ht : ∀ x : R, x * b = 0 → x * (u * b) = 0 := fun x hx => by
        simpa only [mul_assoc] using hsc _ _ hx u
      have he := triangular hsc hin (t := u * b) (b := b) _ (by
        intro i z hz
        apply hdiag z
        have hrow := hz (coefficientRow hfg (k + i.val + 1)) (by
          change (-f.coeff (k + i.val + 1)) * (u * b) = 0
          rw [neg_mul, hu _ (by omega), neg_zero]) (by
          intro j hj
          change (if j.val + 1 ≤ k + i.val + 1 then
            f.coeff (k + i.val + 1 - (j.val + 1)) else 0) * (u * b) = 0
          have hj' : j.val < i.val := hj
          rw [ite_eq_left (by omega), hu _ (by omega)])
        change (if i.val + 1 ≤ k + i.val + 1 then
          f.coeff (k + i.val + 1 - (i.val + 1)) else 0) * (z * (u * b)) = 0 at hrow
        rw [ite_eq_left (by omega), show k + i.val + 1 - (i.val + 1) = k by omega] at hrow
        exact hrow) (coefficientRow hfg k) ht
      apply ih u
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj
      · change (-f.coeff k) * (u * b) = 0 at he
        simpa only [neg_mul, neg_eq_zero] using he
      · exact hu j hj
  exact hg (by simpa only [one_mul] using
    (threshold (f.natDegree + 1) 1 (fun j hj => by
      rw [coeff_eq_zero_of_natDegree_lt hj, zero_mul])))

private theorem right_annihilator (hsc : P_32 R) (hin : PrincipalLeftIN R) {f g : R[X]}
    (hg : g ≠ 0) (hfg : f * g = 0) :
    ∃ r : R, r ≠ 0 ∧ f * C r = 0 := by
  suffices ∀ n : ℕ, ∀ g : R[X], g.natDegree = n → g ≠ 0 → f * g = 0 →
      ∃ r : R, r ≠ 0 ∧ f * C r = 0 by
    exact this g.natDegree g rfl hg hfg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hn hg hfg
    by_cases h0 : g.coeff 0 = 0
    · have hdecomp : g.divX * X = g := by simpa [h0] using g.divX_mul_X_add
      have hg' : g.divX ≠ 0 := fun hz => hg (by rw [← hdecomp, hz, zero_mul])
      have hpos : 0 < g.natDegree := by
        by_contra! hle
        exact hg (by rw [eq_C_of_natDegree_le_zero hle, h0, map_zero])
      have hdeg : g.divX.natDegree < n := by
        rw [← hn, natDegree_divX_eq_natDegree_tsub_one]
        omega
      exact ih _ hdeg _ rfl hg' (mul_X_pow_eq_zero (n := 1) (by rwa [pow_one, mul_assoc, hdecomp]))
    · obtain ⟨u, hu, hf⟩ := exists_mul_coeff_zero hsc hin h0 hfg
      exact ⟨_, hu, hf⟩

end IkedaNakayamaMcCoy

open Polynomial MulOpposite

variable {R : Type*} [Ring R]

/-- Semicommutative left Ikeda–Nakayama rings are right McCoy. -/
@[dart_ring_theorem]
theorem T_102309 : P_32 R ∧ P_106.left R → P_156.right R := by
  rintro ⟨hsc, hin⟩ F G hF _ hFG
  let E := Polynomial.opRingEquiv R
  let f := (E.symm G).unop
  let g := (E.symm F).unop
  have hg : g ≠ 0 := by simpa [g, E] using hF
  have hfg : f * g = 0 := by
    simp [f, g, ← unop_mul, ← map_mul, hFG]
  obtain ⟨r, hr, hfr⟩ := IkedaNakayamaMcCoy.right_annihilator hsc
    (IkedaNakayamaMcCoy.principal_of_left hin) hg hfg
  refine ⟨op r, by simpa using hr, ?_⟩
  apply E.symm.injective
  simp only [map_mul, E, opRingEquiv_symm_C, unop_op, map_zero]
  change op (C r) * op f = 0
  rw [← op_mul, hfr, op_zero]

/-- Semicommutative right Ikeda–Nakayama rings are left McCoy. -/
theorem T_102309_left : P_32 R ∧ P_106.right R → P_156.left R :=
  fun ⟨hsc, hin⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_102309 (R := Rᵐᵒᵖ) ⟨P_32.symmetric hsc, hin⟩)

end DartLean
