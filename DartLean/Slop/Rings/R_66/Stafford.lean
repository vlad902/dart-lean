module

public import DartLean.Slop.Rings.R_66.P_70
public import DartLean.Slop.Polynomial.OjangurenSridharan
public import DartLean.Slop.RingTheorems.T_471

@[expose] public section

namespace DartLean

open Polynomial P158

/-! # `M₂(A₁)` is not an IC ring (Stafford)

For the first Weyl algebra `A₁ = R_66 = ℚ⟨x, y⟩/(xy - yx - 1)` (with `x ↦ ∂`, `y ↦ t`), the
elements `Q = x`, `P = y` satisfy `(-y) * x + x * y = 1`, and the left ideal
`L = {g | g * y ∈ A₁ x}` is not principal: it contains `x²` and `yx - 1`, and a generator `g`
would have `x`-order `≤ 1` (from `yx - 1 ∈ A₁ g`), `x`-order `1` and constant leading symbol
(from `x² ∈ A₁ g`), which is incompatible with `g * y ∈ A₁ x` (evaluate the differential-operator
model at `1 ∈ ℚ[t]`: every element of `A₁ x` kills the constants).  Stafford's criterion
`Stafford.not_icMod_two` then shows `A₁²` is not internally cancellable, i.e. `A₁² ≅ A₁ ⊕ L`
with `L ≇ A₁`, so `M₂(A₁)` is not IC (and hence not UGP, by `T_471`), although `A₁` is a domain
and so UGP and IC (`T_578`, `T_471`).

J. T. Stafford, *Module structure of Weyl algebras*, J. London Math. Soc. (2) **18** (1978)
429–442; the example is also in McConnell–Robson, *Noncommutative Noetherian Rings*, 11.1.4. -/

namespace R_66

/-- The differential-operator model of a product ending in `x` kills the constant `1`. -/
theorem rep_mul_x_one (s : R_66) : rep (s * x) 1 = 0 := by
  rw [map_mul, mul_apply_eq_comp, rep_x]
  change rep s (derivative (1 : ℚ[X])) = 0
  rw [derivative_one, map_zero]

theorem rep_Ymap_apply (p f : ℚ[X]) : rep (Ymap p) f = p * f := by
  have h : rep.comp Ymap p = Algebra.lmul ℚ ℚ[X] p := by rw [rep_comp_Ymap]
  exact congrArg (fun φ : Module.End ℚ ℚ[X] => φ f) h

-- `exists_Ymap_of_ady_eq_zero` lives in `R_66/P_70.lean` (imported above).

theorem mul_ne_zero' {a b : R_66} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  have := R_66_isDomain
  exact mul_ne_zero ha hb

/-- **Stafford's non-principal left ideal** `L = {g | g * y ∈ A₁ x}` of the Weyl algebra, in the
form required by `Stafford.not_icMod_two`. -/
theorem stafford_not_principal (g : R_66) (hg : ∃ s, g * y = s * x) :
    ∃ z t : R_66, z * y = t * x ∧ ∀ c, z ≠ c * g := by
  obtain ⟨s, hs⟩ := hg
  have w1 : x ^ 2 * y = (y * x + (2 : ℚ) • 1) * x := by
    rw [x_pow_mul_y, add_mul, smul_mul_assoc, one_mul, pow_two, mul_assoc]; norm_num
  have w2 : (y * x - 1) * y = (y * y) * x := by
    rw [sub_mul, mul_assoc, x_mul_y, mul_add, mul_one, one_mul, mul_assoc]; abel
  by_cases h1 : ∀ c, x ^ 2 ≠ c * g
  · exact ⟨_, _, w1, h1⟩
  by_cases h2 : ∀ c, y * x - 1 ≠ c * g
  · exact ⟨_, _, w2, h2⟩
  exfalso
  simp only [not_forall, not_not] at h1 h2
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  have hx2 : x ^ 2 ≠ 0 := by rw [pow_two]; exact mul_ne_zero' x_ne_zero x_ne_zero
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hd1; exact hx2 hd1
  have hd10 : d1 ≠ 0 := by rintro rfl; rw [zero_mul] at hd1; exact hx2 hd1
  have hyx : y * x - 1 ≠ 0 := by
    intro h
    have := congrArg (fun z => rep z 1) h
    simp only [map_sub, LinearMap.sub_apply, rep_mul_x_one] at this
    simp at this
  have hd20 : d2 ≠ 0 := by rintro rfl; rw [zero_mul] at hd2; exact hyx hd2
  obtain ⟨m, p, hp, hg1, hgm⟩ := exists_symbol hg0
  -- `x`-order of `g` is at most one, from `y * x - 1 = d2 * g`.
  obtain ⟨n2, q2, hq2, h21, h2n⟩ := exists_symbol hd20
  have hyx2 : ((adAlg ℚ y) ^ 2) (y * x - 1) = 0 := by
    rw [map_sub, ady_pow_succ_one 1, sub_zero]
    simpa using ady_pow_monomial 2 1 1
  have hm1 : m ≤ 1 := by
    by_contra hcon
    have key := adAlg_pow_mul (R := ℚ) y n2 m d2 g h21 hg1
    rw [← hd2, ady_pow_eq_zero_of_le hyx2 (by omega), h2n, hgm, ← map_mul] at key
    have hc : ((n2 + m).choose n2 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right n2 m)).ne'
    exact Ymap_ne_zero (mul_ne_zero hq2 hp) ((smul_eq_zero.1 key.symm).resolve_left hc)
  -- evaluating `g * y = s * x` at `1`
  have hev : rep g X = 0 := by
    have := congrArg (fun z => rep z 1) hs
    simp only [rep_mul_x_one] at this
    rw [map_mul, mul_apply_eq_comp, rep_y] at this
    simpa [Top] using this
  rcases Nat.lt_or_ge m 1 with hm0 | hm1'
  · -- order zero: `g = p(y)`, and `rep g X = p * X ≠ 0`
    have hgp : g = Ymap p := by simpa [show m = 0 by omega] using hgm
    rw [hgp, rep_Ymap_apply] at hev
    exact hp ((mul_eq_zero.1 hev).resolve_right X_ne_zero)
  have hm : m = 1 := by omega
  subst hm
  -- order one: `x² = d1 * g` forces the leading symbol of `g` to be a unit
  obtain ⟨n1, q1, hq1, h11, h1n⟩ := exists_symbol hd10
  have key := adAlg_pow_mul (R := ℚ) y n1 1 d1 g h11 hg1
  rw [← hd1, h1n, hgm, ← map_mul] at key
  have hne : Ymap (q1 * p) ≠ 0 := Ymap_ne_zero (mul_ne_zero hq1 hp)
  have hunit : IsUnit p := by
    rcases Nat.lt_or_ge n1 2 with hn | hn
    · interval_cases n1
      · -- `ad y (x²) = -2 x` would be in `ℚ[y]`
        have hx1 : ((adAlg ℚ y) ^ 1) (x ^ 2) = (-2 : ℚ) • x := by
          have := ady_pow_monomial 1 0 2
          norm_num at this
          simpa using this
        rw [hx1] at key
        have := congrArg (fun z => rep z 1) key
        simp only [map_smul, LinearMap.smul_apply, rep_x, rep_Ymap_apply, mul_one] at this
        change (-2 : ℚ) • derivative (1 : ℚ[X]) = _ at this
        rw [derivative_one, smul_zero] at this
        exfalso
        simp only [Nat.choose_zero_right, Nat.cast_one, one_smul] at this
        exact mul_ne_zero hq1 hp this.symm
      · have hx2' : ((adAlg ℚ y) ^ 2) (x ^ 2) = (2 : ℚ) • 1 := by
          simpa using ady_pow_x_pow 2
        rw [hx2'] at key
        norm_num at key
        have h1' : Ymap (q1 * p) = Ymap 1 := by rw [map_one, map_mul, ← key]
        exact IsUnit.of_mul_eq_one_right q1 (Ymap_injective h1')
    · exfalso
      rw [ady_pow_eq_zero_of_le (ady_pow_succ_x_pow 2) (by omega)] at key
      have hc : ((n1 + 1).choose n1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right n1 1)).ne'
      exact hne ((smul_eq_zero.1 key.symm).resolve_left hc)
  obtain ⟨c, hc, hcp⟩ := Polynomial.isUnit_iff.1 hunit
  have hc0 : c ≠ 0 := hc.ne_zero
  -- `g + c • x` commutes with `y`, hence lies in `ℚ[y]`
  have had : adAlg ℚ y (g + c • x) = 0 := by
    rw [map_add, map_smul, ady_x, ← pow_one (adAlg ℚ y), hgm, ← hcp]
    simp [Ymap, Algebra.smul_def]
  obtain ⟨r, hr⟩ := exists_Ymap_of_ady_eq_zero had
  have hgr : g = Ymap r - c • x := by rw [← hr]; abel
  rw [hgr, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, rep_Ymap_apply,
    rep_x] at hev
  change r * X - c • derivative (X : ℚ[X]) = 0 at hev
  have := congrArg (fun f : ℚ[X] => f.coeff 0) hev
  exact hc0 (by simpa using this)

/-- **`A₁²` is not internally cancellable** (Stafford). -/
theorem not_icMod_two : ¬ ICMod R_66 (Fin 2 → R_66) :=
  Stafford.not_icMod_two y x (-y) x (by rw [neg_mul, ← sub_eq_neg_add, rel])
    stafford_not_principal

end R_66

/-- **`M₂(A₁)` is not an IC ring** (Stafford), for `A₁ = R_66` the first Weyl algebra. -/
theorem not_P_158_matrix_R_66 : ¬ P_158 (Matrix (Fin 2) (Fin 2) R_66) := fun h =>
  R_66.not_icMod_two ((ic_matrix_iff_icMod 2).1 h)

/-- **`M₂(A₁)` is not a (left) UGP ring**: UGP implies IC (`T_471`). -/
theorem not_P_157_left_matrix_R_66 : ¬ P_157.left (Matrix (Fin 2) (Fin 2) R_66) := fun h =>
  not_P_158_matrix_R_66 (T_471 h)

end DartLean
