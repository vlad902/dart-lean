module

public import DartLean.Slop.Rings.R_90.Elements
public import DartLean.Slop.Rings.R_90.P_1
public import DartLean.Slop.RingProperties.P_157.Def

@[expose] public section

namespace DartLean

/-! # `RING_000090 = ℚ[x, y]/(x², xy)` is a UGP ring (`PROP_000157`)

`R_90 = ℚ[y] ⊕ ℚ·x` with `x² = xy = 0`.  Suppose `R a = R b`, say `a = r b` and `b = s a`.

* If `a` survives in `ℚ[y]` (under `toPoly_90`, `x ↦ 0`), then `toPoly r · toPoly s = 1` in the
  domain `ℚ[y]`, so `toPoly r` is a nonzero constant `k`; then `r - k` lies in the square-zero
  kernel `(x)`, so `r` is a unit.
* If `toPoly a = 0`, then `a = c·x` and `b = e·x` with `c, e ∈ ℚ` (every multiple of `x` is a
  rational multiple of `x`); either `a = b = 0`, or `c, e ≠ 0` and `a = (c/e)·b`.

The criterion used is that the units of each `R/ann(a)` lift.  `R_90` is
commutative, so the right-handed statement DART records is the same. -/

namespace R_90

/-- The constants `ℚ → R_90`. -/
noncomputable abbrev κ : ℚ →+* R_90 := π_90.comp MvPolynomial.C

theorem toPoly_κ (k : ℚ) : toPoly_90 (κ k) = Polynomial.C k := by
  have : toPoly_90.comp κ = Polynomial.C := RingHom.ext_rat _ _
  exact congrArg (fun f : ℚ →+* Polynomial ℚ => f k) this

/-- A unit modulo the square-zero kernel `(x)` is a unit. -/
theorem isUnit_of_isUnit_toPoly {r : R_90} (h : IsUnit (toPoly_90 r)) : IsUnit r := by
  obtain ⟨k, hk, hkr⟩ := Polynomial.isUnit_iff.mp h
  have hnil : IsNilpotent (r - κ k) := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    refine mul_self_eq_zero_of_toPoly_eq_zero ?_
    rw [map_sub, toPoly_κ, hkr, sub_self]
  have hu : IsUnit (κ k) := hk.map κ
  have := hnil.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [add_sub_cancel] at this

theorem ugp (a b : R_90)
    (hab : {x : R_90 | ∃ r : R_90, x = r * a} = {x : R_90 | ∃ r : R_90, x = r * b}) :
    ∃ u : R_90, IsUnit u ∧ a = u * b := by
  obtain ⟨r, hr⟩ : ∃ r : R_90, a = r * b := by
    have : a ∈ {x : R_90 | ∃ r : R_90, x = r * a} := ⟨1, (one_mul a).symm⟩
    rw [hab] at this
    exact this
  obtain ⟨s, hs⟩ : ∃ s : R_90, b = s * a := by
    have : b ∈ {x : R_90 | ∃ r : R_90, x = r * b} := ⟨1, (one_mul b).symm⟩
    rw [← hab] at this
    exact this
  by_cases ha : toPoly_90 a = 0
  · by_cases ha0 : a = 0
    · refine ⟨1, isUnit_one, ?_⟩
      rw [hs, ha0, mul_zero, mul_zero]
    have hb0 : b ≠ 0 := by rintro rfl; exact ha0 (by rw [hr, mul_zero])
    have hb : toPoly_90 b = 0 := by rw [hs, map_mul, ha, mul_zero]
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp (mem_span_x_90_iff.mpr ha)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (mem_span_x_90_iff.mpr hb)
    rw [mul_x_90] at hp hq
    have hc : ev0_90 p ≠ 0 := by
      rintro hc; rw [hc] at hp; exact ha0 (by rw [← hp]; exact C_mul_x_90_eq_zero_iff.mpr rfl)
    have he : ev0_90 q ≠ 0 := by
      rintro he; rw [he] at hq; exact hb0 (by rw [← hq]; exact C_mul_x_90_eq_zero_iff.mpr rfl)
    refine ⟨κ (ev0_90 p / ev0_90 q), (isUnit_iff_ne_zero.mpr (div_ne_zero hc he)).map κ, ?_⟩
    rw [← hp, ← hq, ← mul_assoc]
    change κ (ev0_90 p) * x_90 = κ (ev0_90 p / ev0_90 q) * κ (ev0_90 q) * x_90
    rw [← map_mul, div_mul_cancel₀ _ he]
  · refine ⟨r, isUnit_of_isUnit_toPoly ?_, hr⟩
    have h1 : toPoly_90 a = toPoly_90 r * toPoly_90 s * toPoly_90 a := by
      conv_lhs => rw [hr, hs]
      rw [map_mul, map_mul, mul_assoc]
    have h2 : toPoly_90 r * toPoly_90 s = 1 := by
      have : (toPoly_90 r * toPoly_90 s - 1) * toPoly_90 a = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ha)
    exact IsUnit.of_mul_eq_one _ h2

end R_90

/-- `R_90` is a (left) UGP ring. -/
@[dart_ring_property]
theorem P_157_left_R_90 : P_157.left R_90 := R_90.ugp

/-- **`RING_000090` is a UGP ring** on the right, as DART records; `R_90` is commutative. -/
@[dart_ring_property]
theorem P_157_right_R_90 : P_157.right R_90 :=
  RingProperty.right_of_isMulCommutative P_1_R_90 P_157_left_R_90

end DartLean
