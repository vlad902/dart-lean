module

public import DartLean.Slop.Rings.R_90.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # The elements `x`, `y` of `RING_000090 = ℚ[x, y]/(x², xy)`

`R_90` has `ℚ`-basis `1, x, y, y², y³, …`, with `x² = xy = 0`.  Everything below is read off
the surjection `toPoly_90 : R_90 →+* ℚ[y]` (kernel exactly `(x) = ℚ·x`, `ker_toPoly_90_eq`) and
the evaluation `ev0_90 : R_90 →+* ℚ` at the origin.

The workhorse is `span_x_90_inf_eq_bot`: if `u` survives in `ℚ[y]` and `x u = 0`, then
`(x) ∩ (u) = 0`.  Both `u = y` and `u = x - y` qualify, which is what DART's reasons for
`PROP_000106` (Ikeda–Nakayama) and `PROP_000159` (arithmetical) need. -/

/-- The class of `y` in `R_90`. -/
noncomputable def y_90 : R_90 := π_90 (X 1)

@[simp] theorem toPoly_90_y_90 : toPoly_90 y_90 = Polynomial.X := y_90_toPoly

@[simp] theorem toPoly_90_x_90 : toPoly_90 x_90 = 0 := by
  rw [← RingHom.mem_ker, ker_toPoly_90_eq]
  exact Ideal.mem_span_singleton_self _

@[simp] theorem ev0_90_x_90 : ev0_90 x_90 = 0 := by simp [x_90]

@[simp] theorem x_90_mul_y_90 : x_90 * y_90 = 0 := by
  rw [x_90, y_90, ← map_mul, π_90_eq_zero_iff, I_90]
  exact Ideal.subset_span (by simp)

/-- Membership in `(x)` is exactly death in `ℚ[y]`. -/
theorem mem_span_x_90_iff {z : R_90} : z ∈ Ideal.span {x_90} ↔ toPoly_90 z = 0 := by
  rw [← ker_toPoly_90_eq, RingHom.mem_ker]

theorem ev0_90_eq_zero_of_toPoly_eq_zero {z : R_90} (h : toPoly_90 z = 0) : ev0_90 z = 0 := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (mem_span_x_90_iff.mpr h)
  rw [← hs, map_mul, ev0_90_x_90, mul_zero]

/-- **`(x) ∩ (u) = 0` whenever `u` survives in `ℚ[y]` and `x u = 0`.** -/
theorem span_x_90_inf_eq_bot {u : R_90} (hu : toPoly_90 u ≠ 0) (hxu : x_90 * u = 0) :
    Ideal.span {x_90} ⊓ Ideal.span {u} = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  rw [Submodule.mem_inf, mem_span_x_90_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
  rw [map_mul] at hz1
  have hr : toPoly_90 r = 0 := by
    rcases mul_eq_zero.mp hz1 with h | h
    · exact h
    · exact absurd h hu
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp (mem_span_x_90_iff.mpr hr)
  refine Submodule.mem_bot _ |>.mpr ?_
  calc s * x_90 * u = s * (x_90 * u) := by ring
    _ = 0 := by rw [hxu, mul_zero]

theorem span_x_90_inf_span_y_90 : Ideal.span {x_90} ⊓ Ideal.span {y_90} = ⊥ :=
  span_x_90_inf_eq_bot (by simp [Polynomial.X_ne_zero]) x_90_mul_y_90

theorem span_x_90_inf_span_x_sub_y_90 :
    Ideal.span {x_90} ⊓ Ideal.span {x_90 - y_90} = ⊥ := by
  refine span_x_90_inf_eq_bot ?_ ?_
  · rw [map_sub, toPoly_90_x_90, toPoly_90_y_90, zero_sub, neg_ne_zero]
    exact Polynomial.X_ne_zero
  · rw [mul_sub, x_90_mul_y_90, sub_zero, x_90_sq]

end DartLean
