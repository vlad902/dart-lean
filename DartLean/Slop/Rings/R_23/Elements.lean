module

public import DartLean.Slop.Rings.R_23.Def
public import DartLean.Slop.Framework.ZMod

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # The two nilpotents `x`, `y` of `RING_000023 = 𝔽₂[x, y]/(x, y)²`

`R_23` is the eight-element local ring with maximal ideal `𝔪 = (x, y)` and `𝔪² = 0`.  A
*square-zero* element `u` (i.e. `ev_23 u = 0`) generates the two-element ideal `{0, u}`, because
multiplication only sees the residue of the scalar and the residue field is `𝔽₂`. -/

/-- The class of `x` in `R_23`. -/
noncomputable def x_23 : R_23 := π_23 (X 0)

/-- The class of `y` in `R_23`. -/
noncomputable def y_23 : R_23 := π_23 (X 1)

@[simp] theorem ev_23_x_23 : ev_23 x_23 = 0 := by simp [x_23]

@[simp] theorem ev_23_y_23 : ev_23 y_23 = 0 := by simp [y_23]

theorem x_23_ne_zero : x_23 ≠ 0 := MvPolynomialSqZero.mk_X_ne_zero (σ := Fin 2) (R := ZMod 2) 0

theorem y_23_ne_zero : y_23 ≠ 0 := MvPolynomialSqZero.mk_X_ne_zero (σ := Fin 2) (R := ZMod 2) 1

theorem x_23_ne_y_23 : x_23 ≠ y_23 := fun h ↦
  absurd (MvPolynomialSqZero.mk_X_injective (σ := Fin 2) (R := ZMod 2) h) (by decide)

/-- **Multiplication only sees the residue.**  If `ev_23 u = 0`, then `r u` is `0` or `u`
according to the residue of `r` — the residue field is `𝔽₂`, so there is no other option. -/
theorem mul_eq_zero_or_eq_of_ev_eq_zero (r : R_23) {u : R_23} (hu : ev_23 u = 0) :
    r * u = 0 ∨ r * u = u := by
  by_cases h : ev_23 r = 0
  · exact Or.inl (mul_eq_zero_of_ev_eq_zero h hu)
  · have h1 : ev_23 (r - 1) = 0 := by
      rw [map_sub, map_one, DartLean.NielsenACCP.zmod2_eq_one h, sub_self]
    exact Or.inr (sub_eq_zero.mp (by rw [← sub_one_mul]; exact mul_eq_zero_of_ev_eq_zero h1 hu))

/-- **A nonzero square-zero element is killed exactly by the maximal ideal.** -/
theorem mul_eq_zero_iff_ev_eq_zero {u : R_23} (hu : ev_23 u = 0) (hu0 : u ≠ 0) (r : R_23) :
    r * u = 0 ↔ ev_23 r = 0 := by
  refine ⟨fun hr ↦ by_contra fun h ↦ hu0 ?_, fun h ↦ mul_eq_zero_of_ev_eq_zero h hu⟩
  rcases mul_eq_zero_or_eq_of_ev_eq_zero r hu with h' | h'
  · have h1 : ev_23 (r - 1) = 0 := by
      rw [map_sub, map_one, DartLean.NielsenACCP.zmod2_eq_one h, sub_self]
    have h2 := mul_eq_zero_of_ev_eq_zero h1 hu
    rwa [sub_one_mul, hr, zero_sub, neg_eq_zero] at h2
  · exact h'.symm.trans hr

/-- **A square-zero element of `R_23` generates a two-element ideal.** -/
theorem mem_span_singleton_iff_of_ev_eq_zero {u : R_23} (hu : ev_23 u = 0) (z : R_23) :
    z ∈ Ideal.span {u} ↔ z = 0 ∨ z = u := by
  constructor
  · intro hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact mul_eq_zero_or_eq_of_ev_eq_zero r hu
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Ideal.mem_span_singleton_self _

end DartLean
