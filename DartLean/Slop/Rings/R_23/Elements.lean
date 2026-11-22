module

public import DartLean.Slop.Rings.R_23.Def
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import DartLean.Slop.Framework.ZMod

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # The two nilpotents `x`, `y` of `RING_000023 = 𝔽₂[x, y]/(x, y)²`

`R_23` is the eight-element local ring with maximal ideal `𝔪 = (x, y)` and `𝔪² = 0`.  This file
records the classes of `x` and `y`, their separation (via the square-zero extension
`𝔽₂ ⋉ 𝔽₂²` of `Def.lean`), and the resulting description of principal ideals: a *square-zero*
element `u` (i.e. `ev_23 u = 0`) generates the two-element ideal `{0, u}`, because
multiplication only sees the residue of the scalar and the residue field is `𝔽₂`.

This is what turns DART's "its lattice of ideals contains the diamond lattice" into a one-line
computation (`P_104`), and what powers the `P_95` refutation. -/

instance : IsNoetherianRing R_23 :=
  isNoetherianRing_of_surjective _ _ π_23 π_23_surjective

/-- Every prime of `R_23` contains the nil maximal ideal `ker ev_23`, so it *is* `ker ev_23`.
Restated here (rather than derived from `R_23_krullDim_eq` in `Dimension.lean`) because
`Dimension.lean` needs `Subsets.lean` (for `R_23_ker_ev_isMaximal`), which needs this file for
its own local ring / Noetherian instances — importing `Dimension.lean` here would create a
cycle. -/
instance : Ring.KrullDimLE 0 R_23 := by
  refine Ring.KrullDimLE.mk₀ fun P hP ↦ ?_
  have hle : RingHom.ker ev_23 ≤ P := by
    intro x hx
    refine hP.mem_of_pow_mem 2 ?_
    rw [pow_two, mul_eq_zero_of_ev_eq_zero (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hx)]
    exact P.zero_mem
  exact (R_23_ker_ev_isMaximal.eq_of_le hP.ne_top hle) ▸ R_23_ker_ev_isMaximal

/-- The class of `x` in `R_23`. -/
noncomputable def x_23 : R_23 := π_23 (X 0)

/-- The class of `y` in `R_23`. -/
noncomputable def y_23 : R_23 := π_23 (X 1)

@[simp] theorem ev_23_x_23 : ev_23 x_23 = 0 := by simp [x_23]

@[simp] theorem ev_23_y_23 : ev_23 y_23 = 0 := by simp [y_23]

theorem toT_23_x_23 : toT_23 x_23 = TrivSqZeroExt.inr (1, 0) := by
  change aevalT_23 (X 0) = _
  simp [aevalT_23]

theorem toT_23_y_23 : toT_23 y_23 = TrivSqZeroExt.inr (0, 1) := by
  change aevalT_23 (X 1) = _
  simp [aevalT_23]

theorem x_23_ne_zero : x_23 ≠ 0 := by
  intro h
  have h1 := congrArg toT_23 h
  rw [toT_23_x_23, map_zero] at h1
  have h2 : ((1, 0) : ZMod 2 × ZMod 2) = 0 := congrArg TrivSqZeroExt.snd h1
  simp [Prod.ext_iff] at h2

theorem y_23_ne_zero : y_23 ≠ 0 := by
  intro h
  have h1 := congrArg toT_23 h
  rw [toT_23_y_23, map_zero] at h1
  have h2 : ((0, 1) : ZMod 2 × ZMod 2) = 0 := congrArg TrivSqZeroExt.snd h1
  simp [Prod.ext_iff] at h2

theorem x_23_ne_y_23 : x_23 ≠ y_23 := by
  intro h
  have h1 := congrArg toT_23 h
  rw [toT_23_x_23, toT_23_y_23] at h1
  have h2 : ((1, 0) : ZMod 2 × ZMod 2) = (0, 1) := congrArg TrivSqZeroExt.snd h1
  simp [Prod.ext_iff] at h2

theorem R_23_not_isReduced : ¬ IsReduced R_23 := fun h ↦
  x_23_ne_zero (h.eq_zero x_23 ⟨2, by
    rw [pow_two]; exact mul_eq_zero_of_ev_eq_zero ev_23_x_23 ev_23_x_23⟩)

theorem R_23_not_isField : ¬ IsField R_23 := fun h ↦
  R_23_not_isReduced (by let := h.toField; infer_instance)

/-- **Multiplication only sees the residue.**  If `𝔪 u = 0` (equivalently `ev_23 u = 0`, since
`𝔪² = 0`), then `r u` is `0` or `u` according to the residue of `r` — the residue field is
`𝔪₂`, so there is no other option. -/
theorem mul_eq_zero_or_eq_of_ev_eq_zero (r : R_23) {u : R_23} (hu : ev_23 u = 0) :
    r * u = 0 ∨ r * u = u := by
  by_cases h : ev_23 r = 0
  · exact Or.inl (mul_eq_zero_of_ev_eq_zero h hu)
  · have h1 : ev_23 (r - 1) = 0 := by
      rw [map_sub, map_one, DartLean.NielsenACCP.zmod2_eq_one h, sub_self]
    have h2 : (r - 1) * u = 0 := mul_eq_zero_of_ev_eq_zero h1 hu
    refine Or.inr ?_
    have h3 : r * u - u = 0 := by rw [← h2]; ring
    exact sub_eq_zero.mp h3

/-- **A nonzero square-zero element is killed exactly by the maximal ideal.** -/
theorem mul_eq_zero_iff_ev_eq_zero {u : R_23} (hu : ev_23 u = 0) (hu0 : u ≠ 0) (r : R_23) :
    r * u = 0 ↔ ev_23 r = 0 := by
  constructor
  · intro hr
    by_contra h
    have h1 : ev_23 (r - 1) = 0 := by
      rw [map_sub, map_one, DartLean.NielsenACCP.zmod2_eq_one h, sub_self]
    have h2 : (r - 1) * u = 0 := mul_eq_zero_of_ev_eq_zero h1 hu
    have h3 : r * u - u = 0 := by rw [← h2]; ring
    rw [hr, zero_sub, neg_eq_zero] at h3
    exact hu0 h3
  · intro h
    exact mul_eq_zero_of_ev_eq_zero h hu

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
