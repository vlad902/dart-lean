module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Rings.R_30.Def
public import DartLean.Slop.Annihilators.McCoyTools
public import DartLean.Slop.Rings.R_26.R30Hom

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000030` is not right McCoy (`PROP_000156`)

Camillo–Nielsen's polynomials `f = E₁₁ + E₁₂ t`, `g = E₂₂ - E₁₂ t` satisfy `f g = 0`, but a
`r` with `f r = 0` has `E₁₁ r = 0` (so `a = m = 0`) and `E₁₂ r = b E₁₂ = 0` (so `b = 0`).  The
right-handed statement is the left-handed one over `R_30ᵐᵒᵖ`. -/

/-- `RING_000030` is not right McCoy. -/
@[dart_ring_property]
theorem not_P_156_right_R_30 : ¬ P_156.right R_30 := by
  intro h
  set e11 : R_30ᵐᵒᵖ := MulOpposite.op (R_30.mk 1 0 0) with he11
  set e22 : R_30ᵐᵒᵖ := MulOpposite.op (R_30.mk 0 1 0) with he22
  set e12 : R_30ᵐᵒᵖ := MulOpposite.op (R_30.mk 0 0 1) with he12
  have m1 : e22 * e11 = 0 := by
    rw [he22, he11, ← MulOpposite.op_mul]
    simp [R_30.mk_mul_mk]
  have m2 : e22 * e12 = e12 := by
    rw [he22, he12, ← MulOpposite.op_mul]
    simp [R_30.mk_mul_mk]
  have m3 : e12 * e11 = e12 := by
    rw [he12, he11, ← MulOpposite.op_mul]
    simp [R_30.mk_mul_mk]
  have m4 : e12 * e12 = 0 := by
    rw [he12, ← MulOpposite.op_mul]
    simp [R_30.mk_mul_mk]
  have e12ne : e12 ≠ 0 := by
    intro h0
    have := congrArg MulOpposite.unop h0
    rw [he12, MulOpposite.unop_op, MulOpposite.unop_zero, ← R_30.mk_zero,
      R_30.mk_eq_mk_iff] at this
    simp at this
  have e11ne : e11 ≠ 0 := by
    intro h0
    have := congrArg MulOpposite.unop h0
    rw [he11, MulOpposite.unop_op, MulOpposite.unop_zero, ← R_30.mk_zero,
      R_30.mk_eq_mk_iff] at this
    simp at this
  set f : (R_30ᵐᵒᵖ)[X] := C e22 - C e12 * X with hf
  set g : (R_30ᵐᵒᵖ)[X] := C e11 + C e12 * X with hg
  have hX : ∀ a : R_30ᵐᵒᵖ, X * C a = C a * X := fun a => X_mul_C a
  have hf0 : f ≠ 0 := fun h0 => e12ne (by
    have := congrArg (·.coeff 1) h0
    simpa [f, coeff_one] using this)
  have hg0 : g ≠ 0 := fun h0 => e12ne (by
    have := congrArg (·.coeff 1) h0
    simpa [g, coeff_one] using this)
  have hfg : f * g = 0 := by
    have hXu : X * (C e12 * X) = C e12 * (X * X) := by rw [← mul_assoc, hX, mul_assoc]
    calc f * g = C (e22 * e11) + C (e22 * e12 - e12 * e11) * X - C (e12 * e12) * X * X := by
          simp only [f, g, mul_add, sub_mul, C_mul, C_sub, mul_assoc, hX, hXu]
          abel
      _ = 0 := by rw [m1, m2, m3, m4, sub_self]; simp
  obtain ⟨r, hr, hrg⟩ := h f g hf0 hg0 hfg
  have c0 : r * e11 = 0 := by simpa [g, coeff_one] using congrArg (·.coeff 0) hrg
  have c1 : r * e12 = 0 := by simpa [g, coeff_one] using congrArg (·.coeff 1) hrg
  apply hr
  obtain ⟨a, b, n, hρ⟩ := R_30.exists_mk r.unop
  have d0 := congrArg MulOpposite.unop c0
  have d1 := congrArg MulOpposite.unop c1
  rw [he11, MulOpposite.unop_mul, MulOpposite.unop_op, hρ, R_30.mk_mul_mk,
    MulOpposite.unop_zero, ← R_30.mk_zero, R_30.mk_eq_mk_iff] at d0
  rw [he12, MulOpposite.unop_mul, MulOpposite.unop_op, hρ, R_30.mk_mul_mk,
    MulOpposite.unop_zero, ← R_30.mk_zero, R_30.mk_eq_mk_iff] at d1
  simp at d0 d1
  apply MulOpposite.unop_injective
  rw [hρ, MulOpposite.unop_zero, ← R_30.mk_zero, R_30.mk_eq_mk_iff]
  simp [d0, d1]


/-- **`RING_000030` is left McCoy** (`PROP_000156`).  Read off the diagonal entries (`ℤ[t]`, `F₂[t]`
domains): if `g₁₁ = 0` then `r = 2E₁₁` kills `g` on the left, if `g₂₂ = 0` then `r = E₁₂` does;
otherwise `f` is strictly upper triangular and `McCoy.coeff_vanish` forces `f = 0`. -/
@[dart_ring_property]
theorem P_156_left_R_30 : P_156.left R_30 := by
  intro f g hf hg hfg
  -- the `(1,1)`-entries
  have hZ : f.map R_30.toInt * g.map R_30.toInt = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  by_cases hgZ : g.map R_30.toInt = 0
  · refine ⟨R_30.mk 2 0 0, fun h => by simpa using (R_30.mk_eq_mk_iff.mp
      (h.trans R_30.mk_zero.symm)).1, ?_⟩
    ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    have hi : R_30.toInt (g.coeff i) = 0 := by
      rw [← Polynomial.coeff_map, hgZ, Polynomial.coeff_zero]
    rw [R_30.toInt_apply'] at hi
    rw [R_30.mk_mul, hi, ← R_30.mk_zero, R_30.mk_eq_mk_iff]
    refine ⟨by ring, by ring, ?_⟩
    have : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [this]; ring
  by_cases hgB : ∀ j, R_30.toB (g.coeff j) = 0
  · refine ⟨R_30.mk 0 0 1, fun h => by simpa using (R_30.mk_eq_mk_iff.mp
      (h.trans R_30.mk_zero.symm)).2.2, ?_⟩
    ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    have hi := hgB i
    rw [R_30.toB_apply] at hi
    rw [R_30.mk_mul, hi, ← R_30.mk_zero, R_30.mk_eq_mk_iff]
    refine ⟨by ring, by ring, ?_⟩
    push_cast; ring
  exfalso
  push Not at hgB
  obtain ⟨j₁, hj₁⟩ := hgB
  have hfZ : f.map R_30.toInt = 0 := (mul_eq_zero.mp hZ).resolve_right hgZ
  have hgB' : g.map R_30.toB ≠ 0 := fun h => hj₁ (by rw [← Polynomial.coeff_map, h,
    Polynomial.coeff_zero])
  have hfB : f.map R_30.toB = 0 := by
    have : f.map R_30.toB * g.map R_30.toB = 0 := by
      rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
    exact (mul_eq_zero.mp this).resolve_right hgB'
  have hP : ∀ i, R_30.toInt (f.coeff i) = 0 ∧ R_30.toB (f.coeff i) = 0 := fun i =>
    ⟨by rw [← Polynomial.coeff_map, hfZ, Polynomial.coeff_zero],
      by rw [← Polynomial.coeff_map, hfB, Polynomial.coeff_zero]⟩
  have hvan := McCoy.coeff_vanish R_30.entryHom R_30.toB
    (fun u => R_30.toInt u = 0 ∧ R_30.toB u = 0)
    (fun u s hu => by
      obtain ⟨hu1, hu2⟩ := hu
      rw [R_30.entryHom_apply, R_30.entryHom_apply, R_30.mul_eq, R_30.entry_mk]
      rw [R_30.toInt_apply'] at hu1
      rw [R_30.toB_apply] at hu2
      rw [hu1, R_30.toB_apply]
      push_cast; ring)
    hP hfg hj₁
  apply hf
  ext i
  rw [Polynomial.coeff_zero]
  obtain ⟨h1, h2⟩ := hP i
  have h3 := hvan i
  rw [R_30.toInt_apply'] at h1
  rw [R_30.toB_apply] at h2
  rw [R_30.entryHom_apply] at h3
  rw [← R_30.mk_fst_entry (f.coeff i), h1, h2, h3, R_30.mk_zero]

end DartLean
