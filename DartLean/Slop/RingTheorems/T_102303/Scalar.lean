module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_156.Def

@[expose] public section

/-! # Cyclic generator decisions in left principally injective left McCoy rings -/

namespace DartLean.PrincipallyInjectiveMcCoy

open Polynomial

variable {R : Type*} [Ring R]

/-- Right multiplication by an element preserves the given generator's principal right ideal. -/
def Generates (b a : R) : Prop := ∃ d : R, b * a * d = b

theorem Generates.translate {b a : R} (h : Generates b a) (l : R) :
    Generates (l * b) a := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, by rw [mul_assoc l b a, mul_assoc l (b * a) d, hd]⟩

/-- Left principal injectivity separates an element from a principal right ideal. -/
theorem exists_separator (hp : P_95.left R) {v w : R}
    (h : ¬ ∃ d : R, w * d = v) : ∃ l : R, l * w = 0 ∧ l * v ≠ 0 := by
  by_contra! h'
  obtain ⟨d, hd⟩ := (P_95_iff R).mp hp w v h'
  exact h ⟨d, hd.symm⟩

/-- A polynomial pencil forbids a nonzero element killed by a square and fixed by
a right multiple of its base. -/
private theorem eq_zero_of_mul_sq (hm : P_156.left R) {x d h : R}
    (hx : x * d * d = 0) (hh : x * d * h = x) : x = 0 := by
  by_contra hx0
  let f : R[X] := C (x * d) - C x * X
  let g : R[X] := C d + C (1 - d * h) * X
  have hd : d ≠ 0 := by intro h0; apply hx0; simpa [h0] using hh.symm
  have hf : f ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : R[X] => p.coeff 1) hz
    exact hx0 (by simpa [f, coeff_C_mul, coeff_mul_X] using hc)
  have hg : g ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : R[X] => p.coeff 0) hz
    exact hd (by simpa [g, coeff_C_mul] using hc)
  have hx' : x * (1 - d * h) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hh, sub_self]
  have hxd : x * d * (1 - d * h) = x * d := by rw [mul_sub, mul_one, ← mul_assoc, hx, zero_mul, sub_zero]
  have hfg : f * g = 0 := by
    have hxcomm (a : R) : X * C a = C a * X := X_mul_C a
    simp only [f, g, sub_mul, mul_add]
    rw [← mul_assoc (C (x * d)) (C (1 - d * h)) X,
      mul_assoc (C x) X (C d), hxcomm d, ← mul_assoc (C x) (C d) X,
      mul_assoc (C x) X (C (1 - d * h) * X), ← mul_assoc X (C (1 - d * h)) X,
      hxcomm (1 - d * h), mul_assoc (C (1 - d * h)) X X,
      ← mul_assoc (C x) (C (1 - d * h)) (X * X)]
    simp only [← C_mul, hx, hx', hxd, map_zero, zero_mul, sub_zero, sub_add_cancel]
  obtain ⟨l, hl, hlg⟩ := hm f g hf hg hfg
  have hld : l * d = 0 := by
    simpa [g, coeff_C_mul] using congrArg (fun p : R[X] => p.coeff 0) hlg
  have hl' : l * (1 - d * h) = 0 := by
    simpa [g, coeff_C_mul, coeff_mul_X] using congrArg (fun p : R[X] => p.coeff 1) hlg
  exact hl (by simpa [mul_sub, ← mul_assoc, hld] using hl')

theorem generates_of_right_factor (hp : P_95.left R) (hm : P_156.left R)
    {b r s : R} (h : b * r * s = b) : Generates b s := by
  by_contra hbs
  obtain ⟨l, hl, hne⟩ := exists_separator hp (v := b) (w := b * s)
    (fun ⟨d, hd⟩ => hbs ⟨d, hd⟩)
  let x := l * b
  have hx : x * s = 0 := by simpa only [x, mul_assoc] using hl
  have hxs : x * r * s = x := by
    change (l * b) * r * s = l * b
    rw [mul_assoc l b r, mul_assoc l (b * r) s, h]
  exact hne (show x = 0 by
    have hy : x * r * s * s = 0 := by rw [hxs, hx]
    have hy0 := eq_zero_of_mul_sq hm hy (congrArg (· * r) hxs)
    rw [← hxs, hy0, zero_mul])

theorem generates_mul_iff (hp : P_95.left R) (hm : P_156.left R) {b a d : R} :
    Generates b (a * d) ↔ Generates b a ∧ Generates b d := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨d * k, by simpa only [mul_assoc] using hk⟩, ?_⟩
    have hdk : Generates b (d * k) := generates_of_right_factor hp hm
      (r := a) (s := d * k) (by simpa only [mul_assoc] using hk)
    obtain ⟨t, ht⟩ := hdk
    exact ⟨k * t, by simpa only [mul_assoc] using ht⟩
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    by_contra hbad
    obtain ⟨l, hl, hne⟩ := exists_separator hp (v := b) (w := b * (a * d))
      (fun ⟨k, hk⟩ => hbad ⟨k, hk⟩)
    let x := l * b
    have hxad : x * a * d = 0 := by simpa only [x, mul_assoc] using hl
    have hxdy : x * (d * z * a) = x * a := by
      change l * b * (d * z * a) = l * b * a
      rw [mul_assoc, ← mul_assoc b, ← mul_assoc b, hz, mul_assoc]
    have hxx : x * a * y = x := by
      change l * b * a * y = l * b
      rw [mul_assoc l b a, mul_assoc l (b * a) y, hy]
    exact hne (eq_zero_of_mul_sq hm (by rw [hxdy, ← mul_assoc, ← mul_assoc, hxad, zero_mul, zero_mul])
      (by rw [hxdy, hxx]))

/-- An accepted scalar has an accepted right inverse on the cyclic generator. -/
theorem inverse_generates (hp : P_95.left R) (hm : P_156.left R) {b a d : R}
    (h : b * a * d = b) : Generates b d :=
  generates_of_right_factor hp hm h

/-- Either a multiplier generates the same right ideal, or a translate separates it. -/
theorem translate_or_generates (hp : P_95.left R) {b a : R} :
    Generates b a ∨ ∃ l : R, l * b ≠ 0 ∧ (l * b) * a = 0 := by
  by_cases h : Generates b a
  · exact Or.inl h
  · obtain ⟨l, hz, hne⟩ := exists_separator hp (v := b) (w := b * a) h
    exact Or.inr ⟨l, hne, by simpa only [mul_assoc] using hz⟩

end DartLean.PrincipallyInjectiveMcCoy
