module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import Mathlib.Algebra.Group.Units.Opposite

@[expose] public section

universe u

namespace DartLean

/-! # `T_100667` — reversible ∧ left UGP ⟹ right UGP

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
Let `R` be reversible (`x y = 0 ⟹ y x = 0`), hence semicommutative (`x y = 0 ⟹ x r y = 0`).  Let
`a R = b R`, say `a = b s` and `b = a t`.  Then `a (1 - t s) = 0`, so `a t (1 - t s) = 0`, i.e.
`b (1 - t s) = 0`, so `(1 - t s) b = 0` and `t s b = b`.  Hence `R (s b) = R b`, and left UGP gives
a unit `u` with `s b = u b`.  So `(s - u) b = 0`, `b (s - u) = 0`, and `a = b s = b u`.

Reversibility is used only through `l(x) = r(x)`; reduced and symmetric rings are covered.  With
the mirror, a reversible ring is left UGP iff it is right UGP.
-/

namespace T100667

variable {R : Type u} [Ring R]

/-- Right UGP spelled in `R`: `a R = b R ⟹ a = b u` for a unit `u`. -/
theorem P_157_right_of_forall
    (h : ∀ a b s t : R, a = b * s → b = a * t → ∃ u : R, IsUnit u ∧ a = b * u) :
    P_157.right R := by
  intro a b hab
  have ha : a ∈ {x : Rᵐᵒᵖ | ∃ r, x = r * a} := ⟨1, by simp⟩
  have hb : b ∈ {x : Rᵐᵒᵖ | ∃ r, x = r * b} := ⟨1, by simp⟩
  rw [hab] at ha
  rw [← hab] at hb
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  obtain ⟨u, hu, hau⟩ := h a.unop b.unop s.unop t.unop
    (by rw [hs]; rfl) (by rw [ht]; rfl)
  refine ⟨MulOpposite.op u, hu.op, MulOpposite.unop_injective ?_⟩
  rw [hau]
  rfl

/-- The core computation, in elementwise form. -/
theorem core (hrev : ∀ x y : R, x * y = 0 → y * x = 0)
    (hL : ∀ a b : R, {x : R | ∃ r : R, x = r * a} = {x : R | ∃ r : R, x = r * b} →
      ∃ u : R, IsUnit u ∧ a = u * b)
    (a b s t : R) (hs : a = b * s) (ht : b = a * t) : ∃ u : R, IsUnit u ∧ a = b * u := by
  have hsc : ∀ x y r : R, x * y = 0 → x * r * y = 0 := fun x y r hxy =>
    hrev _ _ (by rw [← mul_assoc, hrev _ _ hxy, zero_mul])
  have h1 : a * (1 - t * s) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← ht, ← hs, sub_self]
  have h2 : b * (1 - t * s) = 0 := by rw [ht]; exact hsc _ _ t h1
  have h3 : (1 - t * s) * b = 0 := hrev _ _ h2
  have h4 : t * (s * b) = b := by
    rw [← mul_assoc]
    have := h3
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  obtain ⟨u, hu, hsu⟩ := hL (s * b) b (by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * s, by rw [mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * t, by rw [mul_assoc, h4]⟩)
  refine ⟨u, hu, ?_⟩
  have h5 : (s - u) * b = 0 := by rw [sub_mul, hsu, sub_self]
  have h6 : b * (s - u) = 0 := hrev _ _ h5
  rw [mul_sub, sub_eq_zero] at h6
  rw [hs, h6]

end T100667

open T100667

/-- **T_100667**: a reversible left UGP ring is right UGP. -/
@[dart_ring_theorem]
theorem T_100667 {R : Type u} [Ring R] :
    P_35 R ∧ P_157.left R → P_157.right R :=
  fun ⟨h35, h157⟩ => P_157_right_of_forall (core h35 h157)

/-- **T_100667, mirror**: a reversible right UGP ring is left UGP. -/
theorem T_100667_left {R : Type u} [Ring R] (h35 : P_35 R) (h157 : P_157.right R) :
    P_157.left R := by
  intro a b hab
  have ha : a ∈ {x : R | ∃ r, x = r * a} := ⟨1, by simp⟩
  have hb : b ∈ {x : R | ∃ r, x = r * b} := ⟨1, by simp⟩
  rw [hab] at ha
  rw [← hab] at hb
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  -- work in `Rᵐᵒᵖ`, which is reversible and left UGP
  have hrev : ∀ x y : Rᵐᵒᵖ, x * y = 0 → y * x = 0 := P_35.symmetric h35
  obtain ⟨u, hu, hau⟩ := core (R := Rᵐᵒᵖ) hrev (fun a' b' hab' => h157 a' b' hab')
    (MulOpposite.op a) (MulOpposite.op b) (MulOpposite.op s) (MulOpposite.op t)
    (by rw [hs]; rfl) (by rw [ht]; rfl)
  refine ⟨u.unop, hu.unop, ?_⟩
  have := congrArg MulOpposite.unop hau
  simpa using this

end DartLean
