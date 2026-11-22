module

public import DartLean.Slop.RingProperties.P_47.Def
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

/-! # Purely infinite simple rings are exchange rings

P. Ara, *The exchange property for purely infinite simple rings*, Proc. Amer. Math. Soc. **132**
(2004), 2543–2547, Theorem 1.1.  Only the "1-simple" condition `∀ c ≠ 0, ∃ s t, s * c * t = 1` is
used (it already forces simplicity, and division rings satisfy it and are exchange too), so the
lemma below is stated under that hypothesis alone.

Right-handed version of Ara's argument, matching DART's (right) exchange condition `P_47`: for
`a + b = 1` with `c = a * b = b * a ≠ 0`, take `s c t = 1`; then `g = c t s` is an idempotent in
`aR ∩ bR` with `s g (c t) = 1`, and `e = g + (1 - g) a s g` is an idempotent in `aR` with
`eR + bR = R` (since `e (c t) = g (c t) + (1 - g) a`).  Nicholson's step (W. K. Nicholson,
*Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229** (1977), Prop. 1.1)
then turns `1 = e r + b s'` into the idempotent `f = e + e r (1 - e) ∈ aR` with
`1 - f = b s' (1 - e) ∈ bR`. -/

namespace PurelyInfiniteExchange

variable {R : Type*} [Ring R]

/-- Nicholson's step: an idempotent `e ∈ aR` with `eR + bR = R` gives exchange witnesses. -/
theorem exchange_of_idem {a b e r₁ r s : R} (he : e * e = e) (her : e = a * r₁)
    (hsum : e * r + b * s = 1) :
    ∃ r' s' : R, IsIdempotentElem (a * r') ∧ IsIdempotentElem (b * s') ∧
      a * r' + b * s' = 1 := by
  refine ⟨r₁ * (1 + r * (1 - e)), s * (1 - e), ?_, ?_, ?_⟩
  · have h : a * (r₁ * (1 + r * (1 - e))) = e + e * r * (1 - e) := by
      rw [← mul_assoc, ← her]; noncomm_ring
    rw [IsIdempotentElem, h]
    have h1 : (e + e * r * (1 - e)) * (e + e * r * (1 - e))
        = e * e + e * e * r * (1 - e) + e * r * (e - e * e) + e * r * (e - e * e) * r * (1 - e) := by
      noncomm_ring
    rw [h1, he, sub_self]
    simp
  · have hbs : b * s = 1 - e * r := eq_sub_of_add_eq' hsum
    have h : b * (s * (1 - e)) = (1 - e * r) * (1 - e) := by rw [← mul_assoc, hbs]
    rw [IsIdempotentElem, h]
    have h1 : (1 - e * r) * (1 - e) * ((1 - e * r) * (1 - e)) - (1 - e * r) * (1 - e)
        = (1 - e * r) * (e * e - e) * r * (1 - e) - (1 - e * r) * (e - e * e) := by
      noncomm_ring
    rw [he, sub_self] at h1
    simp only [mul_zero, zero_mul, sub_zero] at h1
    exact sub_eq_zero.mp h1
  · have hbs : b * s = 1 - e * r := eq_sub_of_add_eq' hsum
    rw [← mul_assoc, ← her, ← mul_assoc, hbs]
    noncomm_ring

/-- **Ara 2004, Theorem 1.1**: a ring in which every nonzero element `c` has `s c t = 1` is an
exchange ring. -/
theorem P_47_of_forall_exists_mul_mul_eq_one
    (h : ∀ c : R, c ≠ 0 → ∃ s t : R, s * c * t = 1) : P_47 R := by
  intro a b hab
  have hb : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb
  by_cases hc : a * (1 - a) = 0
  · refine ⟨1, 1, ?_, ?_, by rw [mul_one, mul_one, add_sub_cancel]⟩
    · rw [mul_one, IsIdempotentElem]
      have : a * (1 - a) = a - a * a := by noncomm_ring
      rw [this, sub_eq_zero] at hc
      exact hc.symm
    · rw [mul_one, IsIdempotentElem]
      have : (1 - a) * (1 - a) = 1 - a - a * (1 - a) := by noncomm_ring
      rw [this, hc, sub_zero]
  · obtain ⟨s, t, hst⟩ := h _ hc
    set c := a * (1 - a) with hcdef
    have hcb : c = (1 - a) * a := by rw [hcdef]; noncomm_ring
    set g := c * t * s with hg
    have hgg : g * g = g := by
      rw [hg, show c * t * s * (c * t * s) = c * t * (s * c * t) * s by noncomm_ring, hst,
        mul_one]
    have hsg : s * g * (c * t) = 1 := by
      rw [hg, show s * (c * t * s) * (c * t) = (s * c * t) * (s * c * t) by noncomm_ring, hst,
        mul_one]
    set e := g + (1 - g) * a * s * g with hedef
    have hee : e * e = e := by
      have h1 : e * e = e + (g * g - g) - (g * g - g) * a * s * g
          + (1 - g) * a * s * (g * g - g) - (1 - g) * a * s * (g * g - g) * a * s * g := by
        rw [hedef]; noncomm_ring
      rw [h1, hgg, sub_self]
      simp
    have her : e = a * ((1 - a) * t * s + s * g - (1 - a) * t * s * a * s * g) := by
      rw [hedef, hg, hcdef]; noncomm_ring
    -- `e (c t) = g (c t) + (1 - g) a`
    have hect : e * (c * t) = g * (c * t) + (1 - g) * a := by
      rw [hedef, show (g + (1 - g) * a * s * g) * (c * t)
          = g * (c * t) + (1 - g) * a * (s * g * (c * t)) by noncomm_ring, hsg, mul_one]
    -- `1 = e (c t) + (1 - a) (stuff)`
    have hsum : e * (c * t) + (1 - a) * (1 - a * t * s * c * t + a * t * s * a) = 1 := by
      rw [hect, hg, hcb]; noncomm_ring
    exact PurelyInfiniteExchange.exchange_of_idem hee her hsum

end PurelyInfiniteExchange

end DartLean
