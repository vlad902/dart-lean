module

public import DartLean.Slop.OreExtension.SkewLaurent
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

open SkewMonoidAlgebra Multiplicative

namespace DartLean

namespace SkewLaurent

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k]

/-! # A skew Laurent ring with a twist of infinite order is simple

`isSimpleRing_of_outerTwist`: if no positive power `σⁿ` of the twisting automorphism of
`k[t, t⁻¹; σ]` is the identity on `k`, then the ring is **simple**.

The proof is the classical "shrink the width" argument.  Let `I ≠ ⊥` be a two-sided ideal and
take `f ∈ I \ {0}` of minimal `width`.  Multiplying on the left by the unit `t^(−ord f)` we may
assume `ord f = 0` and `deg f = w = width f`.  If `w = 0` then `f` is a monomial, hence a unit,
and `I = ⊤`.  Otherwise pick `a ∈ k` with `σ^w(a) ≠ a` and form the commutator

  `h = a·f − f·a`,   `cf h m = (a − σᵐ(a))·cf f m`.

Its `m = 0` coefficient dies (`σ⁰ = id`) while its `m = w` coefficient does not, so `h` is a
**nonzero** element of `I` with support in `[1, w]`, i.e. of width `< w` — contradicting
minimality.

The `PROP_000003` cell of `RING_000109` (Cozzens' simple V-domain, `𝔽̄₂[t, t⁻¹; Frobenius]`) is
this theorem plus the fact that the Frobenius `a ↦ a²` of `𝔽̄₂` has infinite order. -/

/-- No positive power of the twisting automorphism is the identity. -/
def OuterTwist (k : Type*) [Field k] [MulSemiringAction (Multiplicative ℤ) k] : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ a : k, sg (n : ℤ) a ≠ a

/-- `cf (a·f) m = a · cf f m`. -/
lemma cf_Cc_mul (a : k) (f : SkewLaurent k) (m : ℤ) : cf (Cc a * f) m = a * cf f m := by
  rw [cf_mul]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro i _ hi
    rw [cf_Cc, ite_eq_right hi, zero_mul]
  · intro h
    have : cf (Cc a : SkewLaurent k) 0 = 0 := by
      by_contra hc
      exact h (mem_zsupp.2 hc)
    rw [cf_Cc, ite_eq_left rfl] at this
    simp [this]

/-- `cf (f·a) m = cf f m · σᵐ(a)`. -/
lemma cf_mul_Cc (f : SkewLaurent k) (a : k) (m : ℤ) : cf (f * Cc a) m = cf f m * sg m a := by
  rw [cf_mul]
  rw [Finset.sum_eq_single m]
  · simp
  · intro i _ hi
    have : cf (Cc a : SkewLaurent k) (m - i) = 0 := by
      rw [cf_Cc, ite_eq_right (by omega)]
    rw [this, sg_zero_eq, mul_zero]
  · intro h
    have : cf f m = 0 := by
      by_contra hc
      exact h (mem_zsupp.2 hc)
    rw [this, zero_mul]

/-- **A skew Laurent ring over a field whose twist has infinite order is simple.** -/
theorem isSimpleRing_of_outerTwist (h : OuterTwist k) : IsSimpleRing (SkewLaurent k) := by
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left]
  intro hI
  obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n : ℕ, ∃ y : SkewLaurent k, y ∈ I ∧ y ≠ 0 ∧ width y = n :=
    ⟨width x, x, hxI, hx0', rfl⟩
  set w : ℕ := Nat.find hex with hw
  obtain ⟨f, hfI, hf0, hfw⟩ := Nat.find_spec hex
  replace hfw : width f = w := hfw.trans hw.symm
  -- normalise: `g = t^(−ord f) · f` has `ord g = 0` and `deg g = w`
  set g : SkewLaurent k := T (-(ord f)) * f with hgdef
  have hT0 : (T (-(ord f)) : SkewLaurent k) ≠ 0 := T_ne_zero _
  have hg0 : g ≠ 0 := mul_ne_zero hT0 hf0
  have hgI : g ∈ I := I.mul_mem_left _ _ hfI
  have hwidthT : width (T (-(ord f)) : SkewLaurent k) = 0 := by
    rw [T_def]; exact width_single one_ne_zero _
  have hgw : width g = w := by
    rw [hgdef, width_mul hT0 hf0, hwidthT, zero_add, hfw]
  have hordg : ord g = 0 := by rw [hgdef, ord_mul hT0 hf0, ord_T]; omega
  have hdegg : deg g = (w : ℤ) := by
    have h1 := ord_le_deg hf0
    have h2 : ((width f : ℤ)) = deg f - ord f := by
      simp only [width]; omega
    have h3 : ((w : ℕ) : ℤ) = deg f - ord f := by rw [← hfw]; exact h2
    rw [hgdef, deg_mul hT0 hf0, deg_T]; omega
  rcases Nat.eq_zero_or_pos w with hw0 | hwpos
  · -- width `0`: `g` is a monomial, hence a unit
    have : IsUnit g := isUnit_of_width_eq_zero hg0 (by rw [hgw, hw0])
    obtain ⟨u, hu⟩ := this
    refine TwoSidedIdeal.one_mem_iff I |>.mp ?_
    have : (↑u⁻¹ : SkewLaurent k) * g = 1 := by rw [← hu]; exact u.inv_mul
    exact this ▸ I.mul_mem_left _ _ hgI
  · -- width `≥ 1`: the commutator has strictly smaller width
    exfalso
    obtain ⟨a, ha⟩ := h w hwpos
    set c : SkewLaurent k := Cc a * g - g * Cc a with hc
    have hcI : c ∈ I := I.sub_mem (I.mul_mem_left _ _ hgI) (I.mul_mem_right _ _ hgI)
    have hcf : ∀ m : ℤ, cf c m = (a - sg m a) * cf g m := by
      intro m
      rw [hc, cf_sub, cf_Cc_mul, cf_mul_Cc, sub_mul]
      ring
    have hgsupp : SuppIn g 0 (w : ℤ) := by
      have := suppIn_self hg0
      rwa [hordg, hdegg] at this
    have hcsupp : SuppIn c 0 (w : ℤ) := by
      intro m hm
      refine hgsupp m ?_
      intro hz
      rw [hcf m, hz, mul_zero] at hm
      exact hm rfl
    have hc0 : cf c 0 = 0 := by rw [hcf 0, sg_zero, sub_self, zero_mul]
    have hcw : cf c (w : ℤ) ≠ 0 := by
      rw [hcf (w : ℤ)]
      refine mul_ne_zero (sub_ne_zero.mpr fun hz => ha hz.symm) ?_
      have := cf_deg_ne_zero hg0
      rwa [hdegg] at this
    have hcne : c ≠ 0 := fun hz => hcw (by rw [hz]; simp)
    have hdegc : deg c ≤ (w : ℤ) := hcsupp.deg_le hcne
    have hordc : 1 ≤ ord c := by
      have h1 : 0 ≤ ord c := hcsupp.le_ord hcne
      have h2 : ord c ≠ 0 := by
        intro hz
        exact cf_ord_ne_zero hcne (by rw [hz, hc0])
      omega
    have : width c < w := by
      simp only [width]
      omega
    exact Nat.find_min hex this ⟨c, hcI, hcne, rfl⟩

end SkewLaurent

end DartLean
