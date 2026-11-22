module

public import DartLean.Slop.FPF.FPFSemiregularBiregular

@[expose] public section

universe u

namespace DartLean

/-! # Minimal one-sided ideals in reversible rings

Elementwise vocabulary for comparing the left and right socles of a reversible ring
(`a b = 0 ⟹ b a = 0`).

* `ContKasch.IsMinElt k`: `R k` is a minimal left ideal; `DartLean.FPFBireg.IsMinR k`: `k R` is a minimal right
  ideal.
* `isEssential_socle_iff`: the left socle is essential iff every `x ≠ 0` has a left multiple
  `a x` generating a minimal left ideal; `P_101_right_iff` is the right-hand version.
* **Lemma Rev** (`isRMinElt_of_isMinElt`, `isMinElt_of_isRMinElt`): in a reversible ring, `R y`
  is a minimal left ideal iff `y R` is a minimal right ideal.  The left annihilator
  `l(y) = r(y)` is a two-sided ideal; minimality of `R y` says every element outside it is
  left invertible modulo it, hence (as in any ring where all nonzero elements are left
  invertible) right invertible modulo it, which is minimality of `y R`.
-/

namespace RevSocle

open ContKasch

variable {R : Type u} [Ring R]

/-- **Elementwise essential socle**: `soc(_R R)` is essential iff every nonzero `x` has a left
multiple `a x` generating a minimal left ideal. -/
theorem isEssential_socle_iff :
    IsEssential (Ring.socle R) ↔ ∀ x : R, x ≠ 0 → ∃ a : R, IsMinElt (a * x) := by
  constructor
  · intro hsoc x hx
    have hne := hsoc (Ideal.span {x}) (fun h0 => hx (Ideal.span_singleton_eq_bot.mp h0))
    have := isSemisimpleModule_of_le_socle
      (inf_le_left : Ring.socle R ⊓ Ideal.span {x} ≤ Ring.socle R)
    rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (Ring.socle R ⊓ Ideal.span {x}) with
      h0 | ⟨m, hm, hms⟩
    · exact absurd h0 hne
    have hat := isSimpleModule_iff_isAtom.mp hms
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hat.1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hm hy).2
    exact ⟨a, isMinElt_of_isAtom hat hy hy0⟩
  · intro h K hK
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    obtain ⟨a, ha⟩ := h x hx0
    intro hbot
    have hmem : a * x ∈ Ring.socle R ⊓ K := ⟨ha.mem_socle, Ideal.mul_mem_left K a hxK⟩
    rw [hbot] at hmem
    exact ha.1 ((Submodule.mem_bot R).mp hmem)

/-- **Elementwise essential right socle**: `P_101.right R` iff every nonzero `x` has a right
multiple `x a` generating a minimal right ideal. -/
theorem P_101_right_iff :
    P_101.right R ↔ ∀ x : R, x ≠ 0 → ∃ a : R, DartLean.FPFBireg.IsMinR (x * a) := by
  change IsEssential (Ring.socle Rᵐᵒᵖ) ↔ _
  rw [isEssential_socle_iff]
  constructor
  · intro h x hx
    obtain ⟨a, ha⟩ := h (MulOpposite.op x) (by simpa using hx)
    refine ⟨a.unop, FPFBireg.isMinL_op_iff.mp ?_⟩
    simpa using ha
  · intro h x hx
    obtain ⟨a, ha⟩ := h x.unop (by simpa using hx)
    refine ⟨MulOpposite.op a, ?_⟩
    have := FPFBireg.isMinL_op_iff.mpr ha
    simpa using this

/-- The left-hand version, for `P_101.left`. -/
theorem P_101_left_iff :
    P_101.left R ↔ ∀ x : R, x ≠ 0 → ∃ a : R, IsMinElt (a * x) :=
  isEssential_socle_iff

variable (h35 : ∀ a b : R, a * b = 0 → b * a = 0)
include h35

/-- **Lemma Rev (left ⟹ right)**: in a reversible ring, if `R y` is a minimal left ideal then
`y R` is a minimal right ideal. -/
theorem isRMinElt_of_isMinElt {y : R} (hy : IsMinElt y) : DartLean.FPFBireg.IsMinR y := by
  -- `l(y)` is closed under right multiplication.
  have hR : ∀ z c : R, z * y = 0 → z * c * y = 0 := fun z c hz =>
    h35 _ _ (by rw [← mul_assoc, h35 _ _ hz, zero_mul])
  refine ⟨hy.1, fun t ht => ?_⟩
  have hty : t * y ≠ 0 := fun h => ht (h35 _ _ h)
  obtain ⟨v, hv⟩ := hy.2 t hty
  have hv' : (v * t - 1) * y = 0 := by rw [sub_mul, one_mul, mul_assoc, hv, sub_self]
  have hvy : v * y ≠ 0 := fun h => hy.1 (by rw [← hv, ← mul_assoc]; exact hR _ _ h)
  obtain ⟨w, hw⟩ := hy.2 v hvy
  have hw' : (w * v - 1) * y = 0 := by rw [sub_mul, one_mul, mul_assoc, hw, sub_self]
  have key : (t * v - 1) * y = w * ((v * t - 1) * v * y) - (w * v - 1) * (t * v) * y +
      (w * v - 1) * y := by noncomm_ring
  have hlast : (t * v - 1) * y = 0 := by
    rw [key, hR _ _ hv', hR _ _ hw', hw', mul_zero, sub_zero, add_zero]
  refine ⟨v, ?_⟩
  have h2 := h35 _ _ hlast
  rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at h2
  exact h2

/-- **Lemma Rev (right ⟹ left)**: in a reversible ring, if `s R` is a minimal right ideal then
`R s` is a minimal left ideal. -/
theorem isMinElt_of_isRMinElt {s : R} (hs : DartLean.FPFBireg.IsMinR s) : IsMinElt s := by
  -- `r(s)` is closed under left multiplication.
  have hL : ∀ z c : R, s * z = 0 → s * (c * z) = 0 := fun z c hz =>
    h35 _ _ (by rw [mul_assoc, h35 _ _ hz, mul_zero])
  refine ⟨hs.1, fun t ht => ?_⟩
  have hst : s * t ≠ 0 := fun h => ht (h35 _ _ h)
  obtain ⟨v, hv⟩ := hs.2 t hst
  have hv' : s * (t * v - 1) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hv, sub_self]
  have hsv : s * v ≠ 0 := fun h => hs.1 (by rw [← hv, mul_assoc, hL _ _ h])
  obtain ⟨w, hw⟩ := hs.2 v hsv
  have hw' : s * (v * w - 1) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hw, sub_self]
  have key : s * (v * t - 1) = s * (v * ((t * v - 1) * w)) - s * ((v * t) * (v * w - 1)) +
      s * (v * w - 1) := by noncomm_ring
  have h1 : s * ((t * v - 1) * w) = 0 := by rw [← mul_assoc, hv', zero_mul]
  have hlast : s * (v * t - 1) = 0 := by
    rw [key, hL _ _ h1, hL _ _ hw', hw', sub_zero, add_zero]
  refine ⟨v, ?_⟩
  have h2 := h35 _ _ hlast
  rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at h2
  exact h2

end RevSocle

end DartLean
