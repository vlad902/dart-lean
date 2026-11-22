module

public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Distributive.DistributiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101145` — top simple ∧ ¬Dedekind finite ⟹ left and right Bezout

**Proof.**  Take `a b = 1 ≠ b a` and the nonzero idempotent `e = 1 - b a`; then `a e = 0` and
`e b = 0`.  `R ⧸ J` is simple and `e ∉ J`, so `e` is full in `R`: `∑ rᵢ e sᵢ = 1`
(`exists_sum_eq_one_of_isSimpleRing_quotient_jacobson`).  Call `t` *split* if `t = z w` with
`z bᴺ = 0` and `aᴺ w = 0` for some `N`.  Each `r e s` is split (`z = r e`, `w = e s`, `N = 1`), and
split elements are closed under sums: for `t₁ = z₁ w₁` (bound `N₁`) and `t₂ = z₂ w₂` (bound `N₂`)
take `z = z₁ + z₂ a^{N₁}`, `w = w₁ + b^{N₁} w₂`, `N = N₁ + N₂` (using `a^{N₁} b^{N₁} = 1`).
So `1 = z w` is split: with `x₁ = aᴺ, y₁ = bᴺ, x₂ = z, y₂ = w` we get `xᵢ yⱼ = δᵢⱼ`.
Then `R c + R d = R (y₁ c + y₂ d)` (as `x₁ (y₁ c + y₂ d) = c`, `x₂ (y₁ c + y₂ d) = d`), so every
f.g. left ideal is principal; symmetrically `c R + d R = (c x₁ + d x₂) R`.

No lifting from `R ⧸ J` is needed: the relations are built exactly in `R`.  Nontriviality is
automatic (`¬` Dedekind finite).  Neither hypothesis can be dropped: `k⟦x, y⟧` is local (top
simple), Dedekind finite and not Bezout; `k[x, y] × End_k(k^(ℕ))` is neither Dedekind finite nor
Bezout (nor top simple).  No source is known; the final
step is folklore for rings with `R ≅ R² ⊕ Q`.
-/

namespace TopSimpleNotDF

variable {R : Type u} [Ring R]

/-- `t` is *split* (relative to `a b = 1`): `t = z w` with `z bᴺ = 0` and `aᴺ w = 0`. -/
def Split (a b t : R) : Prop :=
  ∃ (z w : R) (N : ℕ), z * w = t ∧ z * b ^ N = 0 ∧ a ^ N * w = 0

theorem split_zero (a b : R) : Split a b 0 := ⟨0, 0, 0, by simp, by simp, by simp⟩

theorem split_add {a b t₁ t₂ : R} (hab : a * b = 1) (h₁ : Split a b t₁) (h₂ : Split a b t₂) :
    Split a b (t₁ + t₂) := by
  obtain ⟨z₁, w₁, N₁, rfl, hz₁, hw₁⟩ := h₁
  obtain ⟨z₂, w₂, N₂, rfl, hz₂, hw₂⟩ := h₂
  have hu := _root_.pow_mul_pow_eq_one N₁ hab
  refine ⟨z₁ + z₂ * a ^ N₁, w₁ + b ^ N₁ * w₂, N₁ + N₂, ?_, ?_, ?_⟩
  · have e1 : z₁ * (b ^ N₁ * w₂) = 0 := by rw [← mul_assoc, hz₁, zero_mul]
    have e2 : z₂ * a ^ N₁ * w₁ = 0 := by rw [mul_assoc, hw₁, mul_zero]
    have e3 : z₂ * a ^ N₁ * (b ^ N₁ * w₂) = z₂ * w₂ := by
      rw [mul_assoc, ← mul_assoc (a ^ N₁), hu, one_mul]
    rw [mul_add, add_mul, add_mul, e1, e2, e3, add_zero, zero_add]
  · rw [add_mul, pow_add, ← mul_assoc z₁, hz₁, zero_mul, zero_add, ← mul_assoc,
      mul_assoc z₂, hu, mul_one, hz₂]
  · rw [mul_add, add_comm N₁ N₂, pow_add, mul_assoc, hw₁, mul_zero, zero_add, mul_assoc,
      ← mul_assoc (a ^ N₁), hu, one_mul, hw₂]

/-- **Core.** In a top simple ring that is not Dedekind finite there are `x₁ x₂ y₁ y₂` with
`xᵢ yⱼ = δᵢⱼ`. -/
theorem exists_dual_pairs (h29 : IsSimpleRing (R ⧸ Ring.jacobson R))
    (h41 : ¬ IsDedekindFiniteMonoid R) :
    ∃ x₁ x₂ y₁ y₂ : R, x₁ * y₁ = 1 ∧ x₁ * y₂ = 0 ∧ x₂ * y₁ = 0 ∧ x₂ * y₂ = 1 := by
  rw [isDedekindFiniteMonoid_iff] at h41
  push Not at h41
  obtain ⟨a, b, hab, hba⟩ := h41
  set e := 1 - b * a with he
  have hidem : IsIdempotentElem e := by
    change (1 - b * a) * (1 - b * a) = 1 - b * a
    have : b * a * (b * a) = b * a := by rw [mul_assoc, ← mul_assoc a, hab, one_mul]
    rw [sub_mul, mul_sub, mul_sub, this, one_mul, mul_one, one_mul, sub_self, sub_zero]
  have he0 : e ≠ 0 := fun h => hba (by rw [he, sub_eq_zero] at h; exact h.symm)
  have hae : a * e = 0 := by rw [he, mul_sub, ← mul_assoc, hab, one_mul, mul_one, sub_self]
  have heb : e * b = 0 := by rw [he, sub_mul, mul_assoc, hab, mul_one, one_mul, sub_self]
  obtain ⟨n, r, s, hsum⟩ :=
    exists_sum_eq_one_of_isSimpleRing_quotient_jacobson h29 hidem he0
  have hterm : ∀ i, Split a b (r i * e * s i) := fun i =>
    ⟨r i * e, e * s i, 1, by rw [mul_assoc, ← mul_assoc e, hidem.eq, mul_assoc],
      by rw [pow_one, mul_assoc, heb, mul_zero], by rw [pow_one, ← mul_assoc, hae, zero_mul]⟩
  have hsplit : Split a b (∑ i, r i * e * s i) := by
    classical
    refine Finset.sum_induction _ (Split a b) (fun _ _ h₁ h₂ => split_add hab h₁ h₂)
      (split_zero a b) (fun i _ => hterm i)
  rw [hsum] at hsplit
  obtain ⟨z, w, N, hzw, hz, hw⟩ := hsplit
  exact ⟨a ^ N, z, b ^ N, w, _root_.pow_mul_pow_eq_one N hab, hw, hz, hzw⟩

/-- Dual pairs `xᵢ yⱼ = δᵢⱼ` make every two-generated left ideal principal. -/
theorem isBezout_of_dual_pairs {x₁ x₂ y₁ y₂ : R} (h11 : x₁ * y₁ = 1) (h12 : x₁ * y₂ = 0)
    (h21 : x₂ * y₁ = 0) (h22 : x₂ * y₂ = 1) : IsBezout R := by
  refine DistributiveHelpers.isBezout_of_span_pair fun c d => ⟨y₁ * c + y₂ * d, le_antisymm ?_ ?_⟩
  · have hc : c = x₁ * (y₁ * c + y₂ * d) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, h11, h12, one_mul, zero_mul, add_zero]
    have hd : d = x₂ * (y₁ * c + y₂ * d) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, h21, h22, one_mul, zero_mul, zero_add]
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      have := Ideal.mul_mem_left _ x₁ (Ideal.mem_span_singleton_self (y₁ * c + y₂ * d))
      rwa [← hc] at this
    · rw [Ideal.span_singleton_le_iff_mem]
      have := Ideal.mul_mem_left _ x₂ (Ideal.mem_span_singleton_self (y₁ * c + y₂ * d))
      rwa [← hd] at this
  · rw [Ideal.span_singleton_le_iff_mem]
    exact add_mem
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

end TopSimpleNotDF

variable {R : Type u} [Ring R]

/-- **T_101145** (matching `T_101145/LOG.yaml`, side codes `0:29 ∧ ¬0:41 ⟹ 2:67`):
*top simple ∧ not Dedekind finite ⟹ left Bezout.* -/
@[dart_ring_theorem]
theorem T_101145 : P_29 R ∧ ¬ P_41 R → P_67.left R := by
  rintro ⟨h29, h41⟩
  obtain ⟨x₁, x₂, y₁, y₂, h11, h12, h21, h22⟩ := TopSimpleNotDF.exists_dual_pairs h29 h41
  exact TopSimpleNotDF.isBezout_of_dual_pairs h11 h12 h21 h22

/-- **T_101145, mirror** (side codes `0:29 ∧ ¬0:41 ⟹ 3:67`): *top simple ∧ not Dedekind finite ⟹
right Bezout.*  Both hypotheses are two-sided, so apply `T_101145` to `Rᵐᵒᵖ`. -/
theorem T_101145_right : P_29 R ∧ ¬ P_41 R → P_67.right R := by
  rintro ⟨h29, h41⟩
  exact T_101145 ⟨(SymmetricRingProperty.symmetric_iff' R P_29).mp h29, fun h => h41 ((SymmetricRingProperty.symmetric_iff' R P_41).mpr h)⟩

end DartLean
