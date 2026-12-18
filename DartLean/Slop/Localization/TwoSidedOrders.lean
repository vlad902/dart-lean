module

public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

universe u v w

namespace DartLean

/-! # Two-sided orders, common denominators and the conductor lemma

* `IsOrder ι`: `ι : R → Q` is injective and every `q ∈ Q` is both a right fraction `q ι(s) = ι(a)`
  and a left fraction `ι(s) q = ι(a)` with `ι(s)` a unit.
* `exists_right_denom`, `exists_left_denom`: finite families have common denominators. These use
  only the fractions of one side.
* `mul_mem_range_of_forall_sub_mem` (**conductor lemma**): let every element of `Q` be a right
  fraction, `N` a nilpotent two-sided ideal and `ε ∈ R` idempotent. If `Q ι(ε) ⊆ ι(R) + N` then
  `Q ι(ε) ⊆ ι(R)`. By downward induction on `k`, every `x ∈ Nᵏ` has `x ι(ε) ∈ ι(R)`: write
  `x ι(s) = ι(a)` and `ι(s)⁻¹ ι(ε) = ι(t) + j` with `j ∈ N`; then
  `x ι(ε) = ι(a t ε) + (ι(a) j) ι(ε)` and `ι(a) j = x ι(s) j ∈ Nᵏ⁺¹`.
  The mirror from left fractions is `mul_mem_range_of_forall_sub_mem'`. -/

namespace TwoSidedOrder

/-- `ι : R → Q` is injective and every element of `Q` is a right fraction `q ι(s) = ι(a)` and a
left fraction `ι(s) q = ι(a)` with `ι(s)` a unit. -/
structure IsOrder {R : Type v} {Q : Type w} [Ring R] [Ring Q] (ι : R →+* Q) : Prop where
  inj : Function.Injective ι
  right : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ q * ι s = ι a
  left : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a

section Denominators

variable {R : Type v} {Q : Type w} [Ring R] [Ring Q] {ι : R →+* Q}

/-- A common right denominator of finitely many elements. -/
theorem exists_right_denom (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ q * ι s = ι a) {n : ℕ}
    (q : Fin n → Q) :
    ∃ d : R, IsUnit (ι d) ∧ ∀ i, ∃ a : R, q i * ι d = ι a := by
  induction n with
  | zero => exact ⟨1, by simp, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨d, hd, hq⟩ := ih (fun i => q i.succ)
    obtain ⟨a₀, s, hs, h₀⟩ := hfrac (q 0 * ι d)
    refine ⟨d * s, by rw [map_mul]; exact hd.mul hs, fun i => ?_⟩
    refine Fin.cases ⟨a₀, by rw [map_mul, ← mul_assoc, h₀]⟩ (fun i => ?_) i
    obtain ⟨a, ha⟩ := hq i
    exact ⟨a * s, by rw [map_mul, ← mul_assoc, ha, map_mul]⟩

/-- A common left denominator of finitely many elements. -/
theorem exists_left_denom (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a) {n : ℕ}
    (q : Fin n → Q) :
    ∃ c : R, IsUnit (ι c) ∧ ∀ i, ∃ a : R, ι c * q i = ι a := by
  induction n with
  | zero => exact ⟨1, by simp, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c, hc, hq⟩ := ih (fun i => q i.succ)
    obtain ⟨a₀, s, hs, h₀⟩ := hfrac (ι c * q 0)
    refine ⟨s * c, by rw [map_mul]; exact hs.mul hc, fun i => ?_⟩
    refine Fin.cases ⟨a₀, by rw [map_mul, mul_assoc, h₀]⟩ (fun i => ?_) i
    obtain ⟨a, ha⟩ := hq i
    exact ⟨s * a, by rw [map_mul, mul_assoc, ha, map_mul]⟩

end Denominators

section Conductor

variable {R : Type v} {Q : Type w} [Ring R] [Ring Q] {ι : R →+* Q}

/-- **Conductor lemma.**  Right fractions, `N` nilpotent two-sided, `ε` idempotent and
`Q ι(ε) ⊆ ι(R) + N` give `Q ι(ε) ⊆ ι(R)`. -/
theorem mul_mem_range_of_forall_sub_mem
    (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ q * ι s = ι a)
    (N : Ideal Q) [N.IsTwoSided] (hN : IsNilpotent N) {ε : R} (hε : IsIdempotentElem ε)
    (h : ∀ q : Q, ∃ r : R, q * ι ε - ι r ∈ N) (q : Q) : q * ι ε ∈ Set.range ι := by
  obtain ⟨m, hm⟩ := hN
  have hεε : ι ε * ι ε = ι ε := by rw [← map_mul, hε.eq]
  have key : ∀ k, ∀ x ∈ N ^ (m - k), x * ι ε ∈ Set.range ι := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Nat.sub_zero, hm, Submodule.zero_eq_bot, Ideal.mem_bot] at hx
      exact ⟨0, by rw [hx, zero_mul, map_zero]⟩
    | succ k ih =>
      intro x hx
      by_cases hk : k < m
      · obtain ⟨p, hp⟩ : ∃ p, m - (k + 1) = p := ⟨_, rfl⟩
        have hpk : m - k = p + 1 := by omega
        rw [hp] at hx
        obtain ⟨a, s, ⟨u, hu⟩, hxs⟩ := hfrac x
        obtain ⟨t, ht⟩ := h ↑u⁻¹
        set j := ↑u⁻¹ * ι ε - ι t with hj
        have hxa : x * ι ε = ι a * ι t + ι a * j := by
          rw [← mul_add, hj, add_sub_cancel, ← hxs, ← hu, mul_assoc, ← mul_assoc (↑u : Q),
            u.mul_inv, one_mul]
        have hajN : ι a * j ∈ N ^ (m - k) := by
          rw [hpk, Submodule.pow_succ, ← hxs]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hx) ht
        obtain ⟨b, hb⟩ := ih _ hajN
        refine ⟨a * t * ε + b, ?_⟩
        have hx2 : x * ι ε = x * ι ε * ι ε := by rw [mul_assoc, hεε]
        rw [hx2, hxa, map_add, map_mul, map_mul, hb, add_mul]
      · rw [show m - (k + 1) = m - k by omega] at hx
        exact ih x hx
  exact key m q (by rw [Nat.sub_self, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)

/-- **Conductor lemma, mirror.**  Left fractions, `N` nilpotent two-sided, `ε` idempotent and
`ι(ε) Q ⊆ ι(R) + N` give `ι(ε) Q ⊆ ι(R)`. -/
theorem mul_mem_range_of_forall_sub_mem'
    (hfrac : ∀ q : Q, ∃ a s : R, IsUnit (ι s) ∧ ι s * q = ι a)
    (N : Ideal Q) [N.IsTwoSided] (hN : IsNilpotent N) {ε : R} (hε : IsIdempotentElem ε)
    (h : ∀ q : Q, ∃ r : R, ι ε * q - ι r ∈ N) (q : Q) : ι ε * q ∈ Set.range ι := by
  obtain ⟨m, hm⟩ := hN
  have hεε : ι ε * ι ε = ι ε := by rw [← map_mul, hε.eq]
  have key : ∀ k, ∀ x ∈ N ^ (m - k), ι ε * x ∈ Set.range ι := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Nat.sub_zero, hm, Submodule.zero_eq_bot, Ideal.mem_bot] at hx
      exact ⟨0, by rw [hx, mul_zero, map_zero]⟩
    | succ k ih =>
      intro x hx
      by_cases hk : k < m
      · obtain ⟨p, hp⟩ : ∃ p, m - (k + 1) = p := ⟨_, rfl⟩
        have hpk : m - k = p + 1 := by omega
        rw [hp] at hx
        obtain ⟨a, s, ⟨u, hu⟩, hxs⟩ := hfrac x
        obtain ⟨t, ht⟩ := h ↑u⁻¹
        set j := ι ε * ↑u⁻¹ - ι t with hj
        have hxa : ι ε * x = ι t * ι a + j * ι a := by
          rw [← add_mul, hj, add_sub_cancel, ← hxs, ← hu, ← mul_assoc, mul_assoc (ι ε),
            u.inv_mul, mul_one]
        have hajN : j * ι a ∈ N ^ (m - k) := by
          rw [hpk, Ideal.IsTwoSided.pow_succ, ← hxs, ← hu, ← mul_assoc]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ ht) hx
        obtain ⟨b, hb⟩ := ih _ hajN
        refine ⟨ε * t * a + b, ?_⟩
        have hx2 : ι ε * x = ι ε * (ι ε * x) := by rw [← mul_assoc, hεε]
        rw [hx2, hxa, map_add, map_mul, map_mul, hb, mul_add, mul_assoc]
      · rw [show m - (k + 1) = m - k by omega] at hx
        exact ih x hx
  exact key m q (by rw [Nat.sub_self, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)

end Conductor

end TwoSidedOrder

end DartLean
