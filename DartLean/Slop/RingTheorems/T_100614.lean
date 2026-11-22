module

public import DartLean.RingProperties.P_35.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100614` — uniserial (L) ∧ nilpotent radical ⟹ reversible

**Proof.**  Let `J = J(R)`, `J ^ n = 0`, and let the left ideals of `R` form a chain.
1. *`s ∉ J` has a left inverse*: otherwise `R s` lies in a maximal left ideal, which is the only
   one (maximal left ideals are comparable), so `s ∈ J`.
2. *Every `w ∈ Jⁱ ∖ Jⁱ⁺¹` generates `Jⁱ` as a left ideal*: for `u ∈ Jⁱ`, either `u ∈ R w`, or
   `w = s u`; then `s ∉ J` (else `w ∈ J·Jⁱ = Jⁱ⁺¹`), so `t s = 1` and `u = t w`.
3. Let `a b = 0` with `a, b ≠ 0`; as `J ^ n = 0` there are `i, j` with `a ∈ Jⁱ ∖ Jⁱ⁺¹`,
   `b ∈ Jʲ ∖ Jʲ⁺¹`.  For `x ∈ Jⁱ`, `y = t b ∈ Jʲ`: `x t ∈ Jⁱ = R a`, so `x y = s a b = 0`.  Hence
   `Jⁱ Jʲ = 0`, and `b a ∈ Jʲ Jⁱ = Jⁱ⁺ʲ = 0`.

**Citation.**  None (cf. Marks–Mazurek,
*Annelidan rings*, Forum Math. 2016, on reversible and chain rings); this project's own proof. -/

variable {R : Type u} [Ring R]

/-- **T_100614** (`2:76 ∧ 0:21 ⟹ 0:35`): *a left uniserial ring with nilpotent Jacobson radical is
reversible.* -/
@[dart_ring_theorem]
theorem T_100614 : P_76.left R ∧ P_21 R → P_35 R := by
  rintro ⟨hch, ⟨n, hn⟩⟩ a b hab
  set J := Ring.jacobson R with hJ
  -- 1. elements outside `J` have left inverses
  have hunit : ∀ s : R, s ∉ J → ∃ t : R, t * s = 1 := by
    intro s hs
    by_contra hc
    push Not at hc
    have hne : Ideal.span ({s} : Set R) ≠ ⊤ := by
      intro htop
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
      exact hc t ht
    obtain ⟨M, hM, hsM⟩ := Ideal.exists_le_maximal _ hne
    apply hs
    rw [hJ, Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro M' hM'
    have hM'max : Ideal.IsMaximal M' := hM'
    rcases hch M M' with h | h
    · exact h (hsM (Ideal.mem_span_singleton_self s))
    · rw [hM'max.eq_of_le hM.ne_top h]
      exact hsM (Ideal.mem_span_singleton_self s)
  -- 2. an element of `Jⁱ ∖ Jⁱ⁺¹` generates `Jⁱ`
  have hgen : ∀ (i : ℕ) (w : R), w ∉ J ^ (i + 1) → ∀ u ∈ J ^ i, ∃ s : R, s * w = u := by
    intro i w hw' u hu
    rcases hch (Ideal.span {u}) (Ideal.span {w}) with h | h
    · exact Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self u))
    · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self w))
      by_cases hsJ : s ∈ J
      · exfalso
        apply hw'
        rw [← hs, Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul hsJ hu
      · obtain ⟨t, ht⟩ := hunit s hsJ
        exact ⟨t, by rw [← hs, ← mul_assoc, ht, one_mul]⟩
  -- 3. valuations
  have hval : ∀ x : R, x ≠ 0 → ∃ i : ℕ, x ∈ J ^ i ∧ x ∉ J ^ (i + 1) := by
    intro x hx
    by_contra hc
    push Not at hc
    have hall : ∀ i : ℕ, x ∈ J ^ i := fun i => by
      induction i with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ i ih => exact hc i ih
    have := hall n
    rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot] at this
    exact hx this
  by_cases ha : a = 0
  · rw [ha, mul_zero]
  by_cases hb : b = 0
  · rw [hb, zero_mul]
  obtain ⟨i, hai, hai'⟩ := hval a ha
  obtain ⟨j, hbj, hbj'⟩ := hval b hb
  have hzero : J ^ i * J ^ j = ⊥ := by
    rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    obtain ⟨t, rfl⟩ := hgen j b hbj' y hy
    obtain ⟨s, hs⟩ := hgen i a hai' (x * t) (Ideal.mul_mem_right t _ hx)
    rw [Submodule.mem_bot, ← mul_assoc, ← hs, mul_assoc, hab, mul_zero]
  have hba : b * a ∈ J ^ i * J ^ j := by
    rw [← Ideal.IsTwoSided.pow_add, add_comm, Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hbj hai
  rw [hzero] at hba
  exact hba

/-- **T_100614, mirror** (`3:76 ∧ 0:21 ⟹ 0:35`): *a right uniserial ring with nilpotent Jacobson
radical is reversible.* -/
theorem T_100614_right : P_76.right R ∧ P_21 R → P_35 R := by
  rintro ⟨h76, h21⟩
  exact (SymmetricRingProperty.symmetric_iff R P_35).mpr
    (T_100614 (R := Rᵐᵒᵖ) ⟨h76, P_21.symmetric h21⟩)

end DartLean
