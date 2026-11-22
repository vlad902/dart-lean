module

public import DartLean.Slop.Annihilators.ACCAnnihilator
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.RingProperties.P_76.Def

@[expose] public section

universe u

namespace DartLean

/-! # Chain rings: ACC on one side's annihilators gives it on the other

For a ring `S` whose left ideals and whose right ideals are both chains (a two-sided chain
ring), ACC on left annihilators implies ACC on right annihilators.  This is the chain-ring case
of Puninski, *Serial Rings* (2001), Corollary 5.4, proved here without the classical quotient
ring:

* `zd hl` — the elements with a nonzero left annihilator form a two-sided ideal (`hl`: left
  ideals are a chain), all of whose left annihilators are essential, hence it is nilpotent by
  Mewborn–Winton (`isNilpotent_of_wellFoundedGT_leftAnnihilator`).
* `P_89_right_of_chain` — right annihilators are *saturated*: `t c ∈ T` with `c ∉ zd` forces
  `t ∈ T`.  In a strictly ascending chain `T₀ ⊊ T₁ ⊊ ⋯` pick `tₙ ∈ Tₙ₊₁ \ Tₙ`; right ideals
  are a chain, so `tₙ = tₙ₊₁ cₙ` and saturation forces `cₙ ∈ zd`.  Hence
  `t₀ = tₙ cₙ₋₁ ⋯ c₀ ∈ zdⁿ`, which vanishes for large `n`. -/

namespace ChainRingAnn

open MulOpposite

variable {S : Type u} [Ring S]

/-- In a left chain ring, every nonzero left ideal `L` and every `s` admit `b ≠ 0` with
`b s ∈ L`. -/
theorem exists_ne_zero_mul_mem (hl : P_76.left S) {L : Ideal S} {a : S} (haL : a ∈ L)
    (ha : a ≠ 0) (s : S) : ∃ b ≠ (0 : S), b * s ∈ L := by
  rcases hl (Ideal.span {s}) L with h | h
  · refine ⟨1, fun h1 => ha ?_, by rw [one_mul]; exact h (Ideal.mem_span_singleton_self s)⟩
    rw [← one_mul a, h1, zero_mul]
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h haL)
    refine ⟨r, fun h0 => ha ?_, hr ▸ haL⟩
    rw [← hr, h0, zero_mul]

/-- The (two-sided) ideal of elements with a nonzero left annihilator in a left chain ring. -/
def zd [Nontrivial S] (hl : P_76.left S) : Ideal S where
  carrier := {u | ∃ a ≠ (0 : S), a * u = 0}
  zero_mem' := ⟨1, one_ne_zero, mul_zero 1⟩
  add_mem' := by
    rintro u v ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
    rcases hl (Ideal.span {a}) (Ideal.span {b}) with h | h
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self a))
      exact ⟨a, ha, by rw [mul_add, hau, ← hr, mul_assoc, hbv, mul_zero, add_zero]⟩
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self b))
      exact ⟨b, hb, by rw [mul_add, hbv, ← hr, mul_assoc, hau, mul_zero, zero_add]⟩
  smul_mem' := by
    rintro s u ⟨a, ha, hau⟩
    obtain ⟨b, hb, hbs⟩ := exists_ne_zero_mul_mem hl (L := leftAnnihilator {u})
      (mem_leftAnnihilator_singleton.mpr hau) ha s
    exact ⟨b, hb, by rw [smul_eq_mul, ← mul_assoc]; exact mem_leftAnnihilator_singleton.mp hbs⟩

theorem mem_zd [Nontrivial S] (hl : P_76.left S) {u : S} :
    u ∈ zd hl ↔ ∃ a ≠ (0 : S), a * u = 0 := Iff.rfl

/-- **The left-zero-divisor ideal of a left chain ring with ACC on left annihilators is
nilpotent.** -/
theorem isNilpotent_zd [Nontrivial S] (hl : P_76.left S) (h89 : P_89.left S) :
    IsNilpotent (zd hl) := by
  refine isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset h89)
    (fun u ⟨a, ha, hau⟩ r => ⟨a, ha, by rw [← mul_assoc, hau, zero_mul]⟩) ?_
  rintro u ⟨a, ha, hau⟩ K hK
  rcases hl (leftAnnihilator {u}) K with h | h
  · rw [inf_eq_left.mpr h]
    exact fun hbot => ha (by
      have : a ∈ leftAnnihilator ({u} : Set S) := mem_leftAnnihilator_singleton.mpr hau
      rw [hbot] at this; exact this)
  · rwa [inf_eq_right.mpr h]

/-- **Two-sided chain ring: ACC on left annihilators ⟹ ACC on right annihilators.** -/
theorem P_89_right_of_chain (hl : P_76.left S) (hr : P_76.right S) (h89 : P_89.left S) :
    P_89.right S := by
  intro f hann hmono
  by_contra hcon
  push Not at hcon
  by_cases hS : Nontrivial S
  swap
  · obtain ⟨n⟩ : Nonempty ℕ := inferInstance
    exact hcon n fun x _ => by
      have : Subsingleton Sᵐᵒᵖ := by
        rw [not_nontrivial_iff_subsingleton] at hS
        exact MulOpposite.instSubsingleton
      obtain ⟨X, hX⟩ := hann n
      rw [hX]
      intro y _
      exact Subsingleton.elim _ _
  have : Nontrivial S := hS
  -- membership facts for the annihilators `f n` (right annihilators of `S`)
  have F1 : ∀ n (a b : Sᵐᵒᵖ), a ∈ f n → b * a ∈ f n := by
    intro n a b ha
    obtain ⟨X, hX⟩ := hann n
    rw [hX] at ha ⊢
    intro y hy
    rw [mul_assoc, ha y hy, mul_zero]
  have F2 : ∀ n (a : Sᵐᵒᵖ) (c : S), c ∉ zd hl → op c * a ∈ f n → a ∈ f n := by
    intro n a c hc ha
    obtain ⟨X, hX⟩ := hann n
    rw [hX] at ha ⊢
    intro y hy
    have h1 : op c * (a * y) = 0 := by rw [← mul_assoc]; exact ha y hy
    have h2 : unop (a * y) * c = 0 := by
      have := congrArg unop h1
      simpa using this
    by_contra h0
    exact hc ⟨unop (a * y), fun h => h0 (unop_injective (by simpa using h)), h2⟩
  have F3 : ∀ n, (0 : Sᵐᵒᵖ) ∈ f n := by
    intro n
    obtain ⟨X, hX⟩ := hann n
    rw [hX]
    intro y _
    rw [zero_mul]
  choose x hx using fun n => Set.not_subset.mp (hcon n)
  set t : ℕ → S := fun n => unop (x n) with htdef
  have hxt : ∀ n, x n = op (t n) := fun n => by simp [htdef]
  have key : ∀ n, ∃ p ∈ (zd hl) ^ n, t 0 = t n * p := by
    intro n
    induction n with
    | zero => exact ⟨1, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top,
        by rw [mul_one]⟩
    | succ n ih =>
      obtain ⟨p, hp, hp0⟩ := ih
      rcases hr (Ideal.span {x (n + 1)}) (Ideal.span {x n}) with h | h
      · obtain ⟨r, hr'⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
        exact absurd (hr' ▸ F1 (n + 1) _ r (hx n).1) (hx (n + 1)).2
      · obtain ⟨r, hr'⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
        -- `r * x (n+1) = x n`, i.e. `t n = t (n+1) * unop r`
        have hc : unop r ∈ zd hl := by
          by_contra hc
          refine (hx (n + 1)).2 (F2 (n + 1) _ (unop r) hc ?_)
          rw [op_unop, hr']
          exact (hx n).1
        have htn : t n = t (n + 1) * unop r := by
          have := congrArg unop hr'
          simpa [htdef] using this.symm
        refine ⟨unop r * p, ?_, by rw [hp0, htn, mul_assoc]⟩
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [Submodule.pow_one]
          obtain ⟨a, ha, hac⟩ := hc
          exact ⟨a, ha, by rw [← mul_assoc, hac, zero_mul]⟩
        · rw [Submodule.pow_succ' (zd hl) hn.ne']
          exact Submodule.mul_mem_mul hc hp
  obtain ⟨m, hm⟩ := isNilpotent_zd hl h89
  obtain ⟨p, hp, hp0⟩ := key m
  have hp' : p = 0 := by
    have : p ∈ (⊥ : Ideal S) := by rw [← Ideal.zero_eq_bot, ← hm]; exact hp
    exact this
  apply (hx 0).2
  rw [hxt, hp0, hp', mul_zero, op_zero]
  exact F3 0

end ChainRingAnn

end DartLean
