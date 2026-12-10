module

public import DartLean.Slop.RingProperties.P_179.Elementwise
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.RingProperties.P_84.Def

@[expose] public section

universe u

namespace DartLean

/-! # Elementwise helpers for right mininjectivity (`T_101896`, `T_101897`, `T_101908`)

Right mininjectivity in elementwise form (Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
Lemma 2.1): `R` is right mininjective iff whenever `kR` is a minimal right ideal and
`r(k) ⊆ r(y)` we have `y ∈ Rk`.  A minimal right ideal `kR` is recorded elementwise as
`k ≠ 0` and `∀ x, k * x ≠ 0 → ∃ z, k * x * z = k`.  Also a few lemmas about the right
socle / left duo rings used by the three rules. -/

namespace RightMin

variable {R : Type u} [Ring R]

/-- Elementwise criterion for right mininjectivity (NY, Lemma 2.1). -/
theorem P_179_right_of_elem
    (h : ∀ k y : R, k ≠ 0 → (∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k) →
      (∀ m : R, k * m = 0 → y * m = 0) → ∃ c, y = c * k) : P_179.right R := by
  change P_179.left Rᵐᵒᵖ
  rw [P_179_left_iff_elementwise]
  intro a ha b hb
  obtain ⟨k, rfl⟩ : ∃ k, a = MulOpposite.op k := ⟨a.unop, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = MulOpposite.op y := ⟨b.unop, rfl⟩
  have hk0 : k ≠ 0 := by
    intro h0
    apply ha.1
    simp [h0]
  have hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k := by
    intro x hx
    have hle : (Ideal.span {MulOpposite.op x * MulOpposite.op k} : Ideal Rᵐᵒᵖ) ≤
        Ideal.span {MulOpposite.op k} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op x, rfl⟩
    have hne' : (Ideal.span {MulOpposite.op x * MulOpposite.op k} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by
      intro h0
      apply hx
      have := Ideal.span_singleton_eq_bot.mp h0
      rw [← MulOpposite.op_mul] at this
      exact MulOpposite.op_injective this
    have heq := (ha.le_iff.mp hle).resolve_left hne'
    have hk : MulOpposite.op k ∈
        (Ideal.span {MulOpposite.op x * MulOpposite.op k} : Ideal Rᵐᵒᵖ) := by
      rw [heq]; exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
    refine ⟨c.unop, ?_⟩
    have := congrArg MulOpposite.unop hc
    simpa using this
  have hkill : ∀ m : R, k * m = 0 → y * m = 0 := by
    intro m hm
    have h1 : MulOpposite.op m * MulOpposite.op k = 0 := by
      rw [← MulOpposite.op_mul, hm, MulOpposite.op_zero]
    have := congrArg MulOpposite.unop (hb _ h1)
    simpa using this
  obtain ⟨c, hc⟩ := h k y hk0 hmin hkill
  exact ⟨MulOpposite.op c, by rw [← MulOpposite.op_mul, hc]⟩

/-- If `kR` is minimal and `r(k) ⊆ r(y)`, then `kc = yd ≠ 0` forces `y ∈ kR`. -/
theorem mem_of_meet {k y : R} (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k)
    (hy : ∀ m : R, k * m = 0 → y * m = 0) {c d : R} (h : k * c = y * d) (hne : y * d ≠ 0) :
    ∃ c', y = k * c' := by
  have hkd : k * d ≠ 0 := fun h0 => hne (hy d h0)
  obtain ⟨z, hz⟩ := hmin d hkd
  have h1 := hy (d * z - 1) (by rw [mul_sub, mul_one, ← mul_assoc, hz, sub_self])
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  refine ⟨c * z, ?_⟩
  rw [← mul_assoc, h, mul_assoc, h1]

/-- In a left duo ring, `l(a)` is closed under right multiplication. -/
theorem duo_l (hduo : ∀ I : Ideal R, I.IsTwoSided) (a : R) {x : R} (hx : x * a = 0) (r : R) :
    x * r * a = 0 := by
  have hmem : x ∈ LinearMap.ker (LinearMap.mulRight R a) := by simpa using hx
  have := (hduo (LinearMap.ker (LinearMap.mulRight R a))).mul_mem_of_left r hmem
  simpa using this

/-- In a left duo ring, `a r ∈ Ra`. -/
theorem duo_r (hduo : ∀ I : Ideal R, I.IsTwoSided) (a r : R) : ∃ s, a * r = s * a := by
  have hmem : a ∈ Ideal.span ({a} : Set R) := Ideal.mem_span_singleton_self a
  have := (hduo (Ideal.span ({a} : Set R))).mul_mem_of_left r hmem
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp this
  exact ⟨s, hs.symm⟩

end RightMin

end DartLean
