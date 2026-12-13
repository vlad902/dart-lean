module

public import DartLean.Slop.Injectivity.RightMininjectiveHelpers
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

universe u

namespace DartLean

open RightMin

variable {R : Type u} [Ring R]

/-! # `T_101897`: a left duo, right CS ring is right mininjective

*"ring is duo on the left AND ring is CS on the right ===> ring is mininjective on the right"*
(`T_101897/LOG.yaml`, side codes `2:84 ∧ 3:110 ⟹ 3:179`).

**Proof.** (no published source is known).  Left duo gives
`ar ∈ Ra`, hence idempotents are central (`ef = 0 ⟹ erf = s·ef = 0`).  Let `kR` be a minimal right
ideal and `r(k) ⊆ r(y)`, `y ≠ 0`.  Right CS puts `kR` essentially in a summand `eR` (`e` central
idempotent, `f = 1 - e`), `k = ek`, so `kf = 0`, `f ∈ r(k) ⊆ r(y)`, `y = ey ∈ eR`.  Essentiality
gives `kc = yd ≠ 0`, so `y ∈ kR` (`mem_of_meet`), and `kc ∈ Rk` by left duo; right mininjectivity
follows from Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 2.1. -/

/-- Elementwise extraction of right CS applied to the right ideal `kR`: orthogonal idempotent
decomposition `1 = e + f`, `k = ek`, and every nonzero `y = ey` has a nonzero common multiple
with `k`. -/
theorem cs_data (hcs : P_110.right R) (k : R) (hk : k ≠ 0) :
    ∃ e f : R, e + f = 1 ∧ e * f = 0 ∧ f * e = 0 ∧ k = e * k ∧
      ∀ y : R, y = e * y → y ≠ 0 → ∃ c d : R, k * c = y * d ∧ k * c ≠ 0 := by
  change ∀ I : Ideal Rᵐᵒᵖ, I ≠ ⊥ → ∃ D : Ideal Rᵐᵒᵖ, (∃ D' : Ideal Rᵐᵒᵖ, IsCompl D D') ∧
    IsEssentialIn I D at hcs
  have hI : (Ideal.span {MulOpposite.op k} : Ideal Rᵐᵒᵖ) ≠ ⊥ := fun h0 =>
    hk (MulOpposite.op_injective (by simpa using Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨D, ⟨D', hc⟩, hle, hess⟩ := hcs _ hI
  -- closure under right multiplication
  have cl : ∀ {J : Ideal Rᵐᵒᵖ} {d : R}, MulOpposite.op d ∈ J → ∀ r : R,
      MulOpposite.op (d * r) ∈ J := fun {J d} hd r => by
    rw [MulOpposite.op_mul]; exact J.mul_mem_left _ hd
  have hone : MulOpposite.op (1 : R) ∈ D ⊔ D' := by
    rw [hc.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hone
  obtain ⟨e, rfl⟩ : ∃ e, a = MulOpposite.op e := ⟨a.unop, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f, b = MulOpposite.op f := ⟨b.unop, rfl⟩
  have hef : e + f = 1 := by
    apply MulOpposite.op_injective
    simpa using hab
  have dis : ∀ x : R, MulOpposite.op x ∈ D → MulOpposite.op x ∈ D' → x = 0 := by
    intro x h1 h2
    have := (Submodule.disjoint_def.mp hc.disjoint) _ h1 h2
    exact MulOpposite.op_injective (by simpa using this)
  have h1 : e * f = f * e := by
    have : e = e * e + e * f := by rw [← mul_add, hef, mul_one]
    have h' : e = e * e + f * e := by rw [← add_mul, hef, one_mul]
    have := this.symm.trans h'
    exact add_left_cancel this
  have hef0 : e * f = 0 := dis _ (cl ha f) (by rw [h1]; exact cl hb e)
  have hfe0 : f * e = 0 := h1 ▸ hef0
  have hee : e * e = e := by
    have : e = e * e + e * f := by rw [← mul_add, hef, mul_one]
    rw [hef0, add_zero] at this
    exact this.symm
  -- decomposition of an element of D
  have hD : ∀ x : R, MulOpposite.op x ∈ D → x = e * x := by
    intro x hx
    have hx' : x = e * x + f * x := by rw [← add_mul, hef, one_mul]
    have : f * x = 0 := by
      apply dis _ _ (cl hb x)
      have : f * x = x - e * x := by rw [eq_sub_iff_add_eq, add_comm]; exact hx'.symm
      rw [this, MulOpposite.op_sub]
      exact D.sub_mem hx (by rw [MulOpposite.op_mul]; exact D.mul_mem_left _ ha)
    rw [this, add_zero] at hx'
    exact hx'
  have hkD : MulOpposite.op k ∈ D := hle (Ideal.mem_span_singleton_self _)
  refine ⟨e, f, hef, hef0, hfe0, hD k hkD, fun y hy hy0 => ?_⟩
  have hyD : (Ideal.span {MulOpposite.op y} : Ideal Rᵐᵒᵖ) ≤ D := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change MulOpposite.op y ∈ D
    rw [hy, MulOpposite.op_mul]
    exact D.mul_mem_left _ ha
  have hyne : (Ideal.span {MulOpposite.op y} : Ideal Rᵐᵒᵖ) ≠ ⊥ := fun h0 =>
    hy0 (MulOpposite.op_injective (by simpa using Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hyD hyne)
  obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.mp hw
  obtain ⟨c, hc1⟩ := Ideal.mem_span_singleton'.mp hw1
  obtain ⟨d, hd1⟩ := Ideal.mem_span_singleton'.mp hw2
  obtain ⟨c, rfl⟩ : ∃ c', c = MulOpposite.op c' := ⟨c.unop, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = MulOpposite.op d' := ⟨d.unop, rfl⟩
  refine ⟨c, d, ?_, ?_⟩
  · apply MulOpposite.op_injective
    rw [MulOpposite.op_mul, MulOpposite.op_mul, hc1, hd1]
  · intro h0
    apply hw0
    rw [← hc1, ← MulOpposite.op_mul, h0, MulOpposite.op_zero]

/-- Left duo makes idempotent decompositions central. -/
theorem central_of_duo (hduo : ∀ I : Ideal R, I.IsTwoSided) {e f : R} (hef : e + f = 1)
    (h1 : e * f = 0) (h2 : f * e = 0) (r : R) : e * r = r * e := by
  have hA : e * r * f = 0 := by
    obtain ⟨s, hs⟩ := duo_r hduo e r
    rw [hs, mul_assoc, h1, mul_zero]
  have hB : f * r * e = 0 := by
    obtain ⟨s, hs⟩ := duo_r hduo f r
    rw [hs, mul_assoc, h2, mul_zero]
  have h3 : e * r = e * r * e := by
    calc e * r = e * r * (e + f) := by rw [hef, mul_one]
      _ = e * r * e := by rw [mul_add, hA, add_zero]
  have h4 : r * e = e * r * e := by
    calc r * e = (e + f) * r * e := by rw [hef, one_mul]
      _ = e * r * e := by rw [add_mul, add_mul, hB, add_zero]
  rw [h3, ← h4]

theorem T_101897_key (hduo : ∀ I : Ideal R, I.IsTwoSided) (hcs : P_110.right R) (k y : R)
    (hk0 : k ≠ 0) (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k)
    (hy : ∀ m : R, k * m = 0 → y * m = 0) : ∃ c, y = c * k := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨e, f, hef, h1, h2, hke, hess⟩ := cs_data hcs k hk0
  have hc := central_of_duo hduo hef h1 h2
  have hkf : k * f = 0 := by
    calc k * f = e * k * f := by rw [← hke]
      _ = k * e * f := by rw [hc k]
      _ = k * (e * f) := mul_assoc _ _ _
      _ = 0 := by rw [h1, mul_zero]
  have hyf : y * f = 0 := hy f hkf
  have hye : y = e * y := by
    calc y = y * (e + f) := by rw [hef, mul_one]
      _ = y * e := by rw [mul_add, hyf, add_zero]
      _ = e * y := (hc y).symm
  obtain ⟨c, d, hcd, hne⟩ := hess y hye hy0
  obtain ⟨c', hc'⟩ := mem_of_meet hmin hy hcd (hcd ▸ hne)
  subst hc'
  obtain ⟨s, hs⟩ := duo_r hduo k c'
  exact ⟨s, hs⟩

/-- **`T_101897`**: a left duo, right CS ring is right mininjective. -/
@[dart_ring_theorem]
theorem T_101897 : P_84.left R ∧ P_110.right R → P_179.right R := by
  rintro ⟨hduo, hcs⟩
  exact P_179_right_of_elem fun k y hk0 hmin hy => T_101897_key hduo hcs k y hk0 hmin hy

end DartLean
