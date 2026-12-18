module

public import DartLean.Slop.QuasiFrobenius.ACCPDual.ACCPReturn

@[expose] public section

/-! # Left ACCP and right duality: the idempotent modulo `annL x` (part C of `T_102089`) -/

universe u

namespace DartLean

namespace ACCPDual

open MulOpposite

variable {R : Type u} [Ring R]

variable {N : Ideal Rᵐᵒᵖ} {x a : R}

/-! ### Basic facts about `v = a x`, `h` with `h v = x`, and `g = a h` -/

/-- `x ∈ v R` for `v = a x`. -/
theorem Good.exists_x_eq (hg : Good N x a) : ∃ m : R, x = a * x * m := by
  obtain ⟨s₀, hs₀⟩ := hg.proj 1
  rw [mul_one] at hs₀
  obtain ⟨m, hm⟩ := hg.rmin.2 s₀ (hs₀ ▸ hg.ax)
  exact ⟨m, by rw [hs₀, hm]⟩

/-- Elements of `annL x` kill `R v`. -/
theorem mul_v_of_mem_annL {p : R} (hp : p ∈ annL x) (y : R) : p * y * (a * x) = 0 := by
  rw [← mul_assoc, mul_assoc p]; exact mem_annL.1 hp _

/-- **Key fact:** `q v = 0 ⟹ q g ∈ annL x`. -/
theorem Good.mul_g_mem (hg : Good N x a) {h q : R} (hq : q * (a * x) = 0) :
    q * (a * h) ∈ annL x := by
  obtain ⟨m, hm⟩ := hg.exists_x_eq
  have hqx : q * x = 0 := by rw [hm, ← mul_assoc, hq, zero_mul]
  rw [mem_annL]; intro s
  obtain ⟨t, ht⟩ := hg.proj (h * s)
  calc q * (a * h) * s * x = q * (a * (h * s) * x) := by simp only [mul_assoc]
    _ = 0 := by rw [ht, ← mul_assoc, hqx, zero_mul]

/-- If `r v ≠ 0` then `(a c)(r v) = v` for some `c`. -/
theorem exists_back_v (hl : LMin x) {r : R} (hr : r * (a * x) ≠ 0) :
    ∃ c : R, a * c * (r * (a * x)) = a * x := by
  obtain ⟨s, hs⟩ := hl.2 (r * a) (by rwa [mul_assoc])
  refine ⟨s, ?_⟩
  calc a * s * (r * (a * x)) = a * (s * (r * a * x)) := by simp only [mul_assoc]
    _ = a * x := by rw [hs]

/-- `g ∉ annL x`. -/
theorem Good.g_not_mem (hg : Good N x a) {h : R} (hh : h * (a * x) = x) : a * h ∉ annL x := by
  intro hm
  have := mem_annL.1 hm a
  simp only [mul_assoc] at this
  rw [hh] at this
  exact hg.ax this

theorem Good.exists_h (hacc : P_88.left R) (hg : Good N x a) : ∃ h : R, h * (a * x) = x :=
  (hg.lmin hacc).2 a hg.ax

/-- The algebra in `R / annL x` behind the maximality of `N'`. -/
theorem corner_alg {Q : Type*} [Ring Q] (G S U H e e' : Q) (hA : G * e' * (G * e) * G = G)
    (hB : G * e * (G * S * U * H) * G = G) (hC : G * G = G) :
    G = G * S * (U * H * G * (G * e) * G) := by
  have h1 : G * S * U * H * G = G * e' * G := by
    calc G * S * U * H * G = G * e' * (G * e) * G * S * U * H * G := by rw [hA]
      _ = G * e' * (G * e * (G * S * U * H) * G) := by simp only [mul_assoc]
      _ = G * e' * G := by rw [hB]
  calc G = G * e' * (G * e) * G := hA.symm
    _ = G * e' * (G * G) * e * G := by rw [hC]; simp only [mul_assoc]
    _ = (G * S * U * H * G) * G * e * G := by rw [h1]; simp only [mul_assoc]
    _ = G * S * (U * H * G * (G * e) * G) := by simp only [mul_assoc]

theorem mk'_eq_iff (P : TwoSidedIdeal R) (p q : R) :
    P.ringCon.mk' p = P.ringCon.mk' q ↔ p - q ∈ P :=
  (RingCon.eq _).trans (P.rel_iff p q)

/-- `g s ∉ annL x ⟹ g ∈ g s R + annL x`. -/
theorem Good.exists_g_sub_mem (hg : Good N x a) (hl : LMin x) {h : R} (hh : h * (a * x) = x)
    {s : R} (hs : a * h * s ∉ annL x) : ∃ z : R, a * h - a * h * s * z ∈ annL x := by
  rw [mem_annL] at hs
  push Not at hs
  obtain ⟨u, hu⟩ := hs
  have hdv : a * h * s * u * h * (a * x) ≠ 0 := by rwa [mul_assoc _ h, hh]
  obtain ⟨c, hc⟩ := exists_back_v hl hdv
  have hgv : a * h * (a * x) = a * x := by rw [mul_assoc, hh]
  have hE : a * h * (a * c) * (a * h * s * u * h * (a * x)) = a * x := by
    rw [mul_assoc (a * h), hc, hgv]
  have hEv : a * h * (a * c) * (a * x) ≠ 0 := by
    intro h0
    have hm := hg.mul_g_mem (h := h) h0
    have := mul_v_of_mem_annL (a := a) hm (s * u * h)
    apply hg.ax
    rw [← hE, ← this]; simp only [mul_assoc]
  obtain ⟨c', hc'⟩ := exists_back_v hl hEv
  have hE' : a * h * (a * c') * (a * h * (a * c) * (a * x)) = a * x := by
    rw [mul_assoc (a * h), hc', hgv]
  have hA := hg.mul_g_mem (h := h)
    (q := a * h * (a * c') * (a * h * (a * c)) - 1) (by rw [sub_mul, one_mul, mul_assoc, hE', sub_self])
  have hB := hg.mul_g_mem (h := h)
    (q := a * h * (a * c) * (a * h * s * u * h) - 1) (by rw [sub_mul, one_mul, mul_assoc, hE, sub_self])
  have hC := hg.mul_g_mem (h := h) (q := a * h - 1) (by rw [sub_mul, one_mul, hgv, sub_self])
  rw [sub_mul, one_mul, ← mk'_eq_iff] at hA hB hC
  refine ⟨u * h * (a * h) * (a * h * (a * c)) * (a * h), ?_⟩
  rw [← mk'_eq_iff]
  simp only [map_mul] at hA hB hC ⊢
  exact corner_alg _ _ _ _ _ _ hA hB hC

/-- Modulo `P = annL x` there is an element `g` (an idempotent of `R/P` generating a minimal
left and right ideal) lying in every two-sided ideal strictly above `P`. -/
theorem Good.exists_gen (hacc : P_88.left R) (hg : Good N x a) :
    ∃ g : R, g ∉ annL x ∧ ∀ I : TwoSidedIdeal R, annL x ≤ I → ¬ I ≤ annL x → g ∈ I := by
  obtain ⟨h, hh⟩ := hg.exists_h hacc
  refine ⟨a * h, hg.g_not_mem hh, fun I hPI hIP => ?_⟩
  obtain ⟨y, hyI, hyP⟩ := not_le_iff_exists_mem_notMem.1 hIP
  rw [mem_annL] at hyP
  push Not at hyP
  obtain ⟨s, hs⟩ := hyP
  have hv : y * s * h * (a * x) ≠ 0 := by rwa [mul_assoc _ h, hh]
  obtain ⟨c, hc⟩ := exists_back_v (hg.lmin hacc) hv
  have hpI : a * c * (y * s * h) ∈ I :=
    I.mul_mem_left _ _ (I.mul_mem_right _ _ (I.mul_mem_right _ _ hyI))
  have hm := hg.mul_g_mem (h := h) (q := a * c * (y * s * h) - 1)
    (by rw [sub_mul, one_mul, mul_assoc, hc, sub_self])
  have := I.sub_mem (I.mul_mem_right _ (a * h) hpI) (hPI hm)
  rwa [sub_mul, one_mul, sub_sub_cancel] at this

/-- `annL x` is right primitive. -/
theorem Good.exists_coreR_eq (hacc : P_88.left R) (hg : Good N x a) :
    ∃ N' : Ideal Rᵐᵒᵖ, N'.IsMaximal ∧ coreR N' = annL x := by
  obtain ⟨h, hh⟩ := hg.exists_h hacc
  have hl := hg.lmin hacc
  let N' : Ideal Rᵐᵒᵖ :=
    { carrier := {s | a * h * s.unop ∈ annL x}
      add_mem' := fun {s t} hs ht => by
        simp only [Set.mem_ofPred_eq, unop_add, mul_add] at *
        exact (annL x).add_mem hs ht
      zero_mem' := by simp
      smul_mem' := fun c s hs => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul] at *
        rw [← mul_assoc]
        exact (annL x).mul_mem_right _ _ hs }
  have hN' : ∀ s : R, op s ∈ N' ↔ a * h * s ∈ annL x := fun _ => Iff.rfl
  refine ⟨N', Ideal.isMaximal_iff.2 ⟨?_, fun J y hNJ hyN hyJ => ?_⟩, ?_⟩
  · rw [← op_one, hN', mul_one]; exact hg.g_not_mem hh
  · rw [← op_unop y, hN'] at hyN
    obtain ⟨z, hz⟩ := hg.exists_g_sub_mem hl hh hyN
    have h1 : op (1 - y.unop * z) ∈ J := hNJ <| by
      rw [hN', mul_sub, mul_one, ← mul_assoc]; exact hz
    have h2 : op (y.unop * z) ∈ J := by
      rw [op_mul, op_unop]; exact J.mul_mem_left _ hyJ
    have := J.add_mem h1 h2
    rwa [← op_add, sub_add_cancel, op_one] at this
  · ext r
    rw [mem_coreR]
    constructor
    · intro hr
      by_contra hrP
      rw [mem_annL] at hrP
      push Not at hrP
      obtain ⟨t, ht⟩ := hrP
      have hv : r * t * h * (a * x) ≠ 0 := by rwa [mul_assoc _ h, hh]
      obtain ⟨c, hc⟩ := exists_back_v hl hv
      have h0 := mul_v_of_mem_annL (a := a) ((hN' _).1 (hr (a * c))) (t * h)
      apply hg.ax
      rw [← hh, ← hc, ← h0]
      simp only [mul_assoc]
    · intro hr s
      rw [hN', ← mul_assoc]
      exact (annL x).mul_mem_left _ _ hr

/-- A simple left module `R/T` with annihilator `annL x` is isomorphic to `R x'` for some
`x' ∈ R x`, so `T` has a nonzero right annihilator. -/
theorem Good.kasch_of_coreL_eq (hacc : P_88.left R) (hg : Good N x a) {T : Ideal R}
    (hT : T.IsMaximal) (hQ : coreL T = annL x) : ∃ w : R, w ≠ 0 ∧ ∀ t ∈ T, t * w = 0 := by
  obtain ⟨h, hh⟩ := hg.exists_h hacc
  have hl := hg.lmin hacc
  have hgQ := hg.g_not_mem hh
  rw [← hQ, mem_coreL] at hgQ
  push Not at hgQ
  obtain ⟨s, hs⟩ := hgQ
  obtain ⟨h1T, hmax⟩ := Ideal.isMaximal_iff.1 hT
  have h1 := hmax (T ⊔ Ideal.span {a * h * s}) (a * h * s) le_sup_left hs
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨t₀, ht₀, y, hy, hty⟩ := Submodule.mem_sup.1 h1
  obtain ⟨r₀, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  -- `r v ↦ r g s + T` is injective on `L = R v`
  have hinj : ∀ r : R, r * (a * h) * s ∈ T → r * (a * x) = 0 := by
    intro r hr
    by_contra hrv
    obtain ⟨c, hc⟩ := exists_back_v hl hrv
    have hm := hg.mul_g_mem (h := h) (q := a * c * r - 1)
      (by rw [sub_mul, one_mul, mul_assoc, hc, sub_self])
    rw [← hQ, mem_coreL] at hm
    have h2 := T.sub_mem (T.mul_mem_left (a * c) hr) (hm s)
    apply hs
    convert h2 using 1
    simp only [sub_mul, one_mul, mul_assoc, sub_sub_cancel]
  refine ⟨r₀ * (a * x), fun h0 => ?_, fun t ht => ?_⟩
  · have hm := hg.mul_g_mem (h := h) h0
    rw [← hQ, mem_coreL] at hm
    apply h1T
    rw [← hty]
    exact T.add_mem ht₀ (by rw [← mul_assoc]; exact hm s)
  · rw [← mul_assoc]
    apply hinj
    have : t * r₀ * (a * h) * s = t * (r₀ * (a * h * s)) := by simp only [mul_assoc]
    rw [this, eq_sub_of_add_eq' hty, mul_sub, mul_one]
    exact T.sub_mem ht (T.mul_mem_left t ht₀)

/-- A good element and any element with the same annihilator generate isomorphic minimal left ideals. -/
theorem Good.lIso_of_annL_eq (hacc : P_88.left R) {N₁ : Ideal Rᵐᵒᵖ} {x₁ x₂ a₁ : R}
    (h₁ : Good N₁ x₁ a₁) (h : annL x₁ = annL x₂) : LIso x₁ x₂ := by
  obtain ⟨k, hk⟩ := h₁.exists_h hacc
  have hl := h₁.lmin hacc
  have hgP := h₁.g_not_mem hk
  rw [h, mem_annL] at hgP
  push Not at hgP
  obtain ⟨s, hs⟩ := hgP
  have hclaim : ∀ r : R, r * (a₁ * x₁) = 0 ↔ r * (a₁ * k * s * x₂) = 0 := by
    intro r
    constructor
    · intro hr
      have := h₁.mul_g_mem (h := k) hr
      rw [h, mem_annL] at this
      rw [← this s]; simp only [mul_assoc]
    · intro hr
      by_contra hrv
      obtain ⟨c, hc⟩ := exists_back_v hl hrv
      have hm := h₁.mul_g_mem (h := k) (q := a₁ * c * r - 1)
        (by rw [sub_mul, one_mul, mul_assoc, hc, sub_self])
      rw [h, mem_annL] at hm
      apply hs
      have hr' : a₁ * c * r * (a₁ * k) * s * x₂ = 0 := by
        rw [← mul_zero (a₁ * c), ← hr]; simp only [mul_assoc]
      have e : a₁ * k * s * x₂ =
          a₁ * c * r * (a₁ * k) * s * x₂ - (a₁ * c * r - 1) * (a₁ * k) * s * x₂ := by
        simp only [sub_mul, one_mul, mul_assoc, sub_sub_cancel]
      rw [e, hr', hm s, sub_zero]
  refine ⟨k * (a₁ * k) * s, ?_, fun r => ?_⟩
  · intro h0
    apply h₁.rmin.1
    rw [← hk]
    exact (hclaim k).2 (by rw [← h0]; simp only [mul_assoc])
  · have e1 : r * x₁ = r * k * (a₁ * x₁) := by rw [mul_assoc, hk]
    have e2 : r * (k * (a₁ * k) * s * x₂) = r * k * (a₁ * k * s * x₂) := by simp only [mul_assoc]
    rw [e1, e2]
    exact hclaim _

end ACCPDual

end DartLean
