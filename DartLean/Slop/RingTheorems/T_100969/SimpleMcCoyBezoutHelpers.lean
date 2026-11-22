module

public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo
public import DartLean.Slop.RingTheorems.T_569


@[expose] public section

/-! # Simple right McCoy rings: common right annihilators and Bezout

Write `r(x) = {s : x s = 0}` and `Z_ℓ = {x : r(x) ≠ 0}` (the left zero-divisors).

* `exists_common_of_finset` / `exists_common_rightAnn`: in a simple right McCoy
  ring every finite subset of `Z_ℓ` has a common nonzero right annihilator.  Given `x₀ c = 0`
  (`c ≠ 0`) and `a ≠ 0` killed on the right by every `xᵢ`, write `1 = ∑ⱼ qⱼ x₀ a pⱼ` (if
  `x₀ a = 0` then `a` itself works), put `Z = ∑_{i,j} a pⱼ xᵢ t^{d(i,j)}` (distinct positive
  degrees), so `Z² = 0`, and test right McCoy on `f = x₀ (1 + Z)`, `g = (1 - Z) c`.
* `add_ne_one`: in particular `u + v = 1` is impossible for `u, v ∈ Z_ℓ`.
* `exists_mul_rightRegular`: every nonzero `x` has some `x p` with `r(x p) = 0`.
* `exists_disjoint_rightAnn` (simple rings only): for `n ≠ 0` some `z ≠ 0` has `zR ∩ r(n) = 0`.
* `isDomain_of_isBezout` (T_100974 core): simple ∧ right McCoy ∧ left Bezout ⟹ domain.
* `isDomain_of_isBezout_op` (T_100969 core): simple ∧ right McCoy ∧ right Bezout ⟹ domain.
-/

namespace DartLean.SimpleMcCoy

open Polynomial

universe u

variable {R : Type u} [Ring R]

/-- Inductive step of `exists_common_rightAnn`. In a simple right McCoy ring, if `x₀ c = 0` with `c
≠ 0` and `a ≠ 0` is a common right annihilator of the finite set `S`, then `x₀` and `S` have a
common nonzero right annihilator. -/
theorem exists_common_of_finset [IsSimpleRing R] (hMc : P_156.right R) (S : Finset R)
    {a : R} (ha : a ≠ 0) (hSa : ∀ x ∈ S, x * a = 0) {x₀ c : R} (hc : c ≠ 0)
    (hx₀c : x₀ * c = 0) : ∃ r : R, r ≠ 0 ∧ x₀ * r = 0 ∧ ∀ x ∈ S, x * r = 0 := by
  classical
  by_cases hxa : x₀ * a = 0
  · exact ⟨a, ha, hxa, hSa⟩
  obtain ⟨k, q, p, hqp⟩ := SimpleRing.exists_sum_mul_mul_eq_one hxa
  let deg : S × Fin k → ℕ := fun ij => (Fintype.equivFin (S × Fin k) ij).val + 1
  have hdeg : Function.Injective deg := fun i j h =>
    (Fintype.equivFin (S × Fin k)).injective (Fin.ext (by simpa [deg] using h))
  have hdeg0 : ∀ ij, deg ij ≠ 0 := fun ij => Nat.succ_ne_zero _
  let coef : S × Fin k → R := fun ij => a * p ij.2 * ij.1.val
  let Z : R[X] := ∑ ij, monomial (deg ij) (coef ij)
  have hZ0 : Z.coeff 0 = 0 := by
    simp only [Z, finsetSum_coeff, coeff_monomial]
    exact Finset.sum_eq_zero fun ij _ => by simp
  have hZc : ∀ ij, Z.coeff (deg ij) = coef ij := by
    intro ij
    simp only [Z, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single ij]
    · simp
    · intro b _ hb
      simp [hdeg.ne hb]
    · simp
  have hZZ : Z * Z = 0 := by
    simp only [Z, Finset.sum_mul_sum, monomial_mul_monomial]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : coef i * coef j = 0 := by
      simp only [coef]
      rw [show a * p i.2 * i.1.val * (a * p j.2 * j.1.val)
          = a * p i.2 * (i.1.val * a) * p j.2 * j.1.val by simp only [mul_assoc],
        hSa _ i.1.property]
      simp
    rw [this, monomial_zero_right]
  have h11 : (1 + Z) * (1 - Z) = 1 := by
    rw [mul_sub, mul_one, add_mul, one_mul, hZZ, add_zero, add_sub_cancel_right]
  have hfg : (C x₀ * (1 + Z)) * ((1 - Z) * C c) = 0 := by
    calc (C x₀ * (1 + Z)) * ((1 - Z) * C c) = C x₀ * ((1 + Z) * (1 - Z)) * C c := by
          simp only [mul_assoc]
      _ = 0 := by rw [h11, mul_one, ← C_mul, hx₀c, C_0]
  have hf0 : (C x₀ * (1 + Z)).coeff 0 = x₀ := by
    rw [coeff_C_mul, coeff_add, AddMonoidAlgebra.coeff_one_zero, hZ0, add_zero, mul_one]
  have hg0 : ((1 - Z) * C c).coeff 0 = c := by
    rw [coeff_mul_C, coeff_sub, AddMonoidAlgebra.coeff_one_zero, hZ0, sub_zero, one_mul]
  have hfc : ∀ ij, (C x₀ * (1 + Z)).coeff (deg ij) = x₀ * coef ij := by
    intro ij
    rw [coeff_C_mul, coeff_add, coeff_one, hZc]
    simp [hdeg0 ij]
  have hx₀ : x₀ ≠ 0 := fun h => hxa (by rw [h, zero_mul])
  have hf : C x₀ * (1 + Z) ≠ 0 := fun h => hx₀ (by rw [← hf0, h, coeff_zero])
  have hg : (1 - Z) * C c ≠ 0 := fun h => hc (by rw [← hg0, h, coeff_zero])
  obtain ⟨r, hr, hfr⟩ := McCoyKaschQD.exists_mul_coeff_eq_zero_of_P_156_right hMc hf hg hfg
  refine ⟨r, hr, by simpa [hf0] using hfr 0, fun x hx => ?_⟩
  calc x * r = (∑ j, q j * (x₀ * a) * p j) * x * r := by rw [hqp, one_mul]
    _ = ∑ j, q j * ((C x₀ * (1 + Z)).coeff (deg (⟨x, hx⟩, j)) * r) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfc]
        simp only [coef, mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hfr, mul_zero]

/-- In a simple right McCoy ring every finite set of left zero-divisors has a
common nonzero right annihilator. -/
theorem exists_common_rightAnn [IsSimpleRing R] (hMc : P_156.right R) (S : Finset R)
    (hS : ∀ x ∈ S, ∃ c : R, c ≠ 0 ∧ x * c = 0) : ∃ r : R, r ≠ 0 ∧ ∀ x ∈ S, x * r = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x₀ S _ IH =>
    obtain ⟨a, ha, hSa⟩ := IH fun x hx => hS x (Finset.mem_insert_of_mem hx)
    obtain ⟨c, hc, hxc⟩ := hS x₀ (Finset.mem_insert_self _ _)
    obtain ⟨r, hr, h0, hS'⟩ := exists_common_of_finset hMc S ha hSa hc hxc
    exact ⟨r, hr, Finset.forall_mem_insert _ _ _ |>.mpr ⟨h0, hS'⟩⟩

/-- In a simple right McCoy ring, `1` is not a sum of two left zero-divisors (`Z_ℓ` is additive
and proper). -/
theorem add_ne_one [IsSimpleRing R] (hMc : P_156.right R) {u v c d : R} (hc : c ≠ 0)
    (huc : u * c = 0) (hd : d ≠ 0) (hvd : v * d = 0) : u + v ≠ 1 := by
  classical
  intro h
  obtain ⟨r, hr, h0, h1⟩ :=
    exists_common_of_finset hMc {v} hd (by simpa using hvd) hc huc
  apply hr
  calc r = (u + v) * r := by rw [h, one_mul]
    _ = 0 := by rw [add_mul, h0, h1 v (Finset.mem_singleton_self v), add_zero]

/-- In a simple right McCoy ring every nonzero right ideal `xR` contains an element with zero
right annihilator. -/
theorem exists_mul_rightRegular [IsSimpleRing R] (hMc : P_156.right R) {x : R} (hx : x ≠ 0) :
    ∃ p : R, ∀ c : R, x * p * c = 0 → c = 0 := by
  classical
  obtain ⟨k, q, p, hqp⟩ := SimpleRing.exists_sum_mul_mul_eq_one hx
  by_contra h
  push Not at h
  obtain ⟨r, hr, hS⟩ := exists_common_rightAnn hMc (Finset.univ.image fun j => x * p j) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro j
    obtain ⟨c, hc, hc0⟩ := h (p j)
    exact ⟨c, hc0, hc⟩)
  apply hr
  calc r = (∑ j, q j * x * p j) * r := by rw [hqp, one_mul]
    _ = ∑ j, q j * (x * p j * r) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun j _ => by
        rw [hS _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), mul_zero]

/-- In a simple ring, every `n ≠ 0` has a nonzero `z` with `zR ∩ r(n) = 0`: otherwise `r(n)`
would be an essential right ideal, and the elements with essential right annihilator form a
two-sided ideal not containing `1`. -/
theorem exists_disjoint_rightAnn [IsSimpleRing R] {n : R} (hn : n ≠ 0) :
    ∃ z : R, z ≠ 0 ∧ ∀ t : R, z * t ≠ 0 → n * (z * t) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  let Q : R → Prop := fun x => ∀ z : R, z ≠ 0 → ∃ t : R, z * t ≠ 0 ∧ x * (z * t) = 0
  have hQn : Q n := h
  have hQ0 : Q 0 := fun z hz => ⟨1, by rwa [mul_one], zero_mul _⟩
  have hQadd : ∀ x y, Q x → Q y → Q (x + y) := by
    intro x y hx hy z hz
    obtain ⟨t, hzt, hxt⟩ := hx z hz
    obtain ⟨t', hztt, hyt⟩ := hy (z * t) hzt
    refine ⟨t * t', by rwa [← mul_assoc], ?_⟩
    calc (x + y) * (z * (t * t')) = x * (z * t) * t' + y * (z * t * t') := by noncomm_ring
      _ = 0 := by rw [hxt, hyt, zero_mul, add_zero]
  have hQl : ∀ s x, Q x → Q (s * x) := by
    intro s x hx z hz
    obtain ⟨t, hzt, hxt⟩ := hx z hz
    exact ⟨t, hzt, by rw [mul_assoc, hxt, mul_zero]⟩
  have hQr : ∀ x s, Q x → Q (x * s) := by
    intro x s hx z hz
    by_cases hsz : s * z = 0
    · exact ⟨1, by rwa [mul_one], by rw [mul_one, mul_assoc, hsz, mul_zero]⟩
    · obtain ⟨t, hszt, hxt⟩ := hx (s * z) hsz
      refine ⟨t, fun h0 => hszt (by rw [mul_assoc, h0, mul_zero]), ?_⟩
      rw [mul_assoc, ← mul_assoc s, hxt]
  obtain ⟨k, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hn
  have hQ1 : Q 1 := hst ▸ Finset.sum_induction _ Q hQadd hQ0
    fun i _ => hQr _ _ (hQl _ _ hQn)
  obtain ⟨t, ht, ht0⟩ := hQ1 1 one_ne_zero
  exact ht (by simpa using ht0)

/-- **T_100974 core.**  A simple, right McCoy, left Bezout ring is a domain.

Left Bezout makes `Rx + Ry` cyclic; `add_ne_one`
forces `Rx ∩ Ry ≠ 0` for `x, y ≠ 0` (left uniform), and then the right zero-divisors
`{x : ∃ s ≠ 0, s x = 0}` are closed under the ring operations, so by simplicity they are `0`. -/
theorem isDomain_of_isBezout [IsSimpleRing R] (hMc : P_156.right R) (hB : IsBezout R) :
    IsDomain R := by
  classical
  -- Step 1: left uniform.
  have huni : ∀ x y : R, x ≠ 0 → y ≠ 0 → ∃ p q : R, p * x = q * y ∧ p * x ≠ 0 := by
    intro x y hx hy
    by_contra hne
    push Not at hne
    obtain ⟨w, hw⟩ := IsBezout.isPrincipal_of_FG (Ideal.span {x, y})
      ⟨{x, y}, by simp [Finset.coe_insert, Finset.coe_singleton]⟩
    have hspan : Ideal.span {x, y} = Ideal.span {w} := hw
    have hwmem : w ∈ Ideal.span {x, y} := hspan ▸ Ideal.mem_span_singleton_self w
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hwmem
    have mem_w : ∀ z ∈ Ideal.span ({x, y} : Set R), ∃ s, s * w = z := fun z hz =>
      Ideal.mem_span_singleton'.mp (hspan ▸ hz)
    have hax : a * x ∈ Ideal.span ({x, y} : Set R) :=
      Ideal.mul_mem_left _ a (Ideal.subset_span (by simp))
    obtain ⟨s, hs⟩ := mem_w _ hax
    have hxw := mem_w x (Ideal.subset_span (by simp))
    have hyw := mem_w y (Ideal.subset_span (by simp))
    have key : ((1 - s) * a) * x = (s * b) * y := by
      have : s * (a * x + b * y) = a * x := by rw [hab, hs]
      rw [mul_add] at this
      calc ((1 - s) * a) * x = a * x - s * (a * x) := by noncomm_ring
        _ = s * (b * y) := (eq_sub_of_add_eq' this).symm
        _ = (s * b) * y := by rw [mul_assoc]
    have h1 : ((1 - s) * a) * x = 0 := hne _ _ key
    have h2 : (s * b) * y = 0 := key ▸ h1
    by_cases hax0 : a * x = 0
    · obtain ⟨t, ht⟩ := hxw
      rw [← hab, hax0, zero_add] at ht
      exact hx (by simpa using hne 1 (t * b) (by rw [one_mul, ← ht, mul_assoc]))
    by_cases hby0 : b * y = 0
    · obtain ⟨t, ht⟩ := hyw
      rw [← hab, hby0, add_zero] at ht
      have := hne (t * a) 1 (by rw [one_mul, ← ht, mul_assoc])
      exact hy (by rw [← ht, ← mul_assoc, this])
    exact add_ne_one hMc hax0 (by rw [← mul_assoc, h1]) hby0 (by rw [← mul_assoc, h2])
      (sub_add_cancel 1 s)
  -- Step 2: the right zero-divisors form a two-sided ideal, hence vanish.
  let Q : R → Prop := fun x => ∃ s : R, s ≠ 0 ∧ s * x = 0
  have hQ0 : Q 0 := ⟨1, one_ne_zero, mul_zero 1⟩
  have hQadd : ∀ x y, Q x → Q y → Q (x + y) := by
    rintro x y ⟨s, hs, hsx⟩ ⟨s', hs', hsy⟩
    obtain ⟨p, q, hpq, hp⟩ := huni s s' hs hs'
    refine ⟨p * s, hp, ?_⟩
    rw [mul_add, mul_assoc, hsx, mul_zero, zero_add, hpq, mul_assoc, hsy, mul_zero]
  have hQl : ∀ r x, Q x → Q (r * x) := by
    rintro r x ⟨s, hs, hsx⟩
    by_cases hr : r = 0
    · exact ⟨1, one_ne_zero, by rw [hr, zero_mul, mul_zero]⟩
    obtain ⟨p, q, hpq, hp⟩ := huni r s hr hs
    refine ⟨p, fun h0 => hp (by rw [h0, zero_mul]), ?_⟩
    rw [← mul_assoc, hpq, mul_assoc, hsx, mul_zero]
  have hQr : ∀ x r, Q x → Q (x * r) := by
    rintro x r ⟨s, hs, hsx⟩
    exact ⟨s, hs, by rw [← mul_assoc, hsx, zero_mul]⟩
  have hnzd : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨k, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hne.2
    have hQ1 : Q 1 := hst ▸ Finset.sum_induction _ Q hQadd hQ0
      fun i _ => hQr _ _ (hQl _ _ ⟨a, hne.1, hab⟩)
    obtain ⟨s, hs, hs1⟩ := hQ1
    exact hs (by simpa using hs1)
  exact NoZeroDivisors.to_isDomain R

/-- **T_100969 core.**  A simple, right McCoy, right Bezout ring is a domain.

If not, a square-zero `n ≠ 0` exists (prime non-domain).  `exists_mul_rightRegular` gives
`y = n p` with `r(y) = 0` (so `y ∈ r(n)`), `exists_disjoint_rightAnn` gives `z ≠ 0` with
`zR ∩ r(n) = 0`, and `k = z p'` with `r(k) = 0`; then `yR ∩ kR = 0`.  Right Bezout gives
`yR + kR = wR`, `w = y a + k b`, `y = w α`, `k = w β`; comparing components gives
`a α = 1 = b β`, `b α = 0`, so `α a` is an idempotent other than `0, 1`, contradicting
`T_569` (simple ∧ not strongly connected ⟹ not McCoy). -/
theorem isDomain_of_isBezout_op [IsSimpleRing R] (hMc : P_156.right R) (hB : IsBezout Rᵐᵒᵖ) :
    IsDomain R := by
  classical
  have hnzd : NoZeroDivisors R := by
    refine ⟨fun {a₀ b₀} hab => ?_⟩
    by_contra hne
    push Not at hne
    -- a square-zero element
    obtain ⟨s₀, hs₀⟩ : ∃ s, b₀ * s * a₀ ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨k, s, t, hst⟩ := SimpleRing.exists_sum_mul_mul_eq_one hne.2
      apply hne.1
      calc a₀ = (∑ i, s i * b₀ * t i) * a₀ := by rw [hst, one_mul]
        _ = ∑ i, s i * (b₀ * t i * a₀) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
        _ = 0 := by simp [h]
    set n := b₀ * s₀ * a₀ with hn_def
    have hnn : n * n = 0 := by
      rw [hn_def, show b₀ * s₀ * a₀ * (b₀ * s₀ * a₀) = b₀ * s₀ * (a₀ * b₀) * s₀ * a₀ by
        simp only [mul_assoc], hab]
      simp
    obtain ⟨p₀, hy⟩ := exists_mul_rightRegular hMc hs₀
    set y := n * p₀ with hy_def
    have hny : n * y = 0 := by rw [hy_def, ← mul_assoc, hnn, zero_mul]
    obtain ⟨z, hz, hzn⟩ := exists_disjoint_rightAnn hs₀
    obtain ⟨p₁, hk⟩ := exists_mul_rightRegular hMc hz
    set k := z * p₁ with hk_def
    have hdisj : ∀ u v : R, y * u = k * v → k * v = 0 := by
      intro u v huv
      by_contra hkv
      apply hzn (p₁ * v) (by rwa [← mul_assoc])
      rw [show z * (p₁ * v) = k * v by rw [hk_def, mul_assoc], ← huv, ← mul_assoc, hny,
        zero_mul]
    have hy' : ∀ c, y * c = 0 → c = 0 := fun c hc => hy c (by rw [← hc, hy_def])
    have hk' : ∀ c, k * c = 0 → c = 0 := fun c hc => hk c (by rw [← hc, hk_def])
    -- right Bezout on `yR + kR`
    obtain ⟨w', hw⟩ := IsBezout.isPrincipal_of_FG
      (Ideal.span {MulOpposite.op y, MulOpposite.op k})
      ⟨{MulOpposite.op y, MulOpposite.op k}, by simp [Finset.coe_insert, Finset.coe_singleton]⟩
    have hspan : Ideal.span {MulOpposite.op y, MulOpposite.op k} = Ideal.span {w'} := hw
    obtain ⟨a', b', hab'⟩ :=
      Ideal.mem_span_pair.mp (hspan ▸ Ideal.mem_span_singleton_self w')
    obtain ⟨α', hα'⟩ := Ideal.mem_span_singleton'.mp
      (hspan ▸ Ideal.subset_span (by simp) : MulOpposite.op y ∈ Ideal.span {w'})
    obtain ⟨β', hβ'⟩ := Ideal.mem_span_singleton'.mp
      (hspan ▸ Ideal.subset_span (by simp) : MulOpposite.op k ∈ Ideal.span {w'})
    set w := w'.unop
    set a := a'.unop
    set b := b'.unop
    set α := α'.unop
    set β := β'.unop
    have hw' : y * a + k * b = w := by
      simpa [a, b, w] using congrArg MulOpposite.unop hab'
    have hα : w * α = y := by simpa [α, w] using congrArg MulOpposite.unop hα'
    have hβ : w * β = k := by simpa [β, w] using congrArg MulOpposite.unop hβ'
    have e1 : y * (1 - a * α) = k * (b * α) := by
      have : y = (y * a + k * b) * α := by rw [hw', hα]
      calc y * (1 - a * α) = y - y * a * α := by noncomm_ring
        _ = (y * a + k * b) * α - y * a * α := by rw [← this]
        _ = k * (b * α) := by noncomm_ring
    have e2 : y * (a * β) = k * (1 - b * β) := by
      have : k = (y * a + k * b) * β := by rw [hw', hβ]
      calc y * (a * β) = (y * a + k * b) * β - k * b * β := by noncomm_ring
        _ = k - k * b * β := by rw [← this]
        _ = k * (1 - b * β) := by noncomm_ring
    have hbα : b * α = 0 := hk' _ (hdisj _ _ e1)
    have haα : a * α = 1 := by
      have := hy' _ (by rw [e1, hbα, mul_zero] : y * (1 - a * α) = 0)
      exact (sub_eq_zero.mp this).symm
    have hbβ : b * β = 1 := (sub_eq_zero.mp (hk' _ (hdisj _ _ e2))).symm
    have hidem : IsIdempotentElem (α * a) := by
      change α * a * (α * a) = α * a
      rw [show α * a * (α * a) = α * (a * α) * a by simp only [mul_assoc], haα, mul_one]
    have h37 : ¬ P_37 R := by
      intro h
      rcases h _ hidem with h0 | h1
      · exact one_ne_zero (calc (1 : R) = a * α * (a * α) := by rw [haα, mul_one]
          _ = a * (α * a) * α := by simp only [mul_assoc]
          _ = 0 := by rw [h0]; simp)
      · exact one_ne_zero (calc (1 : R) = b * β := hbβ.symm
          _ = b * (α * a) * β := by rw [h1, mul_one]
          _ = b * α * a * β := by simp only [mul_assoc]
          _ = 0 := by rw [hbα]; simp)
    exact (T_569_and ⟨(inferInstance : IsSimpleRing R), h37⟩).2 hMc
  exact NoZeroDivisors.to_isDomain R

end DartLean.SimpleMcCoy
