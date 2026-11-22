module

public import DartLean.Slop.Matrix.HahnMatrixRank
public import DartLean.Slop.Valuation.HahnSandwich

@[expose] public section

/-! # Descending a finite-term span in `B((t))` to a finite level

Let `B` be the union of an increasing chain of subrings, presented as injective ring homs
`of n : G n →+* B` with increasing ranges covering `B`. If a constant idempotent `C q` is a sum of
`m` terms `α * C P * β` in `B((t))`, then already at some finite level `n` (indeed at every
sufficiently large level) the pulled-back `C q'` is a sum of `m` terms `α' * C P' * β'` in
`(G n)((t))`.

Proof: truncate the `α k`, `β k` to their finitely many coefficients in a window `[-L, L]`, where
`-L` bounds all their orders. The truncated sum `X` then agrees with `C q` up to order `≥ 1`. All
the finitely many coefficients involved live in one level, where `u = 1 - Q (Q - X) Q` is a unit
(`isUnit_one_sub_of_orderTop_pos`, valid over noncommutative coefficients), and
`Q = Q X Q u⁻¹ Q` exhibits `Q = C q'` as a sum of `m` terms. -/

namespace DartLean

open HahnSeries

section Level

variable {B : Type*} [Ring B] {G : ℕ → Type*} [∀ n, Ring (G n)] (of : ∀ n, G n →+* B)

/-- Finitely many elements of an increasing union all lie in every sufficiently large level. -/
theorem exists_level_forall_mem_range
    (hmono : ∀ n n', n ≤ n' → ∀ y : G n, ∃ y' : G n', of n' y' = of n y)
    (hcover : ∀ x : B, ∃ n, ∃ y : G n, of n y = x) (S : Finset B) :
    ∃ N, ∀ n, N ≤ n → ∀ x ∈ S, ∃ y : G n, of n y = x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S _ ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨na, ya, hya⟩ := hcover a
    refine ⟨max N na, fun n hn x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · obtain ⟨y', hy'⟩ := hmono na n (le_of_max_le_right hn) ya
      exact ⟨y', hy'.trans hya⟩
    · exact hN n (le_of_max_le_left hn) x hx

end Level

section Truncation

variable {R : Type*} [Ring R]

omit [Ring R] in
/-- A lower bound for the support of a Laurent series. -/
theorem neg_abs_order_le_orderTop [Zero R] (x : HahnSeries ℤ R) :
    ((-|x.order| : ℤ) : WithTop ℤ) ≤ x.orderTop := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · calc ((-|x.order| : ℤ) : WithTop ℤ) ≤ (x.order : WithTop ℤ) :=
          WithTop.coe_le_coe.mpr (neg_abs_le _)
      _ = x.orderTop := order_eq_orderTop_of_ne_zero hx

theorem zero_le_orderTop_C (r : R) : ((0 : ℤ) : WithTop ℤ) ≤ (C r : HahnSeries ℤ R).orderTop := by
  rw [le_orderTop_iff_forall]
  intro j hj
  rw [C_apply, coeff_single_of_ne]
  exact ne_of_lt (WithTop.coe_lt_coe.mp hj)

/-- `orderTop` is unchanged by `hahnMap` along an injective ring hom. -/
theorem le_orderTop_hahnMap_iff {S : Type*} [Ring S] {f : R →+* S} (hf : Function.Injective f)
    (x : HahnSeries ℤ R) (i : WithTop ℤ) :
    i ≤ (hahnMap f x).orderTop ↔ i ≤ x.orderTop := by
  simp only [le_orderTop_iff_forall, coeff_hahnMap, map_eq_zero_iff f hf]

end Truncation

section Main

variable {B : Type*} [Ring B] {G : ℕ → Type*} [∀ n, Ring (G n)] (of : ∀ n, G n →+* B)

/-- **Descent of a finite-term span to a finite level.** If `C q` (with `q` idempotent) is a sum of
`m` terms `α * C P * β` in `B((t))`, and `B` is the increasing union of the injective images of the
rings `G n`, then for all sufficiently large `n` the preimages `q', P'` satisfy the same relation
in `(G n)((t))`. -/
theorem exists_level_mem_nTermSpan
    (hof : ∀ n, Function.Injective (of n))
    (hmono : ∀ n n', n ≤ n' → ∀ y : G n, ∃ y' : G n', of n' y' = of n y)
    (hcover : ∀ x : B, ∃ n, ∃ y : G n, of n y = x)
    {m : ℕ} {q P : B} (hq : IsIdempotentElem q)
    (h : (C q : HahnSeries ℤ B) ∈ nTermSpan m (C P)) :
    ∃ N, ∀ n, N ≤ n → ∃ q' P' : G n, of n q' = q ∧ of n P' = P ∧
      (C q' : HahnSeries ℤ (G n)) ∈ nTermSpan m (C P') := by
  classical
  obtain ⟨α, β, hαβ⟩ := h
  -- a common lower bound `-L` for all orders, and the window `[-L, L]`
  set L : ℤ := ∑ k, (|(α k).order| + |(β k).order|) with hL
  have hαL : ∀ k, |(α k).order| ≤ L := fun k =>
    le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (Finset.single_le_sum (f := fun k => |(α k).order| + |(β k).order|)
        (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k))
  have hβL : ∀ k, |(β k).order| ≤ L := fun k =>
    le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (Finset.single_le_sum (f := fun k => |(α k).order| + |(β k).order|)
        (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k))
  have hlow : ∀ x : HahnSeries ℤ B, |x.order| ≤ L → ∀ g : ℤ, g < -L → x.coeff g = 0 :=
    fun x hx g hg => le_orderTop_iff_forall.mp
      ((WithTop.coe_le_coe.mpr (neg_le_neg hx)).trans (neg_abs_order_le_orderTop x)) g
      (WithTop.coe_lt_coe.mpr hg)
  set W : Finset ℤ := Finset.Ico (-L) (L + 1) with hW
  set S : Finset B := {q, P} ∪
    ((Finset.univ ×ˢ W).image fun kg : Fin m × ℤ => (α kg.1).coeff kg.2) ∪
    ((Finset.univ ×ˢ W).image fun kg : Fin m × ℤ => (β kg.1).coeff kg.2) with hS
  obtain ⟨N, hN⟩ := exists_level_forall_mem_range of hmono hcover S
  refine ⟨N, fun n hn => ?_⟩
  set pull : B → G n := Function.invFun (of n) with hpull
  have hpullS : ∀ x ∈ S, of n (pull x) = x := fun x hx => Function.invFun_eq (hN n hn x hx)
  -- truncation of a series to the window, pulled back to level `n`
  let trunc (x : HahnSeries ℤ B) : HahnSeries ℤ (G n) :=
    { coeff := fun g => if g ∈ W then pull (x.coeff g) else 0
      isPWO_support' := (W.finite_toSet.subset fun g hg => by
        by_contra hgW
        exact hg (ite_eq_right_iff.mpr fun h => absurd h hgW)).isPWO }
  have htrunc_coeff : ∀ (x : HahnSeries ℤ B), (∀ g ∈ W, x.coeff g ∈ S) → ∀ g,
      (hahnMap (of n) (trunc x)).coeff g = if g ∈ W then x.coeff g else 0 := by
    intro x hx g
    rw [coeff_hahnMap]
    change of n (if g ∈ W then pull (x.coeff g) else 0) = _
    split_ifs with hg
    · exact hpullS _ (hx g hg)
    · exact map_zero _
  have hαS : ∀ k, ∀ g ∈ W, (α k).coeff g ∈ S := fun k g hg =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(k, g), Finset.mem_product.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩))
  have hβS : ∀ k, ∀ g ∈ W, (β k).coeff g ∈ S := fun k g hg =>
    Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(k, g), Finset.mem_product.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩)
  -- orders of the truncations and of the tails
  have htail : ∀ x : HahnSeries ℤ B, |x.order| ≤ L → (∀ g ∈ W, x.coeff g ∈ S) →
      ((L + 1 : ℤ) : WithTop ℤ) ≤ (x - hahnMap (of n) (trunc x)).orderTop := by
    intro x hxL hxS
    rw [le_orderTop_iff_forall]
    intro g hg
    rw [coeff_sub, htrunc_coeff x hxS]
    split_ifs with hgW
    · exact sub_self _
    · rw [sub_zero]
      refine hlow x hxL g ?_
      by_contra hgL
      exact hgW (Finset.mem_Ico.mpr ⟨not_lt.mp hgL, WithTop.coe_lt_coe.mp hg⟩)
  have hhead : ∀ x : HahnSeries ℤ B, (∀ g ∈ W, x.coeff g ∈ S) →
      ((-L : ℤ) : WithTop ℤ) ≤ (hahnMap (of n) (trunc x)).orderTop := by
    intro x hxS
    rw [le_orderTop_iff_forall]
    intro g hg
    rw [htrunc_coeff x hxS, ite_eq_right_iff]
    exact fun hgW => absurd (Finset.mem_Ico.mp hgW).1 (not_le.mpr (WithTop.coe_lt_coe.mp hg))
  have hlowTop : ∀ x : HahnSeries ℤ B, |x.order| ≤ L → ((-L : ℤ) : WithTop ℤ) ≤ x.orderTop :=
    fun x hx => (WithTop.coe_le_coe.mpr (neg_le_neg hx)).trans (neg_abs_order_le_orderTop x)
  -- the data at level `n`
  have hqS : q ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hPS : P ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  set q' := pull q with hq'
  set P' := pull P with hP'
  have hq'q : of n q' = q := hpullS q hqS
  have hP'P : of n P' = P := hpullS P hPS
  refine ⟨q', P', hq'q, hP'P, ?_⟩
  set Φ : HahnSeries ℤ (G n) →+* HahnSeries ℤ B := hahnMap (of n) with hΦ
  set α' : Fin m → HahnSeries ℤ (G n) := fun k => trunc (α k) with hα'
  set β' : Fin m → HahnSeries ℤ (G n) := fun k => trunc (β k) with hβ'
  set Q : HahnSeries ℤ (G n) := C q' with hQ
  set X : HahnSeries ℤ (G n) := ∑ k, α' k * C P' * β' k with hX
  have hΦQ : Φ Q = C q := by rw [hΦ, hQ, hahnMap_C, hq'q]
  have hΦX : Φ X = ∑ k, Φ (α' k) * C P * Φ (β' k) := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, hΦ, hahnMap_C, hP'P]
  -- `C q - Φ X` has order at least `1`
  have hdiff : ((1 : ℤ) : WithTop ℤ) ≤ (Φ (Q - X)).orderTop := by
    rw [map_sub, hΦQ, hΦX, hαβ, ← Finset.sum_sub_distrib]
    refine le_orderTop_sum_of_le _ _ fun k _ => ?_
    have hsplit : α k * C P * β k - Φ (α' k) * C P * Φ (β' k) =
        (α k - Φ (α' k)) * C P * β k + Φ (α' k) * C P * (β k - Φ (β' k)) := by noncomm_ring
    rw [hsplit]
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ ((α k - Φ (α' k)) * C P * β k).orderTop := by
      have := le_orderTop_mul_of_le (le_orderTop_mul_of_le (htail (α k) (hαL k) (hαS k))
        (zero_le_orderTop_C P)) (hlowTop (β k) (hβL k))
      rwa [show L + 1 + 0 + -L = 1 by ring] at this
    have h2 : ((1 : ℤ) : WithTop ℤ) ≤ (Φ (α' k) * C P * (β k - Φ (β' k))).orderTop := by
      have := le_orderTop_mul_of_le (le_orderTop_mul_of_le (hhead (α k) (hαS k))
        (zero_le_orderTop_C P)) (htail (β k) (hβL k) (hβS k))
      rwa [show -L + 0 + (L + 1) = 1 by ring] at this
    exact (le_min h1 h2).trans min_orderTop_le_orderTop_add
  rw [hΦ, le_orderTop_hahnMap_iff (hof n)] at hdiff
  -- invert `1 - Q (Q - X) Q` at level `n`
  have hq'idem : q' * q' = q' := hof n (by rw [map_mul, hq'q, hq.eq])
  have hQQ : Q * Q = Q := by rw [hQ, ← map_mul, hq'idem]
  set s : HahnSeries ℤ (G n) := Q * (Q - X) * Q with hs
  have hspos : 0 < s.orderTop := by
    have := le_orderTop_mul_of_le (le_orderTop_mul_of_le (zero_le_orderTop_C q') hdiff)
      (zero_le_orderTop_C q')
    rw [show (0 : ℤ) + 1 + 0 = 1 by ring] at this
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr one_pos) this
  obtain ⟨w, hw⟩ := (isUnit_one_sub_of_orderTop_pos hspos).exists_right_inv
  have hQs : Q * (1 - s) = Q * X * Q := by
    have h3 : Q * (Q * (Q - X) * Q) = Q - Q * X * Q := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hQQ]
    rw [hs, mul_sub, mul_one, h3, sub_sub_cancel]
  have hQeq : Q = Q * X * Q * w * Q := by
    calc Q = Q * ((1 - s) * w) * Q := by rw [hw, mul_one, hQQ]
      _ = Q * (1 - s) * w * Q := by simp only [mul_assoc]
      _ = Q * X * Q * w * Q := by rw [hQs]
  refine ⟨fun k => Q * α' k, fun k => β' k * Q * w * Q, hQeq.trans ?_⟩
  rw [hX, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc]

/-- `exists_level_mem_nTermSpan` at a single level above any prescribed `n₀`. -/
theorem exists_level_ge_mem_nTermSpan
    (hof : ∀ n, Function.Injective (of n))
    (hmono : ∀ n n', n ≤ n' → ∀ y : G n, ∃ y' : G n', of n' y' = of n y)
    (hcover : ∀ x : B, ∃ n, ∃ y : G n, of n y = x)
    {m : ℕ} {q P : B} (hq : IsIdempotentElem q)
    (h : (C q : HahnSeries ℤ B) ∈ nTermSpan m (C P)) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ ∃ q' P' : G n, of n q' = q ∧ of n P' = P ∧
      (C q' : HahnSeries ℤ (G n)) ∈ nTermSpan m (C P') := by
  obtain ⟨N, hN⟩ := exists_level_mem_nTermSpan of hof hmono hcover hq h
  exact ⟨max N n₀, le_max_right _ _, hN _ (le_max_left _ _)⟩

end Main

end DartLean
