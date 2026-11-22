module

public import DartLean.Slop.Rings.R_100255.SandwichNormLowerBound
public import DartLean.Slop.RingProperties.P_16.Def
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! # Sandwich length in Laurent series over a noncommutative ring

This is the algebraic (valuation-theoretic) analogue of the normed engine in
`DartLean/Slop/Rings/R_100255/SandwichNormLowerBound.lean`, for Laurent series `HahnSeries ℤ B` over an arbitrary
unital ring `B`. The central element `t = single 1 1` plays the role of the small scalar, the
`orderTop` valuation replaces the norm, and invertibility of `1 - s` for `0 < orderTop s`
(proved here for noncommutative `B` via power series) replaces the Neumann series.

* `isSimpleRing_hahnSeries`: Laurent series over a simple ring form a simple ring.
* `P_16_of_isSimpleRing`: a simple ring is fully semiprime.
* `mem_nTermSpan_of_sandwich_hahn`: the engine: if `a = ∑_{k<N} x_k a r_k a z_k`, `P` commutes
  with `a`, `Q` is an idempotent with `Q a Q = t^n Q`, and the low–low parts
  `x_k (a - aP) r_k (a - aP) z_k` all have order `> n`, then `Q` is a sum of `N + N` terms `α P β`.
* `not_sandwich_levelSeries`: for orthogonal idempotents `q i`, the level series
  `a = ∑ tⁱ q i` is not a sum of `N` sandwiches as soon as, for infinitely many `i`, `q (i+1)` is not
  a sum of `N + N` terms `α (q 0 + ⋯ + q i) β`.
-/

universe u

namespace DartLean

open HahnSeries

section HahnLaurent

variable {B : Type*} [Ring B]

/-- `tⁿ = single n 1` is central in `HahnSeries ℤ B`. -/
theorem single_one_mul_comm (n : ℤ) (x : HahnSeries ℤ B) :
    single n (1 : B) * x = x * single n 1 := by
  ext a
  rw [coeff_single_mul, coeff_mul_single, one_mul, mul_one]

theorem single_neg_mul_single_one (n : ℤ) :
    (single (-n) (1 : B) : HahnSeries ℤ B) * single n 1 = 1 := by
  rw [single_mul_single, neg_add_cancel, one_mul, single_zero_one]

/-- For a Laurent series `s` over a (possibly noncommutative) ring with `0 < orderTop s`, `1 - s`
is a unit. (Mathlib's `HahnSeries.isUnit_of_orderTop_pos` needs a commutative coefficient ring.) -/
theorem isUnit_one_sub_of_orderTop_pos {s : HahnSeries ℤ B} (hs : 0 < s.orderTop) :
    IsUnit (1 - s) := by
  set φ : PowerSeries B := PowerSeries.mk fun n => s.coeff n with hφ
  have hofs : ofPowerSeries ℤ B φ = s := by
    ext i
    rcases le_or_gt 0 i with hi | hi
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [ofPowerSeries_apply_coeff, hφ, PowerSeries.coeff_mk]
    · rw [coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hi).trans hs),
        ofPowerSeries_apply, embDomain_of_notMem_range]
      rintro ⟨n, hn⟩
      simp only [Nat.castOrderEmbedding_apply] at hn
      omega
  have h0 : s.coeff 0 = 0 := coeff_eq_zero_of_lt_orderTop hs
  have hu : IsUnit (1 - φ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hφ, h0]
  have := hu.map (ofPowerSeries ℤ B)
  rwa [map_sub, map_one, hofs] at this

theorem le_orderTop_mul_of_le {x y : HahnSeries ℤ B} {m n : ℤ}
    (hx : (m : WithTop ℤ) ≤ x.orderTop) (hy : (n : WithTop ℤ) ≤ y.orderTop) :
    ((m + n : ℤ) : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [WithTop.coe_add]
  exact (add_le_add hx hy).trans orderTop_add_le_mul

theorem le_orderTop_sum_of_le {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℤ B) {m : ℤ}
    (h : ∀ i ∈ s, (m : WithTop ℤ) ≤ (f i).orderTop) :
    (m : WithTop ℤ) ≤ (∑ i ∈ s, f i).orderTop := by
  rw [le_orderTop_iff_forall]
  intro j hj
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => le_orderTop_iff_forall.1 (h i hi) j hj

theorem order_le_orderTop' (x : HahnSeries ℤ B) : (x.order : WithTop ℤ) ≤ x.orderTop := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [order_eq_orderTop_of_ne_zero hx]

/-- **Laurent series over a simple ring form a simple ring.** A nonzero two-sided ideal `I` of
`B((t))` has, as its set of degree-0 coefficients of members vanishing in negative degrees, a
nonzero two-sided ideal of `B`; so it contains some `y` with `y = 1 + (terms of positive degree)`,
which is a unit. -/
theorem isSimpleRing_hahnSeries [IsSimpleRing B] : IsSimpleRing (HahnSeries ℤ B) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => ?_
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! h
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (h x hx))
  let J : TwoSidedIdeal B := TwoSidedIdeal.mk'
    {b | ∃ y ∈ I, (0 : WithTop ℤ) ≤ y.orderTop ∧ y.coeff 0 = b}
    ⟨0, I.zero_mem, by simp, rfl⟩
    (by
      rintro _ _ ⟨y₁, h₁, o₁, rfl⟩ ⟨y₂, h₂, o₂, rfl⟩
      exact ⟨y₁ + y₂, I.add_mem h₁ h₂, (le_min o₁ o₂).trans min_orderTop_le_orderTop_add,
        coeff_add⟩)
    (by
      rintro _ ⟨y, h, o, rfl⟩
      exact ⟨-y, I.neg_mem h, by rwa [orderTop_neg], by rw [coeff_neg]⟩)
    (by
      rintro b _ ⟨y, h, o, rfl⟩
      refine ⟨single 0 b * y, I.mul_mem_left _ _ h, ?_, coeff_single_zero_mul⟩
      simpa using le_orderTop_mul_of_le (m := 0) (n := 0) orderTop_single_le o)
    (by
      rintro _ b ⟨y, h, o, rfl⟩
      refine ⟨y * single 0 b, I.mul_mem_right _ _ h, ?_, coeff_mul_single_zero⟩
      simpa using le_orderTop_mul_of_le (m := 0) (n := 0) o orderTop_single_le)
  have hX : x.leadingCoeff ∈ J := by
    refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2
      ⟨single (-x.order) 1 * x, I.mul_mem_left _ _ hxI, ?_, ?_⟩
    · simpa using le_orderTop_mul_of_le (m := -x.order) orderTop_single_le (order_le_orderTop' x)
    · rw [coeff_single_mul, one_mul, zero_sub, neg_neg, leadingCoeff_eq]
  obtain ⟨y, hyI, hy0, hy1⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1
    (IsSimpleRing.one_mem_of_ne_zero_mem J (leadingCoeff_ne_zero.2 hx0) hX)
  have hs : 0 < (1 - y).orderTop := by
    refine lt_of_lt_of_le (b := ((1 : ℤ) : WithTop ℤ)) (by exact_mod_cast zero_lt_one) ?_
    rw [le_orderTop_iff_forall]
    intro j hj
    have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
    rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj' | rfl
    · rw [coeff_sub, coeff_one, le_orderTop_iff_forall.1 hy0 j (by exact_mod_cast hj')]
      simp [hj'.ne]
    · rw [coeff_sub, coeff_one, hy1]
      simp
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_orderTop_pos hs
  rw [sub_sub_cancel] at hu
  have h1 : (1 : HahnSeries ℤ B) ∈ I := by
    have := I.mul_mem_left (↑u⁻¹) _ hyI
    rwa [← hu, Units.inv_mul] at this
  exact eq_top_iff.2 fun z _ => by simpa using I.mul_mem_left z _ h1

end HahnLaurent

/-- **A simple ring is fully semiprime** (`P_16`): its only proper ideal is `⊥`, and if
`a R a = 0` then the right annihilator of `aR` is a two-sided ideal containing `a`; were `a ≠ 0` it
would be everything, so `a = a·1·1 = 0`. -/
theorem P_16_of_isSimpleRing {R : Type u} [Ring R] [IsSimpleRing R] : P_16.left R := by
  intro I hI
  rw [semiprime_quotient_iff]
  obtain rfl := (eq_bot_or_eq_top I).resolve_right hI
  intro a ha
  simp only [TwoSidedIdeal.mem_bot] at ha ⊢
  by_contra h0
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {b | ∀ r, a * r * b = 0}
    (by simp)
    (by intro b c hb hc r; simp [mul_add, hb r, hc r])
    (by intro b hb r; simp [hb r])
    (by intro c b hb r; rw [← mul_assoc, mul_assoc a, hb])
    (by intro b c hb r; rw [← mul_assoc, hb, zero_mul])
  have h1 := IsSimpleRing.one_mem_of_ne_zero_mem J h0
    ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ha)
  have := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 h1 1
  simp only [mul_one] at this
  exact h0 this

section Engine

variable {B : Type*} [Ring B]

/-- **Algebraic sandwich engine for Laurent series.** Let `a = ∑_{k<N} x_k a r_k a z_k` in
`B((t))`, let `P` commute with `a`, and let `Q` be an idempotent of nonnegative order with
`Q a Q = tⁿ Q`. If every low–low part `x_k (a - aP) r_k (a - aP) z_k` has order `≥ K > n`, then
`Q` is a sum of `N + N` terms `α P β`. -/
theorem mem_nTermSpan_of_sandwich_hahn {N : ℕ} {a P Q : HahnSeries ℤ B}
    {x r z : Fin N → HahnSeries ℤ B} {n K : ℤ}
    (ha : a = ∑ k, x k * a * r k * a * z k) (hPa : a * P = P * a)
    (hQ : IsIdempotentElem Q) (hQa : Q * a * Q = single n 1 * Q)
    (hQ0 : ((0 : ℤ) : WithTop ℤ) ≤ Q.orderTop)
    (hlow : ∀ k, (K : WithTop ℤ) ≤ (x k * (a - a * P) * r k * (a - a * P) * z k).orderTop)
    (hnK : n < K) :
    Q ∈ nTermSpan (N + N) P := by
  set al := a - a * P with hal
  set Y : HahnSeries ℤ B :=
    ∑ k, (x k * (a * P) * r k * a * z k + x k * al * r k * (a * P) * z k) with hY
  set L : HahnSeries ℤ B := ∑ k, x k * al * r k * al * z k with hL
  have hsplit : a = Y + L := by
    conv_lhs => rw [ha]
    rw [hY, hL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : x k * a * r k * a * z k =
        x k * (a * P) * r k * a * z k + x k * al * r k * a * z k := by
      rw [hal]; noncomm_ring
    have h3 : x k * al * r k * a * z k =
        x k * al * r k * (a * P) * z k + x k * al * r k * al * z k := by
      rw [hal]; noncomm_ring
    rw [h2, h3]; abel
  have hLo : (K : WithTop ℤ) ≤ L.orderTop :=
    le_orderTop_sum_of_le _ _ fun k _ => hlow k
  set c : HahnSeries ℤ B := single (-n) 1 with hcdef
  have hc : ∀ y, c * y = y * c := single_one_mul_comm (-n)
  have hcn : c * single n 1 = 1 := single_neg_mul_single_one n
  set s := c * (Q * L * Q) with hs
  have hspos : 0 < s.orderTop := by
    have h1 : ((-n + (0 + K + 0) : ℤ) : WithTop ℤ) ≤ s.orderTop :=
      le_orderTop_mul_of_le orderTop_single_le
        (le_orderTop_mul_of_le (le_orderTop_mul_of_le hQ0 hLo) hQ0)
    refine lt_of_lt_of_le ?_ h1
    exact_mod_cast (by omega : (0 : ℤ) < -n + (0 + K + 0))
  obtain ⟨w, hw⟩ : ∃ w, (1 - s) * w = 1 := by
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_orderTop_pos hspos
    exact ⟨↑u⁻¹, by rw [← hu, Units.mul_inv]⟩
  have hQQ : ∀ y, Q * (Q * y) = Q * y := fun y => by rw [← mul_assoc, hQ.eq]
  have hQYQ : c * (Q * Y * Q) = Q - s := by
    have h : Q * a * Q = Q * Y * Q + Q * L * Q := by rw [hsplit]; noncomm_ring
    rw [hQa] at h
    have h' : c * (Q * Y * Q) = c * (single n 1 * Q) - c * (Q * L * Q) := by
      rw [h]; noncomm_ring
    rw [h', ← mul_assoc, hcn, one_mul]
  have hQs : Q * s = s := by
    rw [hs, ← mul_assoc, ← hc Q, mul_assoc]
    simp only [mul_assoc, hQQ]
  set W := c * (w * Q) with hW
  have key : Q = Q * Y * Q * W := by
    have h1 : Q * Y * Q * W = c * (Q * Y * Q) * (w * Q) := by
      rw [hW, ← mul_assoc, ← hc]
    rw [h1, hQYQ]
    have : Q - s = Q * (1 - s) := by rw [mul_sub, mul_one, hQs]
    rw [this, mul_assoc, ← mul_assoc (1 - s), hw, one_mul, hQ.eq]
  refine ⟨Fin.append (fun k => Q * x k * a) (fun k => Q * x k * al * r k),
    Fin.append (fun k => r k * a * z k * Q * W) (fun k => a * z k * Q * W), ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [key]
  rw [hY, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hPa' : ∀ y : HahnSeries ℤ B, a * (P * y) = P * (a * y) := fun y => by
    rw [← mul_assoc, hPa, mul_assoc]
  simp only [mul_assoc, hPa', add_mul, mul_add]

/-- The **level series** `∑_{i ≥ 0} tⁱ q i` of a sequence `q : ℕ → B`. -/
def levelSeries (q : ℕ → B) : HahnSeries ℤ B :=
  ofSuppBddBelow (fun i : ℤ => if 0 ≤ i then q i.toNat else 0)
    ⟨0, fun i hi => by
      by_contra h
      exact hi (by simp [h])⟩

theorem coeff_levelSeries (q : ℕ → B) (i : ℤ) :
    (levelSeries q).coeff i = if 0 ≤ i then q i.toNat else 0 := rfl

/-- **The level series is not a short sandwich.** For mutually orthogonal idempotents `q i` of `B`,
the level series `a = ∑ tⁱ q i ∈ B((t))` is not a sum of `N` sandwiches `x a r a z` as soon as,
for infinitely many `i`, `q (i+1)` is not a sum of `N + N` terms `α (q 0 + ⋯ + q i) β` in
`B((t))`. -/
theorem not_sandwich_levelSeries {N : ℕ} {q : ℕ → B}
    (hq : ∀ i, IsIdempotentElem (q i)) (horth : ∀ i j, i ≠ j → q i * q j = 0)
    (hbad : ∀ i₀, ∃ i ≥ i₀, (HahnSeries.single 0 (q (i + 1)) : HahnSeries ℤ B) ∉
        nTermSpan (N + N) (HahnSeries.single 0 (∑ j ∈ Finset.range (i + 1), q j))) :
    ¬ ∃ x r z : Fin N → HahnSeries ℤ B,
      levelSeries q = ∑ k, x k * levelSeries q * r k * levelSeries q * z k := by
  rintro ⟨x, r, z, ha⟩
  set a := levelSeries q with ha_def
  set D : ℤ := ∑ k, (|(x k).order| + |(r k).order| + |(z k).order|) with hD
  obtain ⟨i, hi, hbadi⟩ := hbad D.toNat
  apply hbadi
  set p := ∑ j ∈ Finset.range (i + 1), q j with hp
  have hqp : ∀ j, q j * p = if j ≤ i then q j else 0 := by
    intro j
    rw [hp, Finset.mul_sum]
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun b _ hb => horth j b (Ne.symm hb))
        (fun h => absurd (Finset.mem_range.2 (by omega)) h), (hq j).eq]
    · exact Finset.sum_eq_zero fun b hb =>
        horth j b (by intro h; subst h; simp at hb; omega)
  have hpq : ∀ j, p * q j = if j ≤ i then q j else 0 := by
    intro j
    rw [hp, Finset.sum_mul]
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun b _ hb => horth b j hb)
        (fun h => absurd (Finset.mem_range.2 (by omega)) h), (hq j).eq]
    · exact Finset.sum_eq_zero fun b hb =>
        horth b j (by intro h; subst h; simp at hb; omega)
  have hPa : a * single 0 p = single 0 p * a := by
    ext j
    rw [coeff_mul_single_zero, coeff_single_zero_mul, ha_def, coeff_levelSeries]
    split_ifs
    · rw [hqp, hpq]
    · simp
  have hQa : single 0 (q (i + 1)) * a * single 0 (q (i + 1)) =
      single ((i : ℤ) + 1) 1 * single 0 (q (i + 1)) := by
    ext j
    rw [coeff_mul_single_zero, coeff_single_zero_mul, coeff_single_mul, one_mul, coeff_single,
      ha_def, coeff_levelSeries]
    by_cases hj : j = (i : ℤ) + 1
    · subst hj
      have : ((i : ℤ) + 1).toNat = i + 1 := by omega
      simp only [this, sub_self, ↓reduceIte]
      split_ifs with h0
      · rw [(hq (i + 1)).eq, (hq (i + 1)).eq]
      · omega
    · have hne : ¬ j - ((i : ℤ) + 1) = 0 := by omega
      simp only [hne, ↓reduceIte]
      split_ifs with h0
      · rw [horth (i + 1) j.toNat (by omega), zero_mul]
      · simp
  have hal : (((i : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (a - a * single 0 p).orderTop := by
    rw [le_orderTop_iff_forall]
    intro j hj
    have hj' : j < (i : ℤ) + 1 := WithTop.coe_lt_coe.1 hj
    rw [coeff_sub, coeff_mul_single_zero, ha_def, coeff_levelSeries]
    split_ifs with h0
    · have hji : j.toNat ≤ i := by omega
      simp only [hqp, hji, ↓reduceIte, sub_self]
    · simp
  have hbound : ∀ k, -D ≤ (x k).order + (r k).order + (z k).order := by
    intro k
    have hle : |(x k).order| + |(r k).order| + |(z k).order| ≤ D :=
      Finset.single_le_sum (f := fun k => |(x k).order| + |(r k).order| + |(z k).order|)
        (fun k _ => by positivity) (Finset.mem_univ k)
    have := neg_abs_le (x k).order
    have := neg_abs_le (r k).order
    have := neg_abs_le (z k).order
    linarith
  refine mem_nTermSpan_of_sandwich_hahn (n := (i : ℤ) + 1) (K := -D + 2 * ((i : ℤ) + 1)) ha hPa
    (by simpa [IsIdempotentElem, single_mul_single] using congrArg (single (0 : ℤ)) (hq (i + 1)).eq)
    hQa orderTop_single_le (fun k => ?_) (by have := Int.self_le_toNat D; omega)
  have h := le_orderTop_mul_of_le (le_orderTop_mul_of_le (le_orderTop_mul_of_le
    (le_orderTop_mul_of_le (order_le_orderTop' (x k)) hal) (order_le_orderTop' (r k))) hal)
    (order_le_orderTop' (z k))
  refine le_trans (WithTop.coe_le_coe.2 ?_) h
  linarith [hbound k]

end Engine

end DartLean
