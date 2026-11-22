module

public import DartLean.Slop.OreExtension.SkewLaurentStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Rings.R_45.Def
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_65.Def

@[expose] public section

/-! # `R_45`: ring-property facts

Proofs of `P_m` facts about `R_45` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000003` (simple) holds for `RING_000045`**: the skew Laurent ring `k[x, x⁻¹; σ]` is
simple as soon as no positive power of `σ` is the identity (`SkewLaurent.isSimpleRing_of_outerTwist`),
which is exactly `R_45.outerTwist`, DaRT's "`σ` has infinite order". `P_3` is a
`SymmetricRingProperty`, so this covers both recorded sides. -/
@[dart_ring_property]
theorem P_3_R_45 (prm : R_45.Param.{u}) : P_3 (R_45 prm) :=
  SkewLaurent.isSimpleRing_of_outerTwist (R_45.outerTwist prm)

end

section

open SkewMonoidAlgebra Multiplicative


/-! ### `RING_000045` does not have stable range 1 (`PROP_000027`)

`SkewLaurent.not_isStableRange1`, made explicit.  In `L = k[t, t⁻¹; σ]` take `α ∉ {0, 1}`,
`b = t² − α`, `a = 1 + t`, `c = (α − 1)⁻¹`.  Then `c(t − 1)·a − c·b = c(α − 1) = 1`, so the stable
range condition would give `y` with `a − y c b` a unit `d tⁿ`.  So `1 + t − d tⁿ = w b` for some
`w`.  Since `b` only involves even powers of `t`, projecting onto the parity class of `n + 1`
commutes with right multiplication by `b`, and kills `d tⁿ`: the projection of the left side is a
single monomial `t^r` (`r ∈ {0, 1}`), which has width `0`, while a nonzero multiple of `b` has
width `≥ 2`. -/

namespace SkewLaurent

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k]

/-- `cf (f·tⁿ) m = cf f (m − n)`. -/
lemma cf_mul_T (f : SkewLaurent k) (n m : ℤ) : cf (f * T n) m = cf f (m - n) := by
  rw [cf_mul, Finset.sum_eq_single (m - n)]
  · simp
  · intro i _ hi
    rw [cf_T, ite_eq_right (by omega), sg_zero_eq, mul_zero]
  · intro h
    have : cf f (m - n) = 0 := by
      by_contra hc
      exact h (mem_zsupp.2 hc)
    rw [this, zero_mul]

/-- The projection onto the exponents `≡ r (mod 2)`. -/
noncomputable def par (r : ℤ) (f : SkewLaurent k) : SkewLaurent k :=
  ofCoeff (f.coeff.filter fun g => toAdd g % 2 = r)

lemma cf_par (r : ℤ) (f : SkewLaurent k) (m : ℤ) :
    cf (par r f) m = if m % 2 = r then cf f m else 0 := by
  simp [par, cf, Finsupp.filter_apply]

/-- Right multiplication by the even element `t² − α` commutes with the parity projections. -/
lemma par_mul_even (r : ℤ) (z : SkewLaurent k) (α : k) :
    par r (z * (T 2 - Cc α)) = par r z * (T 2 - Cc α) := by
  refine ext_cf fun m => ?_
  simp only [cf_par, mul_sub, cf_sub, cf_mul_T, cf_mul_Cc]
  have h : (m - 2) % 2 = m % 2 := by omega
  rw [h]
  split_ifs <;> simp

lemma two_le_width_even {α : k} (hα : α ≠ 0) : 2 ≤ width (T 2 - Cc α : SkewLaurent k) := by
  have h2 : cf (T 2 - Cc α : SkewLaurent k) 2 ≠ 0 := by simp
  have h0 : cf (T 2 - Cc α : SkewLaurent k) 0 ≠ 0 := by simpa using hα
  have := le_deg h2
  have := ord_le h0
  simp only [width]
  omega

/-- **`k[t, t⁻¹; σ]` does not have stable range one** as soon as `k` has an element other than
`0` and `1`. -/
theorem not_stableRangeOne {α : k} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ¬ ∀ a b x : SkewLaurent k, x * a + b = 1 → ∃ y, IsUnit (a + y * b) := by
  intro h
  set b : SkewLaurent k := T 2 - Cc α with hb
  set c : k := (α - 1)⁻¹ with hc
  have hc1 : c * α - c = 1 := by
    rw [← mul_sub_one, hc, inv_mul_cancel₀ (sub_ne_zero.mpr hα1)]
  have hid : Cc c * (T 1 - T 0) * (T 0 + T 1) + -(Cc c * b) = 1 := by
    have h1 : (T 1 - T 0 : SkewLaurent k) * (T 0 + T 1) = T 2 - T 0 := by
      simp only [sub_mul, mul_add, T_mul_T]
      norm_num
    rw [mul_assoc, h1, ← mul_neg, ← mul_add, hb, T_zero,
      show (T 2 - 1 + -(T 2 - Cc α) : SkewLaurent k) = Cc α - Cc 1 by rw [Cc_one]; abel,
      mul_sub, Cc_mul_Cc, Cc_mul_Cc, mul_one, ← Cc_one, ← hc1, sub_eq_iff_eq_add, ← Cc_add,
      sub_add_cancel]
  obtain ⟨y, hy⟩ := h _ _ _ hid
  set u := T 0 + T 1 + y * -(Cc c * b) with hu
  have hu0 : u ≠ 0 := hy.ne_zero
  set n := deg u
  set d := cf u n
  have hus : u = single (ofAdd n) d := eq_single_of_width_eq_zero hu0 (width_eq_zero_of_isUnit hy)
  set w := y * Cc c
  have hw : T 0 + T 1 - single (ofAdd n) d = w * b := by
    rw [← hus, hu, mul_neg, ← mul_assoc]
    abel
  set r := (n + 1) % 2
  have hr : par r (T 0 + T 1 - single (ofAdd n) d : SkewLaurent k) = T r := by
    refine ext_cf fun m => ?_
    simp only [cf_par, cf_sub, cf_add, cf_T, cf_single]
    split_ifs <;> (try omega) <;> simp
  have hpar := congrArg (par r) hw
  rw [hr, hb, par_mul_even, ← hb] at hpar
  by_cases hz : par r w = 0
  · rw [hz, zero_mul] at hpar
    exact T_ne_zero r hpar
  · have hb0 : b ≠ 0 := by
      intro h0
      have := congrArg (cf · 2) h0
      simp [hb] at this
    have h1 := width_mul hz hb0
    rw [← hpar, show width (T r : SkewLaurent k) = 0 from width_single one_ne_zero r] at h1
    have := two_le_width_even (k := k) hα0
    rw [← hb] at this
    omega

end SkewLaurent

/-- **`RING_000045` does not have stable range one** (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_45 (prm : R_45.Param.{u}) : ¬ P_27 (R_45 prm) := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset prm.k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  exact SkewLaurent.not_stableRangeOne hα.1 hα.2

end

section

/-! ### `RING_000045` is a left principal ideal domain (`PROP_000065`)

`R_45 = k[x, x⁻¹; σ]` is a domain, and every left ideal is principal by the left division
algorithm (`SkewLaurent.exists_leftDiv`, giving `IsPrincipalIdealRing (SkewLaurent k)` in
`DartLean/Slop/OreExtension/SkewLaurent.lean`). -/

/-- **`PROP_000065` (principal ideal domain) on the left for `RING_000045`.** -/
@[dart_ring_property]
theorem P_65_left_R_45 (prm : R_45.Param.{u}) : P_65.left (R_45 prm) := by
  dsimp [P_65, RingProperty.left, R_45]
  exact ⟨inferInstance, inferInstance⟩

end

section

/-! ### `RING_000045` is involutive (`PROP_000163`)

The identity on `k` together with `x ↦ x⁻¹` is an involutive anti-automorphism of
`k[x, x⁻¹; σ]` (`SkewLaurent.starRing`, `DartLean/Slop/OreExtension/SkewLaurentStar.lean`). -/

/-- **`PROP_000163` (involutive) for `RING_000045`.** -/
@[dart_ring_property]
theorem P_163_R_45 (prm : R_45.Param.{u}) : P_163 (R_45 prm) :=
  ⟨SkewLaurent.starRing (k := prm.k)⟩

end

end DartLean
