module

public import DartLean.Slop.Rings.R_100234.NilPolyWords
public import Mathlib.LinearAlgebra.Dimension.Finite

import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section

/-!
# The counting core of Smoktunowicz's construction: Lemma 9 and Theorem 10

A. Smoktunowicz, *Polynomial rings over nil rings need not be nil*, J. Algebra **233** (2000)
427–436, §3.  The lexicographic order on letter-content triples used there is replaced by the
linear key `φ B n = n₀ B² + n₁ B + n₂`, which is injective on triples with entries in `[0, B)`
and additive, so Smoktunowicz's Lemma 8 (order reversal under `n ↦ m - n`) is automatic.

* `lemma9`: if `∑_{a ∈ T p} f (W a) * g (W (n - a)) = 0` for all `n` of total `p + q`, then `f`
  kills every `W a` (`a ∈ T p`) or `g` kills every `W b` (`b ∈ T q`) — `K⟨x,y,z⟩` is a domain.
* `thm10`: if `g (u v) = u f (v)` for words `u, v` of lengths `r > 5p`, `p`, and the forms
  `g (W n)` (`n` of total `N = p + r`) span a space of dimension `< (N / 40)²`, then all
  `g (W n)` vanish.
-/

namespace DartLean

namespace R_100234

open MonoidAlgebra FA

variable {K : Type*} [Field K]

/-! ### The key `φ` -/

/-- The linear key replacing the lexicographic order. -/
def φ (B : ℤ) (n : Fin 3 → ℤ) : ℤ := n 0 * B ^ 2 + n 1 * B + n 2

theorem φ_sub (B : ℤ) (a b : Fin 3 → ℤ) : φ B (a - b) = φ B a - φ B b := by
  simp only [φ, Pi.sub_apply]; ring

theorem φ_add (B : ℤ) (a b : Fin 3 → ℤ) : φ B (a + b) = φ B a + φ B b := by
  simp only [φ, Pi.add_apply]; ring

theorem φ_inj {B : ℤ} {a b : Fin 3 → ℤ} (ha : ∀ i, 0 ≤ a i ∧ a i < B)
    (hb : ∀ i, 0 ≤ b i ∧ b i < B) (h : φ B a = φ B b) : a = b := by
  have hB : 0 < B := by have := ha 0; omega
  simp only [φ] at h
  have h2 : a 2 - b 2 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := B) (x := a 2 - b 2)
      ⟨-((a 0 - b 0) * B + (a 1 - b 1)), by linear_combination h⟩ ?_
    have := ha 2; have := hb 2
    rw [abs_lt]; constructor <;> omega
  have h' : ((a 0 - b 0) * B + (a 1 - b 1)) * B = 0 := by linear_combination h - h2
  have h1' : (a 0 - b 0) * B + (a 1 - b 1) = 0 := by
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact h''
    · omega
  have h1 : a 1 - b 1 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := B) (x := a 1 - b 1) ⟨-(a 0 - b 0), by linear_combination h1'⟩ ?_
    have := ha 1; have := hb 1
    rw [abs_lt]; constructor <;> omega
  have h0' : (a 0 - b 0) * B = 0 := by linear_combination h1' - h1
  have h0 : a 0 - b 0 = 0 := by
    rcases mul_eq_zero.mp h0' with h'' | h''
    · exact h''
    · omega
  funext i
  fin_cases i <;> simp <;> omega

theorem mem_T_bound {p : ℕ} {n : Fin 3 → ℤ} (h : n ∈ T p) (i : Fin 3) :
    0 ≤ n i ∧ n i ≤ p := by
  obtain ⟨h0, ht⟩ := mem_T.mp h
  have := h0 0; have := h0 1; have := h0 2
  refine ⟨h0 i, ?_⟩
  simp only [tot] at ht
  fin_cases i <;> simp <;> omega

theorem W_eq_zero_of_notMem_T {q : ℕ} {m : Fin 3 → ℤ} (ht : tot m = q) (hm : m ∉ T q) :
    W K m = 0 := by
  have : ¬ ∀ i, 0 ≤ m i := fun h => hm (mem_T.mpr ⟨h, ht⟩)
  push Not at this
  obtain ⟨i, hi⟩ := this
  exact W_eq_zero_of_neg hi

/-! ### Lemma 9 -/

/-- **Smoktunowicz, Lemma 9.** -/
theorem lemma9 (p q : ℕ) (f g : FA K (Fin 3) →ₗ[K] FA K (Fin 3))
    (h : ∀ n : Fin 3 → ℤ, tot n = p + q → ∑ a ∈ T p, f (W K a) * g (W K (n - a)) = 0) :
    (∀ a ∈ T p, f (W K a) = 0) ∨ (∀ b ∈ T q, g (W K b) = 0) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a1, ha1, hfa1⟩, ⟨b1, hb1, hgb1⟩⟩ := hcon
  set B : ℤ := p + q + 1
  obtain ⟨a0, ha0, hmina⟩ := ((T p).filter fun a => f (W K a) ≠ 0).exists_min_image (φ B)
    ⟨a1, Finset.mem_filter.mpr ⟨ha1, hfa1⟩⟩
  obtain ⟨b0, hb0, hminb⟩ := ((T q).filter fun b => g (W K b) ≠ 0).exists_min_image (φ B)
    ⟨b1, Finset.mem_filter.mpr ⟨hb1, hgb1⟩⟩
  rw [Finset.mem_filter] at ha0 hb0
  have hn : tot (a0 + b0) = p + q := by
    rw [tot_add, (mem_T.mp ha0.1).2, (mem_T.mp hb0.1).2]
  have key := h (a0 + b0) hn
  rw [Finset.sum_eq_single a0] at key
  · rw [add_sub_cancel_left] at key
    exact mul_ne_zero ha0.2 hb0.2 key
  · intro r hr hra
    by_cases hfr : f (W K r) = 0
    · rw [hfr, zero_mul]
    · have hle := hmina r (Finset.mem_filter.mpr ⟨hr, hfr⟩)
      have hne : φ B r ≠ φ B a0 := fun he => hra (φ_inj
        (fun i => by have := mem_T_bound hr i; omega)
        (fun i => by have := mem_T_bound ha0.1 i; omega) he)
      have hlt : φ B (a0 + b0 - r) < φ B b0 := by
        rw [φ_sub, φ_add]; omega
      have htq : tot (a0 + b0 - r) = q := by
        rw [tot_sub, hn, (mem_T.mp hr).2]; ring
      by_cases hm : a0 + b0 - r ∈ T q
      · by_cases hg : g (W K (a0 + b0 - r)) = 0
        · rw [hg, mul_zero]
        · exact absurd (hminb _ (Finset.mem_filter.mpr ⟨hm, hg⟩)) (not_le.mpr hlt)
      · rw [W_eq_zero_of_notMem_T htq hm, map_zero, mul_zero]
  · intro h'; exact absurd ha0.1 h'

/-! ### Theorem 10 -/

/-- Bilinear extension of `g (u v) = u f (v)`. -/
theorem g_mul_of_words {p r : ℕ} {f g : FA K (Fin 3) →ₗ[K] FA K (Fin 3)}
    (hg : ∀ u v : Wd, u.toList.length = r → v.toList.length = p → g (ofW u * ofW v) = ofW u * f (ofW v))
    {x y : FA K (Fin 3)} (hx : IsHomog x r) (hy : IsHomog y p) : g (x * y) = x * f y := by
  refine IsHomog.induction hx (P := fun z => g (z * y) = z * f y) (by simp) ?_ ?_
  · intro a b ha hb; rw [add_mul, map_add, ha, hb, add_mul]
  · intro u c hu
    refine IsHomog.induction hy (P := fun z => g (c • ofW u * z) = c • ofW u * f z)
      (by simp) ?_ ?_
    · intro a b ha hb; rw [mul_add, map_add, ha, hb, map_add, mul_add]
    · intro v d hv
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hg u v hu hv, map_smul,
        smul_mul_assoc, mul_smul_comm]

theorem g_W_expand {p r : ℕ} {f g : FA K (Fin 3) →ₗ[K] FA K (Fin 3)}
    (hg : ∀ u v : Wd, u.toList.length = r → v.toList.length = p → g (ofW u * ofW v) = ofW u * f (ofW v))
    {n : Fin 3 → ℤ} (hn : tot n = r + p) :
    g (W K n) = ∑ a ∈ T r, W K a * f (W K (n - a)) := by
  rw [W_split r p n hn, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine g_mul_of_words hg (isHomog_W (mem_T.mp ha).2) (isHomog_W ?_)
  rw [tot_sub, hn, (mem_T.mp ha).2]; ring

/-- The index set of Theorem 10. -/
noncomputable def Sset (N : ℕ) : Finset (Fin 3 → ℤ) :=
  ((Finset.range (N / 40)) ×ˢ (Finset.range (N / 40))).image fun xy =>
    ![((N / 3 + xy.1 : ℕ) : ℤ), ((N / 3 + xy.2 : ℕ) : ℤ),
      (N : ℤ) - 2 * ((N / 3 : ℕ) : ℤ) - xy.1 - xy.2]

theorem card_Sset (N : ℕ) : (Sset N).card = (N / 40) ^ 2 := by
  rw [Sset, Finset.card_image_of_injective, Finset.card_product, Finset.card_range, sq]
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add] at h0 h1
  simp only [Prod.mk.injEq]
  omega

theorem mem_Sset_bound {p N : ℕ} (h6 : 6 * p < N) (hN : 1000 ≤ N) {n : Fin 3 → ℤ}
    (hn : n ∈ Sset N) : n ∈ T N ∧ ∀ i, (p : ℤ) < n i := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hn
  simp only [Finset.mem_product, Finset.mem_range] at hxy
  have hc : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
  have hc' : N < 3 * (N / 3) + 3 := by omega
  have hl : 40 * (N / 40) ≤ N := Nat.mul_div_le N 40
  refine ⟨mem_T.mpr ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> simp <;> omega
  · simp [tot]
    ring
  · fin_cases i <;> simp <;> omega

/-- **Smoktunowicz, Theorem 10.** -/
theorem thm10 (p r : ℕ) (h6 : 6 * p < p + r) (hN : 1000 ≤ p + r)
    (f g : FA K (Fin 3) →ₗ[K] FA K (Fin 3))
    (hg : ∀ u v : Wd, u.toList.length = r → v.toList.length = p → g (ofW u * ofW v) = ofW u * f (ofW v))
    (hdim : Module.finrank K (Submodule.span K ((fun n => g (W K n)) '' (T (p + r) : Set _))) <
      ((p + r) / 40) ^ 2) :
    ∀ n ∈ T (p + r), g (W K n) = 0 := by
  classical
  set N := p + r with hNdef
  set S := Sset N
  have hSb := fun n (hn : n ∈ S) => mem_Sset_bound h6 hN hn
  have htotN : ∀ n ∈ T N, tot n = (r + p : ℕ) := fun n hn => by
    rw [(mem_T.mp hn).2, hNdef, add_comm]
  -- linear dependence among the `g (W n)`, `n ∈ S`
  set V := Submodule.span K ((fun n => g (W K n)) '' (T N : Set _))
  have hdep : ¬ LinearIndependent K (fun n : S => g (W K n.val)) := by
    intro hli
    have hfin : ((fun n => g (W K n)) '' (T N : Set _)).Finite := (T N).finite_toSet.image _
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K hfin
    let v : S → V := fun n => ⟨g (W K n.val), Submodule.subset_span ⟨n.val, (hSb n.val n.property).1, rfl⟩⟩
    have hv : LinearIndependent K v := LinearIndependent.of_comp V.subtype hli
    have := hv.fintype_card_le_finrank
    rw [Fintype.card_coe, card_Sset] at this
    omega
  obtain ⟨l, hl, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let l' : (Fin 3 → ℤ) → K := fun n => if h : n ∈ S then l ⟨n, h⟩ else 0
  have hsum : ∑ n ∈ S, l' n • g (W K n) = 0 := by
    rw [← hl, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [l', n.property]
  have h2 : ∑ a ∈ T r, W K a * (∑ n ∈ S, l' n • f (W K (n - a))) = 0 := by
    rw [← hsum]
    simp_rw [Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [g_W_expand hg (htotN n (hSb n hn).1), Finset.smul_sum]
  have h3 := eq_zero_of_sum_W_mul _ h2
  set B : ℤ := N + 1 with hB
  have hbS : ∀ n ∈ S, ∀ i, 0 ≤ n i ∧ n i < B := fun n hn i => by
    have := mem_T_bound (hSb n hn).1 i; omega
  obtain ⟨j, hj, hjmax⟩ := (S.filter fun n => l' n ≠ 0).exists_max_image (φ B)
    ⟨i0.val, Finset.mem_filter.mpr ⟨i0.property, by simp [l', i0.property, hi0]⟩⟩
  rw [Finset.mem_filter] at hj
  have hfW : ∀ q ∈ T p, f (W K q) = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨p1, hp1, hfp1⟩ := hc
    obtain ⟨q, hq, hmin⟩ := ((T p).filter fun q => f (W K q) ≠ 0).exists_min_image (φ B)
      ⟨p1, Finset.mem_filter.mpr ⟨hp1, hfp1⟩⟩
    rw [Finset.mem_filter] at hq
    set a := j - q with ha_def
    have ha : a ∈ T r := by
      refine mem_T.mpr ⟨fun i => ?_, ?_⟩
      · have := (hSb j hj.1).2 i; have := mem_T_bound hq.1 i
        simp only [ha_def, Pi.sub_apply]; omega
      · rw [tot_sub, (mem_T.mp (hSb j hj.1).1).2, (mem_T.mp hq.1).2, hNdef]; push_cast; ring
    have key := h3 a ha
    rw [Finset.sum_eq_single j] at key
    · rw [show j - a = q by simp [ha_def]] at key
      exact hq.2 ((smul_eq_zero.mp key).resolve_left hj.2)
    · intro n hn hnj
      by_cases hln : l' n = 0
      · simp [hln]
      have hle := hjmax n (Finset.mem_filter.mpr ⟨hn, hln⟩)
      have hne : φ B n ≠ φ B j := fun he => hnj (φ_inj (hbS n hn) (hbS j hj.1) he)
      have hlt : φ B (n - a) < φ B q := by
        rw [φ_sub, ha_def, φ_sub]; omega
      have htot : tot (n - a) = p := by
        rw [tot_sub, (mem_T.mp (hSb n hn).1).2, (mem_T.mp ha).2, hNdef]; push_cast; ring
      by_cases hm : n - a ∈ T p
      · by_cases hf : f (W K (n - a)) = 0
        · simp [hf]
        · exact absurd (hmin _ (Finset.mem_filter.mpr ⟨hm, hf⟩)) (not_le.mpr hlt)
      · simp [W_eq_zero_of_notMem_T htot hm]
    · intro h; exact absurd hj.1 h
  intro n hn
  rw [g_W_expand hg (htotN n hn)]
  refine Finset.sum_eq_zero fun a ha => ?_
  have htot : tot (n - a) = p := by
    rw [tot_sub, (mem_T.mp hn).2, (mem_T.mp ha).2, hNdef]; push_cast; ring
  by_cases hm : n - a ∈ T p
  · rw [hfW _ hm, mul_zero]
  · rw [W_eq_zero_of_notMem_T htot hm, map_zero, mul_zero]

end R_100234

end DartLean
