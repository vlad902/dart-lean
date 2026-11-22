module

public import DartLean.Slop.OreExtension.SkewLaurent

@[expose] public section

open SkewMonoidAlgebra Multiplicative

namespace DartLean

namespace SkewLaurent

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k]

/-! # Right division with remainder in a skew Laurent ring

`DartLean/Slop/OreExtension/SkewLaurent.lean` proves the *left* division algorithm `exists_leftDiv`
(`p = d·g + r`) and deduces `IsPrincipalIdealRing (SkewLaurent k)`.  This file is its mirror image:
`exists_rightDiv` (`p = g·d + r`) and hence `IsPrincipalIdealRing (SkewLaurent k)ᵐᵒᵖ`, i.e.
**every right ideal is principal too**.

The mirror is not free.  Right multiplication by a monomial rescales the `m`-th coefficient by
`σᵐ(b)` rather than by `b`, so the reduction step has to solve `cf f n · σⁿ(b) = cf h N`, i.e.
`b = σ^(−n)((cf f n)⁻¹ · cf h N)`; the bottom step is even simpler because `σ⁰ = id`.  Everything
else is the same width-shrinking induction as in the left version, run on `h − f·q` instead of
`h − q·f`. -/

/-- One step of top reduction on the right: kill the coefficient of `h` in degree `N`. -/
lemma rreduce_top_step {f h : SkewLaurent k} {n N : ℤ} (hfs : SuppIn f 0 n) (hfn : cf f n ≠ 0)
    (hhs : SuppIn h 0 N) (hnN : n ≤ N) : ∃ q, SuppIn (h - f * q) 0 (N - 1) := by
  set b : k := sg (-n) ((cf f n)⁻¹ * cf h N) with hb
  refine ⟨single (ofAdd (N - n)) b, ?_⟩
  set q : SkewLaurent k := single (ofAdd (N - n)) b with hq
  have hqs : SuppIn q (N - n) (N - n) := suppIn_single
  have hfq : SuppIn (f * q) 0 N := by
    have := hfs.mul hqs
    exact this.mono (by omega) (by omega)
  have hcq : cf q (N - n) = b := by rw [hq, cf_single]; simp
  have hcfq : cf (f * q) N = cf h N := by
    have hmt := cf_mul_top hfs hqs
    rw [show n + (N - n) = N by omega] at hmt
    rw [hmt, hcq, hb, ← sg_add, show n + -n = (0 : ℤ) by omega, sg_zero]
    exact mul_inv_cancel_left₀ hfn _
  intro m hm
  rw [cf_sub] at hm
  have h1 : 0 ≤ m ∧ m ≤ N := by
    by_cases hc : cf h m = 0
    · have : cf (f * q) m ≠ 0 := by intro hz; rw [hc, hz] at hm; simp at hm
      exact hfq m this
    · exact hhs m hc
  refine ⟨h1.1, ?_⟩
  rcases lt_or_eq_of_le h1.2 with hlt | heq
  · omega
  · exfalso; rw [heq, hcfq] at hm; simp at hm

lemma rreduce_top {f : SkewLaurent k} {n : ℤ} (hfs : SuppIn f 0 n) (hfn : cf f n ≠ 0)
    (_hn : 0 ≤ n) :
    ∀ (N : ℤ) (h : SkewLaurent k), SuppIn h 0 N → ∃ q, SuppIn (h - f * q) 0 (n - 1) := by
  intro N
  rcases le_or_gt N (n - 1) with hle | hgt
  · exact fun h hh => ⟨0, by simpa using hh.mono le_rfl hle⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, N = n + j := ⟨(N - n).toNat, by omega⟩
    subst hj
    clear hgt
    induction j with
    | zero =>
      intro h hh
      obtain ⟨q, hq⟩ := rreduce_top_step hfs hfn (by simpa using hh) le_rfl
      exact ⟨q, by simpa using hq⟩
    | succ j ih =>
      intro h hh
      obtain ⟨q₁, hq₁⟩ := rreduce_top_step hfs hfn
        (show SuppIn h 0 (n + (j + 1 : ℕ)) by exact_mod_cast hh) (by push_cast; omega)
      obtain ⟨q₂, hq₂⟩ := ih (h - f * q₁) (by
        refine hq₁.mono le_rfl ?_
        push_cast; omega)
      refine ⟨q₁ + q₂, ?_⟩
      have : h - f * (q₁ + q₂) = h - f * q₁ - f * q₂ := by rw [mul_add]; abel
      rw [this]; exact hq₂

/-- One step of bottom reduction on the right: kill the coefficient of `h` in degree `m < 0`. -/
lemma rreduce_bot_step {f h : SkewLaurent k} {n m N : ℤ} (hfs : SuppIn f 0 n) (hf0 : cf f 0 ≠ 0)
    (hhs : SuppIn h m N) : ∃ q, SuppIn (h - f * q) (m + 1) (max N (m + n)) := by
  refine ⟨single (ofAdd m) ((cf f 0)⁻¹ * cf h m), ?_⟩
  set q : SkewLaurent k := single (ofAdd m) ((cf f 0)⁻¹ * cf h m) with hq
  have hqs : SuppIn q m m := suppIn_single
  have hfq : SuppIn (f * q) m (m + n) := by
    have := hfs.mul hqs
    exact this.mono (by omega) (by omega)
  have hcq : cf q m = (cf f 0)⁻¹ * cf h m := by rw [hq, cf_single]; simp
  have hcfq : cf (f * q) m = cf h m := by
    have hmb := cf_mul_bot hfs hqs
    rw [show (0 : ℤ) + m = m by omega] at hmb
    rw [hmb, hcq, sg_zero]
    exact mul_inv_cancel_left₀ hf0 _
  intro j hj
  rw [cf_sub] at hj
  have h1 : m ≤ j ∧ j ≤ max N (m + n) := by
    by_cases hc : cf h j = 0
    · have : cf (f * q) j ≠ 0 := by intro hz; rw [hc, hz] at hj; simp at hj
      have := hfq j this
      exact ⟨this.1, le_trans this.2 (le_max_right _ _)⟩
    · have := hhs j hc
      exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩
  refine ⟨?_, h1.2⟩
  rcases lt_or_eq_of_le h1.1 with hlt | heq
  · omega
  · exfalso; rw [← heq, hcfq] at hj; simp at hj

lemma rreduce_bot {f : SkewLaurent k} {n : ℤ} (hfs : SuppIn f 0 n) (hf0 : cf f 0 ≠ 0)
    (_hn : 0 ≤ n) :
    ∀ (j : ℕ) (m N : ℤ) (h : SkewLaurent k), m = -(j : ℤ) → SuppIn h m N →
      ∃ q, SuppIn (h - f * q) 0 (max N n) := by
  intro j
  induction j with
  | zero =>
    intro m N h hm hh
    exact ⟨0, by simpa using hh.mono (by omega) (le_max_left _ _)⟩
  | succ j ih =>
    intro m N h hm hh
    obtain ⟨q₁, hq₁⟩ := rreduce_bot_step hfs hf0 hh
    obtain ⟨q₂, hq₂⟩ := ih (m + 1) (max N (m + n)) (h - f * q₁) (by push_cast at hm ⊢; omega) hq₁
    refine ⟨q₁ + q₂, ?_⟩
    have he : h - f * (q₁ + q₂) = h - f * q₁ - f * q₂ := by rw [mul_add]; abel
    rw [he]
    refine hq₂.mono le_rfl ?_
    have hm0 : m ≤ 0 := by omega
    exact max_le (max_le (le_max_left _ _)
      (le_trans (by omega : m + n ≤ n) (le_max_right N n))) (le_max_right _ _)

lemma rexists_reduce {f : SkewLaurent k} {n : ℤ} (hfs : SuppIn f 0 n) (hf0 : cf f 0 ≠ 0)
    (hfn : cf f n ≠ 0) (hn : 0 ≤ n) (h : SkewLaurent k) :
    ∃ q, SuppIn (h - f * q) 0 (n - 1) := by
  obtain ⟨m, N, hm, hN, hh⟩ : ∃ m N : ℤ, m ≤ 0 ∧ 0 ≤ N ∧ SuppIn h m N := by
    rcases eq_or_ne h 0 with rfl | hne
    · exact ⟨0, 0, le_rfl, le_rfl, suppIn_zero 0 0⟩
    · exact ⟨min (ord h) 0, max (deg h) 0, min_le_right _ _, le_max_right _ _,
        (suppIn_self hne).mono (min_le_left _ _) (le_max_left _ _)⟩
  obtain ⟨q₁, hq₁⟩ := rreduce_bot hfs hf0 hn (-m).toNat m N h (by omega) hh
  obtain ⟨q₂, hq₂⟩ := rreduce_top hfs hfn hn (max N n) (h - f * q₁) hq₁
  refine ⟨q₁ + q₂, ?_⟩
  have he : h - f * (q₁ + q₂) = h - f * q₁ - f * q₂ := by rw [mul_add]; abel
  rw [he]; exact hq₂

/-- **Right division with remainder** in the skew Laurent ring, with `width` as the size
function. -/
theorem exists_rightDiv (g : SkewLaurent k) (hg : g ≠ 0) (p : SkewLaurent k) :
    ∃ d r : SkewLaurent k, p = g * d + r ∧ (r = 0 ∨ width r < width g) := by
  set g₀ : SkewLaurent k := g * T (-(ord g)) with hg₀def
  have hT : (T (-(ord g)) : SkewLaurent k) ≠ 0 := T_ne_zero _
  have hg₀ : g₀ ≠ 0 := mul_ne_zero hg hT
  have hordg₀ : ord g₀ = 0 := by
    rw [hg₀def, ord_mul hg hT, ord_T]; omega
  have hdegg₀ : deg g₀ = (width g : ℤ) := by
    have h1 := ord_le_deg hg
    rw [hg₀def, deg_mul hg hT, deg_T]
    simp only [width]; omega
  set n : ℤ := (width g : ℤ) with hn
  have hns : SuppIn g₀ 0 n := by
    have := suppIn_self hg₀
    rw [hordg₀, hdegg₀] at this; exact this
  have hf0 : cf g₀ 0 ≠ 0 := by have := cf_ord_ne_zero hg₀; rwa [hordg₀] at this
  have hfn : cf g₀ n ≠ 0 := by have := cf_deg_ne_zero hg₀; rwa [hdegg₀] at this
  obtain ⟨q, hq⟩ := rexists_reduce hns hf0 hfn (by positivity) p
  refine ⟨T (-(ord g)) * q, p - g₀ * q, ?_, ?_⟩
  · rw [← mul_assoc, ← hg₀def]; abel
  · rcases eq_or_ne (p - g₀ * q) 0 with h0 | h0
    · exact Or.inl h0
    · right
      have := hq.width_le
      have hwg : 0 < width g := by
        obtain ⟨j, hj⟩ := (zsupp_nonempty h0)
        have := hq j (mem_zsupp.1 hj)
        omega
      omega

/-- **Every *right* ideal of a skew Laurent ring over a field is principal.** -/
instance : IsPrincipalIdealRing (SkewLaurent k)ᵐᵒᵖ := by
  refine DartLean.isPrincipalIdealRing_of_leftDiv (fun x => width (MulOpposite.unop x))
    fun g hg p => ?_
  have hg0 : MulOpposite.unop g ≠ 0 := fun h => hg (MulOpposite.unop_injective h)
  obtain ⟨d, r, hpr, hrd⟩ := exists_rightDiv (MulOpposite.unop g) hg0 (MulOpposite.unop p)
  exact ⟨MulOpposite.op d, MulOpposite.op r,
    MulOpposite.unop_injective (by simpa using hpr), by simpa using hrd⟩

end SkewLaurent

end DartLean
