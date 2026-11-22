module

public import DartLean.Slop.Rings.R_200.Derivation

@[expose] public noncomputable section

/-! # `RING_000200`: supports of the derivations, and `D = DN` on `A`

* `w_support`: `w b k = x_k⁻¹ ∂x_k/∂z` has integer exponents in the first `k/2 + 1` pairs of
  generators, and every monomial of it has `(p₁, q₁)`-exponents `(-1, 0)` for `z = p₁` and
  `(0, -1)` for `z = q₁` — this is Makar-Limanov's valuation estimate
  `|a_{p₁}| ≥ |p₁⁻¹ a|`, `|a_{q₁}| ≥ |q₁⁻¹ a|` (p. 118), cf. Kolesnikov (1.2).
* `D_eq_DN`: on series supported in `S N`, the literal derivative `D` equals its Euler form, and in
  particular the family defining it is summable (Kolesnikov, Lemma 1.1).
-/

namespace DartLean.R_200

open HahnSeries Finset

variable {F : Type*} [Field F]

/-! ### Support bookkeeping -/

theorem supp_add {x y : F⟦Γ⟧} {p : Γ → Prop} (hx : ∀ g ∈ x.support, p g)
    (hy : ∀ g ∈ y.support, p g) : ∀ g ∈ (x + y).support, p g := fun g hg =>
  (support_add_subset x y hg).elim (hx g) (hy g)

theorem supp_mul {x y : F⟦Γ⟧} {p q r : Γ → Prop} (hx : ∀ g ∈ x.support, p g)
    (hy : ∀ g ∈ y.support, q g) (h : ∀ g g', p g → q g' → r (g + g')) :
    ∀ g ∈ (x * y).support, r g := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hg
  exact h _ _ (hx a ha) (hy b hb)

theorem supp_sum {ι : Type*} {s : Finset ι} {x : ι → F⟦Γ⟧} {p : Γ → Prop}
    (h : ∀ i ∈ s, ∀ g ∈ (x i).support, p g) : ∀ g ∈ (∑ i ∈ s, x i).support, p g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact supp_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supp_single {g : Γ} {r : F} : ∀ g' ∈ (single g r).support, g' = g := fun _ hg' =>
  support_single_subset hg'

theorem supp_zero {p : Γ → Prop} : ∀ g ∈ (0 : F⟦Γ⟧).support, p g := by simp

/-- Every monomial of `DN b N a` is `m + g₁` with `g₁ ∈ supp a` and `m ∈ supp (w b k)`, `k < N`. -/
theorem supp_DN (b : Bool) (N : ℕ) (a : F⟦Γ⟧) :
    ∀ g ∈ (DN F b N a).support,
      ∃ k < N, ∃ m ∈ (w F b k).support, ∃ g₁ ∈ a.support, g = m + g₁ := by
  rw [DN_apply]
  refine supp_sum fun k hk => supp_mul (fun m hm => hm)
    (fun g hg => support_E_subset k a hg) fun m g₁ hm hg₁ => ?_
  exact ⟨k, Finset.mem_range.1 hk, m, hm, g₁, hg₁, rfl⟩

/-! ### Supports of the weights -/

/-- The `(p₁, q₁)`-exponents of the monomials of `w b k`. -/
def Lw (b : Bool) (g : Γ) : Prop :=
  exps g 0 = (if b then 0 else -1) ∧ exps g 1 = (if b then -1 else 0)

theorem supp_single_neg_gen_mul {x : F⟦Γ⟧} {m j : ℕ} {b : Bool} (hj : 2 ≤ j) (hjm : j < 2 * m)
    (hx : ∀ g ∈ x.support, g ∈ G m 1 ∧ Lw b g) :
    ∀ g ∈ (single (-gen j) (1 : F) * x).support, g ∈ G m 1 ∧ Lw b g :=
  supp_mul supp_single hx fun g g' hg ⟨hg'G, hg'L⟩ => by
    subst hg
    refine ⟨add_mem (neg_mem (gen_mem_G hjm)) hg'G, ?_⟩
    obtain ⟨h0, h1⟩ := hg'L
    refine ⟨?_, ?_⟩ <;>
      simp [gen, show j ≠ 0 by omega, show j ≠ 1 by omega, h0, h1]

theorem supp_mono_G {x : F⟦Γ⟧} {m m' : ℕ} {b : Bool} (hm : m ≤ m')
    (hx : ∀ g ∈ x.support, g ∈ G m 1 ∧ Lw b g) : ∀ g ∈ x.support, g ∈ G m' 1 ∧ Lw b g :=
  fun g hg => ⟨G_mono hm dvd_rfl one_ne_zero (hx g hg).1, (hx g hg).2⟩

theorem wPQ_support (b : Bool) : ∀ i : ℕ,
    (∀ g ∈ (wP F b i).support, g ∈ G (i + 1) 1 ∧ Lw b g) ∧
      (∀ g ∈ (wQ F b i).support, g ∈ G (i + 1) 1 ∧ Lw b g)
  | 0 => by
    rw [wP_zero, wQ_zero]
    cases b
    · refine ⟨?_, by simp⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro g hg
      obtain rfl := supp_single g hg
      exact ⟨neg_mem (gen_mem_G (by norm_num)), by simp [Lw, gen]⟩
    · refine ⟨by simp, ?_⟩
      simp only [↓reduceIte]
      intro g hg
      obtain rfl := supp_single g hg
      exact ⟨neg_mem (gen_mem_G (by norm_num)), by simp [Lw, gen]⟩
  | i + 1 => by
    obtain ⟨hP, hQ⟩ := wPQ_support b i
    refine ⟨?_, ?_⟩
    · rw [wP_succ]
      exact supp_single_neg_gen_mul (by omega) (by omega) (supp_mono_G (by omega) hP)
    · rw [wQ_succ]
      exact supp_single_neg_gen_mul (by omega) (by omega)
        (supp_add (supp_mono_G (by omega) hP) (supp_mono_G (by omega) hQ))

theorem w_support (b : Bool) {k m : ℕ} (hk : k < 2 * m) :
    ∀ g ∈ (w F b k).support, g ∈ G m 1 ∧ Lw b g := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [w_even]; exact supp_mono_G (by omega) (wPQ_support b i).1
  · rw [w_odd]; exact supp_mono_G (by omega) (wPQ_support b i).2

/-- `DN b (2m)` preserves "supported in `H`" for any subgroup `H ⊇ G m 1`. -/
theorem DN_support_le {H : AddSubgroup Γ} {m : ℕ} (hH : G m 1 ≤ H) (b : Bool) {a : F⟦Γ⟧}
    (ha : ∀ g ∈ a.support, g ∈ H) : ∀ g ∈ (DN F b (2 * m) a).support, g ∈ H := by
  intro g hg
  obtain ⟨k, hk, m', hm', g₁, hg₁, rfl⟩ := supp_DN b _ a g hg
  exact add_mem (hH (w_support b hk m' hm').1) (ha g₁ hg₁)

theorem DN_pow_support_le {H : AddSubgroup Γ} {m : ℕ} (hH : G m 1 ≤ H) (b : Bool) {a : F⟦Γ⟧}
    (ha : ∀ g ∈ a.support, g ∈ H) (i : ℕ) :
    ∀ g ∈ ((DN F b (2 * m)) ^ i) a |>.support, g ∈ H := by
  induction i with
  | zero => simpa using ha
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact DN_support_le hH b ih

/-! ### `D = DN` on series with finitely many generators -/

/-- The family `g ↦ x(g)·g` of the monomials of a series. -/
def monoFam (x : F⟦Γ⟧) : SummableFamily Γ F Γ where
  toFun g := single g (x.coeff g)
  isPWO_iUnion_support' := x.isPWO_support.mono fun h hh => by
    obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hh
    obtain rfl := supp_single h hg
    simpa using hg
  finite_co_support' h := (Set.finite_singleton h).subset fun g hg => by
    by_contra hne
    exact hg (coeff_single_of_ne (Ne.symm hne))

theorem hsum_monoFam (x : F⟦Γ⟧) : (monoFam x).hsum = x := by
  ext h
  rw [SummableFamily.coeff_hsum, finsum_eq_single _ h]
  · simp [monoFam]
  · intro g hg; exact coeff_single_of_ne (Ne.symm hg)

theorem SummableFamily.sum_apply' {α ι : Type*} (s : Finset ι) (f : ι → SummableFamily Γ F α)
    (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, SummableFamily.add_apply, ih]

theorem SummableFamily.hsum_sum' {α ι : Type*} (s : Finset ι) (f : ι → SummableFamily Γ F α) :
    (∑ i ∈ s, f i).hsum = ∑ i ∈ s, (f i).hsum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, SummableFamily.hsum_add, ih]

theorem single_eq_smul (g : Γ) (r : F) : single g r = r • single g (1 : F) := by
  ext h; by_cases hh : h = g
  · subst hh; simp
  · simp [coeff_single_of_ne hh]

theorem D_eq_DN (b : Bool) {N : ℕ} {a : F⟦Γ⟧} (ha : ∀ g ∈ a.support, g ∈ S N) :
    D b a = DN F b N a := by
  let s : SummableFamily Γ F Γ := ∑ k ∈ range N, w F b k • monoFam (E k a)
  have hs : ∀ g, s g = a.coeff g • monoD F b g := by
    intro g
    simp only [s, SummableFamily.sum_apply', SummableFamily.smul_apply, monoFam,
      SummableFamily.coe_mk, coeff_E, HahnSeries.of_symm_smul_of_eq_mul, monoD]
    by_cases hag : a.coeff g = 0
    · simp [hag]
    have hgS := ha g hag
    rw [Finset.sum_subset (s₁ := (exps g).support) (s₂ := range N)]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [single_eq_smul, mul_smul_comm, smul_smul, mul_comm (single g (1 : F)) (w F b k),
        mul_comm (a.coeff g)]
    · intro k hk
      by_contra hkN
      exact (Finsupp.mem_support_iff.1 hk) (hgS k (by simpa using hkN))
    · intro k _ hk
      simp [Finsupp.notMem_support_iff.1 hk]
  have hex : ∃ s : SummableFamily Γ F Γ, ∀ g, s g = a.coeff g • monoD F b g := ⟨s, hs⟩
  rw [D]
  split_ifs
  have : hex.choose = s := SummableFamily.ext fun g => (hex.choose_spec g).trans (hs g).symm
  rw [this, SummableFamily.hsum_sum', DN_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [SummableFamily.hsum_smul, hsum_monoFam]

theorem D_pow_eq_DN (b : Bool) {m n : ℕ} (hn : n ≠ 0) {a : F⟦Γ⟧}
    (ha : ∀ g ∈ a.support, g ∈ G m n) (i : ℕ) :
    (D b)^[i] a = ((DN F b (2 * m)) ^ i) a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]
    exact D_eq_DN b fun g hg => G_le_S m n
      (DN_pow_support_le (G_mono le_rfl (one_dvd n) hn) b ha i g hg)

end DartLean.R_200
