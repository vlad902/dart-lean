module

public import DartLean.Slop.Polynomial.MvPolynomialEvalKernel
public import DartLean.Slop.Localization.PrimeComplMonoid
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # Hochster's one-dimensional cusp ring (Nishimura's G-ring whose `R⟦T⟧` is not a G-ring)

J. Nishimura, *On ideal-adic completion of Noetherian rings*, J. Math. Kyoto Univ. **21** (1981)
153–169, (5.1) (after M. Hochster, *Non-openness of loci in Noetherian rings*, Duke Math. J.
**40** (1973) 215–219, Prop. 1, Ex. 1).

Let `k = 𝔽₂` and `R' = k[X_j², X_j³ ∣ j ∈ ℕ] ⊆ k[X_j ∣ j ∈ ℕ]`.  Concretely `R'` (`cusp`) is the
subalgebra of polynomials none of whose monomials has an exponent equal to `1`.  Let
`P_j = R' ∩ (X_j)` (`P j`), a prime of `R'`, and `R = R'` localized at `(⋃ P_j)ᶜ` (`HRing`).

This file proves the "Nagata-type" bookkeeping:

* `exists_le_P` — **infinite prime avoidance**: an ideal of `R'` inside `⋃ P_j` lies in one `P_j`.
  (The field `𝔽₂` is finite, so the `f + t g` trick used for `RING_000100` is replaced by
  `f + g X_N²` with `N` a fresh variable.)
* `exists_le_Q` — every proper ideal of `R` lies in some `Q j = P_j R`;
* `finite_setOf_mem_Q`/`finite_maximal_mem` — a nonzero element of `R` lies in only finitely many
  `Q j` (finite character).
-/

namespace R_100225

/-- The ambient polynomial ring `𝔽₂[X_0, X_1, …]`. -/
abbrev Poly : Type := MvPolynomial ℕ (ZMod 2)

/-- `R' = 𝔽₂[X_j², X_j³ ∣ j]`: polynomials none of whose monomials has an exponent equal to `1`. -/
def cusp : Subalgebra (ZMod 2) Poly where
  carrier := {f | ∀ d ∈ f.support, ∀ i, d i ≠ 1}
  mul_mem' := by
    classical
    intro f g hf hg d hd i
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hd)
    have h1 := hf a ha i
    have h2 := hg b hb i
    simp only [Finsupp.add_apply]
    omega
  add_mem' := by
    classical
    intro f g hf hg d hd i
    rcases Finset.mem_union.mp (support_add hd) with h | h
    exacts [hf d h i, hg d h i]
  algebraMap_mem' := by
    classical
    intro r d hd i
    rw [MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h; simp
    · exact absurd rfl hd

theorem mem_cusp {f : Poly} : f ∈ cusp ↔ ∀ d ∈ f.support, ∀ i, d i ≠ 1 := Iff.rfl

/-- `R'` as a type. -/
abbrev Base : Type := ↥cusp

theorem monomial_mem_cusp {d : ℕ →₀ ℕ} (hd : ∀ i, d i ≠ 1) (r : ZMod 2) :
    monomial d r ∈ cusp := by
  classical
  intro e he i
  have : e = d := by
    by_contra hne
    rw [mem_support_iff, coeff_monomial, ite_eq_right (Ne.symm hne)] at he
    exact he rfl
  exact this ▸ hd i

theorem X_pow_mem_cusp (j : ℕ) {n : ℕ} (hn : n ≠ 1) : (X j ^ n : Poly) ∈ cusp := by
  classical
  rw [X_pow_eq_monomial]
  refine monomial_mem_cusp (fun i => ?_) 1
  rw [Finsupp.single_apply]
  split_ifs <;> omega

/-- `X_j^n ∈ R'` for `n ≠ 1`. -/
noncomputable def xPow (j : ℕ) (n : ℕ) (hn : n ≠ 1) : Base := ⟨X j ^ n, X_pow_mem_cusp j hn⟩

@[simp] theorem coe_xPow (j n : ℕ) (hn : n ≠ 1) : ((xPow j n hn : Base) : Poly) = X j ^ n := rfl

/-- The prime `P_j = R' ∩ (X_j)`. -/
noncomputable def P (j : ℕ) : Ideal Base :=
  Ideal.comap cusp.val (Ideal.span (X '' {j} : Set Poly))

theorem mem_P {j : ℕ} {f : Base} : f ∈ P j ↔ ∀ d ∈ (f : Poly).support, d j ≠ 0 := by
  rw [P, Ideal.mem_comap, mem_ideal_span_X_image]
  simp

instance P_isPrime (j : ℕ) : (P j).IsPrime :=
  haveI := isPrime_span_X_image (R := ZMod 2) (σ := ℕ) {j}
  Ideal.comap_isPrime _ _

theorem xPow_mem_P (j : ℕ) {n : ℕ} (hn : n ≠ 1) (hn0 : n ≠ 0) : xPow j n hn ∈ P j := by
  classical
  rw [mem_P, coe_xPow, X_pow_eq_monomial]
  intro d hd
  rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hd
  subst hd
  simpa using hn0

theorem xPow_notMem_P {i j : ℕ} (hij : i ≠ j) {n : ℕ} (hn : n ≠ 1) : xPow i n hn ∉ P j := by
  classical
  rw [mem_P, coe_xPow, X_pow_eq_monomial]
  push Not
  refine ⟨Finsupp.single i n, ?_, ?_⟩
  · rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
  · rw [Finsupp.single_apply, ite_eq_right hij]

/-- Distinct `P_i` are incomparable. -/
theorem eq_of_P_le {i j : ℕ} (h : P i ≤ P j) : i = j := by
  by_contra hij
  exact xPow_notMem_P hij (n := 2) (by norm_num) (h (xPow_mem_P i (by norm_num) (by norm_num)))

theorem exists_vars_of_mem_P {j : ℕ} {f : Base} (hf : f ∈ P j) (h0 : f ≠ 0) :
    j ∈ (f : Poly).vars := by
  classical
  have h0' : (f : Poly) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨d, hd⟩ := (Finset.ne_empty_iff_nonempty (s := (f : Poly).support)).mp (by rwa [Ne, support_eq_empty])
  rw [mem_vars_iff_mem_support]
  exact ⟨d, hd, Finsupp.mem_support_iff.mpr (mem_P.mp hf d hd)⟩

/-- A nonzero element of `R'` lies in only finitely many `P_j`. -/
theorem finite_setOf_mem_P {f : Base} (h0 : f ≠ 0) : {j | f ∈ P j}.Finite :=
  (f : Poly).vars.finite_toSet.subset fun _ hj => exists_vars_of_mem_P hj h0

theorem eq_zero_of_notMem_vars {f : Poly} {N : ℕ} (hN : N ∉ f.vars) {d : ℕ →₀ ℕ}
    (hd : d ∈ f.support) : d N = 0 := by
  classical
  by_contra h
  exact hN ((mem_vars_iff_mem_support N).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h⟩)

theorem coeff_add' (p q : Poly) (m : ℕ →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m := by
  simp

/-- Coefficients of `g · X_N²`. -/
theorem coeff_mul_X_sq (g : Poly) (N : ℕ) (d : ℕ →₀ ℕ) :
    (g * X N ^ 2).coeff d = if Finsupp.single N 2 ≤ d then g.coeff (d - Finsupp.single N 2)
      else 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_mul_monomial', mul_one]

/-- The key step of infinite prime avoidance.  Let `f ≠ 0` and `g` be elements of `R'` and `N` a
variable occurring in neither.  If `g ∉ P_j` for every `P_j ∋ f`, then `f + g X_N²` lies in no
`P_j`. -/
theorem add_mul_X_sq_notMem_P {f g : Base} (hf0 : f ≠ 0) {N : ℕ} (hNf : N ∉ (f : Poly).vars)
    (hNg : N ∉ (g : Poly).vars) (hg : ∀ j, f ∈ P j → g ∉ P j) (j : ℕ) :
    f + g * xPow N 2 (by norm_num) ∉ P j := by
  classical
  have h0' : (f : Poly) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hle : ∀ d : ℕ →₀ ℕ, d N = 0 → ¬ Finsupp.single N 2 ≤ d := fun d hd h => by
    have := h N; simp [hd] at this
  rw [mem_P]
  push Not
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, coe_xPow]
  by_cases hfj : f ∈ P j ∧ j ≠ N
  · -- `g` has a monomial `e` free of `X_j`; `e + 2e_N` survives in `f + g X_N²`
    obtain ⟨hfj, hjN⟩ := hfj
    have := hg j hfj
    rw [mem_P] at this
    push Not at this
    obtain ⟨e, he, hej⟩ := this
    have heN : e N = 0 := eq_zero_of_notMem_vars hNg he
    refine ⟨e + Finsupp.single N 2, ?_, ?_⟩
    · rw [mem_support_iff, coeff_add', coeff_mul_X_sq, ite_eq_left le_add_self, add_tsub_cancel_right]
      have hf : (f : Poly).coeff (e + Finsupp.single N 2) = 0 := by
        by_contra hne
        have := eq_zero_of_notMem_vars hNf (mem_support_iff.mpr hne)
        simp at this
      rw [hf, zero_add]
      exact mem_support_iff.mp he
    · simp [hej, Ne.symm hjN]
  · -- `f` has a monomial `d` free of `X_j` and of `X_N`, untouched by `g X_N²`
    have : ∃ d ∈ (f : Poly).support, d j = 0 := by
      by_cases hjN : j = N
      · subst hjN
        obtain ⟨d, hd⟩ := (Finset.ne_empty_iff_nonempty (s := (f : Poly).support)).mp (by rwa [Ne, support_eq_empty])
        exact ⟨d, hd, eq_zero_of_notMem_vars hNf hd⟩
      · have hfj' : f ∉ P j := fun h => hfj ⟨h, hjN⟩
        rw [mem_P] at hfj'
        push Not at hfj'
        exact hfj'
    obtain ⟨d, hd, hdj⟩ := this
    refine ⟨d, ?_, hdj⟩
    rw [mem_support_iff, coeff_add', coeff_mul_X_sq,
      ite_eq_right (hle d (eq_zero_of_notMem_vars hNf hd)), add_zero]
    exact mem_support_iff.mp hd

/-- **Infinite prime avoidance for the `P_j`.** -/
theorem exists_le_P (J : Ideal Base) (hJ : (J : Set Base) ⊆ ⋃ j, (P j : Set Base)) :
    ∃ j, J ≤ P j := by
  classical
  by_cases hbot : J = ⊥
  · exact ⟨0, hbot ▸ bot_le⟩
  obtain ⟨f, hfJ, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  set F := (finite_setOf_mem_P hf0).toFinset with hF
  have hmemF : ∀ j, j ∈ F ↔ f ∈ P j := fun j => by simp [hF]
  have hcov : (J : Set Base) ⊆ ⋃ j ∈ (↑F : Set ℕ), (P j : Set Base) := by
    intro g hgJ
    by_contra hnot
    simp only [Set.mem_iUnion, hmemF, SetLike.mem_coe, not_exists] at hnot
    obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset ((f : Poly).vars ∪ (g : Poly).vars)
    have hmem : f + g * xPow N 2 (by norm_num) ∈ J := J.add_mem hfJ (J.mul_mem_right _ hgJ)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hJ hmem)
    exact add_mul_X_sq_notMem_P hf0 (fun h => hN (Finset.mem_union_left _ h))
      (fun h => hN (Finset.mem_union_right _ h)) (fun j hf hg => hnot j hf hg) j hj
  obtain ⟨j, -, hj⟩ := (Ideal.subset_union_prime 0 0 (fun j _ _ _ => P_isPrime j)).mp hcov
  exact ⟨j, hj⟩

/-! ### The localization `R` -/

/-- The multiplicative set `(⋃ P_j)ᶜ`. -/
noncomputable def S : Submonoid Base := iUnionPrimeCompl P P_isPrime

/-- **Hochster's ring** `R = R'_{(⋃ P_j)ᶜ}`. -/
@[implicit_reducible]
noncomputable def HRing : Type := Localization S

noncomputable instance : CommRing HRing := inferInstanceAs (CommRing (Localization S))

noncomputable instance : Algebra Base HRing := inferInstanceAs (Algebra Base (Localization S))

instance : IsLocalization S HRing := inferInstanceAs (IsLocalization S (Localization S))

theorem S_le_nonZeroDivisors : S ≤ nonZeroDivisors Base := by
  intro s hs
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  exact (iUnionPrimeCompl_le_primeCompl P P_isPrime 0 hs) (h ▸ (P 0).zero_mem)

instance : IsDomain HRing :=
  IsLocalization.isDomain_of_le_nonZeroDivisors HRing S_le_nonZeroDivisors

theorem disjoint_S_P (j : ℕ) : Disjoint (S : Set Base) (P j) := by
  rw [Set.disjoint_left]
  intro x hx hxj
  exact (mem_iUnionPrimeCompl.mp hx j) hxj

/-- The prime `Q_j = P_j R` of `R`. -/
noncomputable def Q (j : ℕ) : Ideal HRing := (P j).map (algebraMap Base HRing)

instance Q_isPrime (j : ℕ) : (Q j).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint S _ _ (P_isPrime j) (disjoint_S_P j)

theorem comap_Q (j : ℕ) : (Q j).comap (algebraMap Base HRing) = P j :=
  IsLocalization.under_map_of_isPrime_disjoint S _ (P_isPrime j) (disjoint_S_P j)

/-- The contraction of a proper ideal of `R` lies in some `P_j`. -/
theorem exists_comap_le_P (J : Ideal HRing) (hJ : J ≠ ⊤) :
    ∃ j, J.comap (algebraMap Base HRing) ≤ P j := by
  refine exists_le_P _ fun x hx => ?_
  by_contra hne
  have hS : x ∈ S := by
    rw [← SetLike.mem_coe, S, coe_iUnionPrimeCompl]; exact hne
  exact hJ (J.eq_top_of_isUnit_mem hx (IsLocalization.map_units HRing ⟨x, hS⟩))

/-- Every proper ideal of `R` lies in some `Q_j`. -/
theorem exists_le_Q (J : Ideal HRing) (hJ : J ≠ ⊤) : ∃ j, J ≤ Q j := by
  obtain ⟨j, hj⟩ := exists_comap_le_P J hJ
  refine ⟨j, ?_⟩
  rw [← IsLocalization.map_under S HRing J]
  exact Ideal.map_mono hj

theorem Q_ne_top (j : ℕ) : Q j ≠ ⊤ := (Q_isPrime j).ne_top

theorem exists_eq_Q_of_isMaximal (m : Ideal HRing) [hm : m.IsMaximal] : ∃ j, m = Q j := by
  obtain ⟨j, hj⟩ := exists_le_Q m hm.ne_top
  exact ⟨j, hm.eq_of_le (Q_ne_top j) hj⟩

theorem P_le_of_Q_le {i j : ℕ} (h : Q i ≤ Q j) : P i ≤ P j := by
  rw [← comap_Q i, ← comap_Q j]; exact Ideal.comap_mono h

/-- Every `Q_j` is maximal. -/
theorem Q_isMaximal (j : ℕ) : (Q j).IsMaximal := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (Q_ne_top j)
  obtain ⟨i, rfl⟩ := exists_eq_Q_of_isMaximal m
  obtain rfl := eq_of_P_le (P_le_of_Q_le hle)
  exact hm

/-- A nonzero element of `R` lies in only finitely many `Q_j`. -/
theorem finite_setOf_mem_Q (a : HRing) (ha : a ≠ 0) : {j | a ∈ Q j}.Finite := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective S a
  change IsLocalization.mk' HRing f s = a at hfs
  have hf0 : f ≠ 0 := by
    rintro rfl; exact ha (by rw [← hfs, IsLocalization.mk'_zero])
  refine (finite_setOf_mem_P hf0).subset fun j (hj : a ∈ Q j) => ?_
  change f ∈ P j
  rw [← comap_Q j]
  have h := (Q j).mul_mem_right (algebraMap Base HRing s) hj
  rwa [← hfs, IsLocalization.mk'_spec] at h

/-- **Finite character**: a nonzero element of `R` lies in finitely many maximal ideals. -/
theorem finite_maximal_mem (a : HRing) (ha : a ≠ 0) :
    {m : Ideal HRing | m.IsMaximal ∧ a ∈ m}.Finite := by
  refine ((finite_setOf_mem_Q a ha).image Q).subset ?_
  rintro m ⟨hm, ham⟩
  obtain ⟨j, rfl⟩ := exists_eq_Q_of_isMaximal m
  exact ⟨j, ham, rfl⟩

end R_100225

end DartLean
