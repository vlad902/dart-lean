module

public import DartLean.Slop.Modules.DivisibleInvariantComplement
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

namespace DartLean

/-! # A Prüfer quotient of a `k(t)`-vector space

Let `t` be an endomorphism of a `k`-vector space `N` such that every `p(t)`, `p ≠ 0`, is bijective
(so `N` is a `k(t)`-vector space).  If `N ≠ 0` there are a `t`-invariant subspace `Y'` and vectors
`e₀, e₁, …` with
* `N = Y' ⊕ span {eⱼ}`, the `eⱼ` linearly independent,
* `t e₀ ∈ Y'` and `t eⱼ₊₁ = eⱼ`,

so that `N / Y'` is the Prüfer module `k[t, t⁻¹] / k[t]` (`R_58.exists`).

Construction (`n ≠ 0` fixed): `eⱼ = t^{-(j+1)} n`; `L = k(t) n` is divisible, hence has a
`t`-invariant complement `N'` (`DivisibleComplement`); `Ã = A_(t) n` (fractions regular at `0`);
then `L = Ã ⊕ span {eⱼ}` (partial fractions at `t = 0`) and `Y' = Ã ⊕ N'`.

Used to show that `R_58` has no anti-automorphism. -/

namespace R_58

open Polynomial Submodule LinearMap

variable {k N : Type*} [Field k] [AddCommGroup N] [Module k N]

theorem aeval_comm (t : Module.End k N) (p q : k[X]) (x : N) :
    aeval t p (aeval t q x) = aeval t q (aeval t p x) := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]

theorem aeval_mul_apply (t : Module.End k N) (p q : k[X]) (x : N) :
    aeval t (p * q) x = aeval t p (aeval t q x) := by
  rw [map_mul, mul_apply_eq_comp]

/-- The reversed polynomial `Σ_{i<m} c i X^(m-1-i)`. -/
noncomputable def rev (m : ℕ) (c : ℕ → k) : k[X] :=
  ∑ i ∈ Finset.range m, C (c i) * X ^ (m - 1 - i)

theorem coeff_rev (m : ℕ) (c : ℕ → k) (d : ℕ) :
    (rev m c).coeff d = if d < m then c (m - 1 - d) else 0 := by
  classical
  simp only [rev, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hd
  · rw [Finset.sum_eq_single (m - 1 - d)]
    · rw [ite_eq_left (by omega)]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ite_eq_right (by omega)]

theorem degree_rev_lt (m : ℕ) (c : ℕ → k) : (rev m c).degree < m := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_rev, ite_eq_right (by omega)]

theorem rev_eq_zero_iff (m : ℕ) (c : ℕ → k) : rev m c = 0 ↔ ∀ i < m, c i = 0 := by
  constructor
  · intro h i hi
    have := coeff_rev m c (m - 1 - i)
    rw [h, coeff_zero, ite_eq_left (by omega), show m - 1 - (m - 1 - i) = i by omega] at this
    exact this.symm
  · intro h
    ext d
    rw [coeff_rev, coeff_zero]
    split_ifs with hd
    · exact h _ (by omega)
    · rfl

/-- **The Prüfer quotient.** -/
theorem exists_prufer (t : Module.End k N)
    (htf : ∀ p : k[X], p ≠ 0 → Function.Injective (aeval t p))
    (hdiv : ∀ p : k[X], p ≠ 0 → Function.Surjective (aeval t p)) {n : N} (hn : n ≠ 0) :
    ∃ (Y' : Submodule k N) (e : ℕ → N), (∀ y ∈ Y', t y ∈ Y') ∧
      IsCompl Y' (span k (Set.range e)) ∧ LinearIndependent k e ∧ t (e 0) ∈ Y' ∧
      ∀ j, t (e (j + 1)) = e j := by
  classical
  have hX : ∀ j : ℕ, (X ^ j : k[X]) ≠ 0 := fun j => pow_ne_zero _ X_ne_zero
  -- `f ↦ f(t) n` is injective
  have hphi : ∀ f : k[X], aeval t f n = 0 → f = 0 := fun f hf => by
    by_contra hf0
    exact hn (htf f hf0 (hf.trans (map_zero _).symm))
  have hphi' : ∀ f g : k[X], aeval t f n = aeval t g n → f = g := fun f g h =>
    sub_eq_zero.mp (hphi _ (by rw [map_sub, LinearMap.sub_apply, h, sub_self]))
  -- the vectors `e j = t^{-(j+1)} n`
  choose e he using fun j : ℕ => hdiv (X ^ (j + 1)) (hX _) n
  have hpow : ∀ i j, aeval t ((X : k[X]) ^ (i + (j + 1))) (e j) = aeval t ((X : k[X]) ^ i) n := fun i j => by
    rw [pow_add, aeval_mul_apply, he]
  have htX : ∀ x : N, t x = aeval t (X : k[X]) x := fun x => by rw [aeval_X]
  have hshift : ∀ j, t (e (j + 1)) = e j := fun j => by
    refine htf _ (hX (j + 1)) ?_
    rw [htX, ← aeval_mul_apply, ← pow_succ, he, he]
  have he0 : t (e 0) = n := by
    rw [htX, ← pow_one (X : k[X]), he]
  -- the core computation
  have hcore : ∀ (m : ℕ) (c : ℕ → k),
      aeval t ((X : k[X]) ^ m) (∑ i ∈ Finset.range m, c i • e i) = aeval t (rev m c) n := by
    intro m c
    rw [map_sum, rev, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [map_smul, show m = (m - 1 - i) + (i + 1) by omega, hpow, map_mul, aeval_C,
      mul_apply_eq_comp, Module.algebraMap_end_apply,
      show (m - 1 - i) + (i + 1) - 1 - i = m - 1 - i by omega]
  -- elements of the span are finite combinations
  have hspan : ∀ x ∈ span k (Set.range e),
      ∃ (m : ℕ) (c : ℕ → k), x = ∑ i ∈ Finset.range m, c i • e i := by
    intro x hx
    obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    obtain ⟨m, hm⟩ := l.support.exists_nat_subset_range
    exact ⟨m, l, Finsupp.sum_of_support_subset l hm (fun i a => a • e i) fun i _ => zero_smul k _⟩
  -- (a) linear independence
  have hli : LinearIndependent k e := by
    rw [linearIndependent_iff]
    intro l hl
    obtain ⟨m, hm⟩ := l.support.exists_nat_subset_range
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset l hm (fun i a => a • e i) fun i _ => zero_smul k _] at hl
    have h0 := hcore m l
    rw [hl, map_zero] at h0
    have hrev := (rev_eq_zero_iff m l).mp (hphi _ h0.symm)
    ext i
    by_cases hi : i < m
    · exact hrev i hi
    · rw [Finsupp.zero_apply]
      by_contra hne
      exact hi (Finset.mem_range.mp (hm (Finsupp.mem_support_iff.mpr hne)))
  -- the submodules `Ã` and `L`
  let At : Submodule k N :=
    { carrier := {x | ∃ b f : k[X], b.coeff 0 ≠ 0 ∧ aeval t b x = aeval t f n}
      add_mem' := fun {x y} ⟨b₁, f₁, hb₁, h₁⟩ ⟨b₂, f₂, hb₂, h₂⟩ => ⟨b₁ * b₂, b₂ * f₁ + b₁ * f₂,
        by rw [mul_coeff_zero]; exact mul_ne_zero hb₁ hb₂, by
        rw [map_add, map_add, LinearMap.add_apply, aeval_mul_apply, aeval_mul_apply, h₂,
          aeval_comm, aeval_mul_apply, h₁, ← aeval_mul_apply, ← aeval_mul_apply]⟩
      zero_mem' := ⟨1, 0, by simp, by simp⟩
      smul_mem' := fun c x ⟨b, f, hb, h⟩ => ⟨b, c • f, hb, by
        rw [map_smul, h, map_smul, LinearMap.smul_apply]⟩ }
  let L : Submodule k N :=
    { carrier := {x | ∃ p f : k[X], p ≠ 0 ∧ aeval t p x = aeval t f n}
      add_mem' := fun {x y} ⟨b₁, f₁, hb₁, h₁⟩ ⟨b₂, f₂, hb₂, h₂⟩ => ⟨b₁ * b₂, b₂ * f₁ + b₁ * f₂,
        mul_ne_zero hb₁ hb₂, by
        rw [map_add, map_add, LinearMap.add_apply, aeval_mul_apply, aeval_mul_apply, h₂,
          aeval_comm, aeval_mul_apply, h₁, ← aeval_mul_apply, ← aeval_mul_apply]⟩
      zero_mem' := ⟨1, 0, one_ne_zero, by simp⟩
      smul_mem' := fun c x ⟨b, f, hb, h⟩ => ⟨b, c • f, hb, by
        rw [map_smul, h, map_smul, LinearMap.smul_apply]⟩ }
  have hAt_t : ∀ x ∈ At, t x ∈ At := fun x ⟨b, f, hb, h⟩ => ⟨b, X * f, hb, by
    rw [htX, aeval_comm, h, aeval_mul_apply]⟩
  have hL_t : ∀ x ∈ L, t x ∈ L := fun x ⟨b, f, hb, h⟩ => ⟨b, X * f, hb, by
    rw [htX, aeval_comm, h, aeval_mul_apply]⟩
  have hAtL : At ≤ L := fun x ⟨b, f, hb, h⟩ =>
    ⟨b, f, fun h0 => hb (by rw [h0, coeff_zero]), h⟩
  have heL : ∀ j, e j ∈ L := fun j => ⟨X ^ (j + 1), 1, hX _, by rw [he, map_one]; rfl⟩
  have hspanL : span k (Set.range e) ≤ L := span_le.mpr (Set.range_subset_iff.mpr heL)
  -- (b) `Ã ⊓ span e = ⊥`
  have hdisj : At ⊓ span k (Set.range e) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxA, hxe⟩ => ?_
    obtain ⟨b, f, hb, h⟩ := hxA
    obtain ⟨m, c, rfl⟩ := hspan x hxe
    have h1 : aeval t (b * rev m c) n = aeval t ((X : k[X]) ^ m * f) n := by
      rw [aeval_mul_apply, ← hcore, aeval_comm, h, aeval_mul_apply]
    have h2 := hphi' _ _ h1
    have hcop : IsCoprime (X ^ m : k[X]) b := by
      refine IsCoprime.pow_left (((irreducible_X (R := k)).coprime_iff_not_dvd).mpr ?_)
      exact fun h0 => hb (X_dvd_iff.mp h0)
    have hdvd : (X ^ m : k[X]) ∣ rev m c :=
      hcop.dvd_of_dvd_mul_left ⟨f, h2⟩
    have hrev : rev m c = 0 := by
      refine eq_zero_of_dvd_of_degree_lt hdvd ?_
      rw [degree_X_pow]
      exact degree_rev_lt m c
    rw [rev_eq_zero_iff] at hrev
    exact Finset.sum_eq_zero fun i hi => by rw [hrev i (Finset.mem_range.mp hi), zero_smul]
  -- (C) division by `t^j`
  have hdivj : ∀ (j : ℕ) (y : N) (g : k[X]), aeval t ((X : k[X]) ^ j) y = aeval t g n →
      y ∈ At ⊔ span k (Set.range e) := by
    intro j y g hy
    have hmon : (X ^ j : k[X]).Monic := monic_X_pow j
    set r := g %ₘ X ^ j
    set q := g /ₘ X ^ j
    have hgr : g = r + X ^ j * q := (modByMonic_add_div g _).symm
    have hrdeg : r.degree < j := by
      have := degree_modByMonic_lt g hmon
      rwa [degree_X_pow] at this
    set c : ℕ → k := fun i => r.coeff (j - 1 - i)
    have hrc : rev j c = r := by
      ext d
      rw [coeff_rev]
      split_ifs with hd
      · simp only [c]
        congr 1
        omega
      · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrdeg (by exact_mod_cast not_lt.mp hd))).symm
    set y' := aeval t q n + ∑ i ∈ Finset.range j, c i • e i
    have hy' : y = y' := by
      refine htf _ (hX j) ?_
      rw [hy, map_add, hcore, hrc, ← aeval_mul_apply, ← LinearMap.add_apply, ← map_add,
        add_comm, ← hgr]
    rw [hy']
    refine Submodule.add_mem_sup ⟨1, q, by simp, by rw [map_one]; rfl⟩ ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  -- (c) `L ≤ Ã ⊔ span e`
  have hLsub : L ≤ At ⊔ span k (Set.range e) := by
    rintro x ⟨p, f, hp, h⟩
    obtain ⟨j, b, hXb, rfl⟩ := WfDvdMonoid.max_power_factor hp (irreducible_X (R := k))
    have hb0 : b.coeff 0 ≠ 0 := fun h0 => hXb (X_dvd_iff.mpr h0)
    have hcop : IsCoprime (X ^ j : k[X]) b :=
      IsCoprime.pow_left (((irreducible_X (R := k)).coprime_iff_not_dvd).mpr hXb)
    obtain ⟨u, w, huw⟩ := hcop
    have hx : x = aeval t u (aeval t ((X : k[X]) ^ j) x) + aeval t w (aeval t b x) := by
      rw [← aeval_mul_apply, ← aeval_mul_apply, ← LinearMap.add_apply, ← map_add, huw, map_one,
        one_apply_eq_self]
    rw [hx]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mem_sup_left ?_
      refine DivisibleComplement.aeval_mem_of_invariant hAt_t u ⟨b, f, hb0, ?_⟩
      rw [aeval_comm, ← aeval_mul_apply, h]
    · refine hdivj j _ (w * f) ?_
      rw [aeval_comm, ← aeval_mul_apply t (X ^ j) b, h, aeval_mul_apply]
  -- `L` is divisible, so it has a `t`-invariant complement
  have hLdiv : ∀ r : k[X], r ≠ 0 → ∀ x ∈ L, ∃ y ∈ L, aeval t r y = x := by
    rintro r hr x ⟨p, f, hp, h⟩
    obtain ⟨y, rfl⟩ := hdiv r hr x
    exact ⟨_, ⟨p * r, f, mul_ne_zero hp hr, by rw [aeval_mul_apply, h]⟩, rfl⟩
  obtain ⟨N', hLN', hN'⟩ := DivisibleComplement.exists_isCompl_invariant hL_t hLdiv
  refine ⟨At ⊔ N', e, fun y hy => ?_, IsCompl.of_eq ?_ ?_, hli, ?_, hshift⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.add_mem_sup (hAt_t a ha) (hN' b hb)
  · refine (Submodule.eq_bot_iff _).mpr fun x ⟨hx, hxe⟩ => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have hbL : b ∈ L := by
      have : b = (a + b) - a := by abel
      rw [this]
      exact L.sub_mem (hspanL hxe) (hAtL ha)
    have hb0 : b = 0 := by
      have : b ∈ L ⊓ N' := ⟨hbL, hb⟩
      rw [hLN'.inf_eq_bot] at this
      exact this
    subst hb0
    rw [add_zero] at hxe ⊢
    have : a ∈ At ⊓ span k (Set.range e) := ⟨ha, hxe⟩
    rw [hdisj] at this
    exact this
  · refine eq_top_iff.mpr fun x _ => ?_
    have hx : x ∈ L ⊔ N' := hLN'.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨l, hl, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, ha, s, hs, rfl⟩ := Submodule.mem_sup.mp (hLsub hl)
    rw [show a + s + b = (a + b) + s by abel]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ha hb) hs
  · rw [he0]
    exact Submodule.mem_sup_left ⟨1, 1, by simp, by simp⟩

end R_58

end DartLean
