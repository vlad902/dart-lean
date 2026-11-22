module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.Representatives

@[expose] public section

/-!
# Discretely valued coefficient fields (Kuhlmann 2010, Lemma 4.11)

`N` of characteristic `0` with residue characteristic `p` (valuation subring `O`).  A subset `S`
is *discrete* (`IsDiscr O p S`) if all its nonzero elements have value in `v(p) ^ ℤ`.

* `isDiscr_rat` — `ℚ` is discrete (the `p`-adic valuation).
* `isDiscr_adjoin_of_forall`, `isDiscr_adjoin_of_monic` — adjoining a residually transcendental
  element, resp. a root of a monic polynomial whose degree is the residue degree, keeps the field
  discrete (`adjoin_eq_sum`: the elements of `F(r)` are `Σ_{i<m} aᵢ rⁱ`).
* `exists_discrCoeffField` — for `K` algebraically closed there is a discrete subfield
  `K₀ ⊆ K` with the same residues as `K` (Zorn: a maximal discrete subfield of `K` is residually
  surjective; Kuhlmann's lifting of a transcendence basis and of a tower of finite extensions is
  replaced by this maximality argument).
* `isDiscr_adjoin_gauss` — `K₀(x)` is discrete for a Gauss element `x`.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section Discr

variable {N : Type*} [Field N] (O : ValuationSubring N) (p : ℕ)

/-- All nonzero elements of `S` have value in `v(p) ^ ℤ`. -/
def IsDiscr (S : Set N) : Prop :=
  ∀ z ∈ S, z ≠ 0 → ∃ n : ℤ, O.valuation z = O.valuation (p : N) ^ n

variable {O p}

theorem IsDiscr.mono {S T : Set N} (h : IsDiscr O p T) (hST : S ⊆ T) : IsDiscr O p S :=
  fun z hz => h z (hST hz)

/-- In a discrete set, values `< 1` are `≤ v(p)`. -/
theorem IsDiscr.le_of_lt_one {S : Set N} (h : IsDiscr O p S) {z : N} (hz : z ∈ S)
    (hlt : O.valuation z < 1) (hp1 : O.valuation (p : N) ≤ 1) :
    O.valuation z ≤ O.valuation (p : N) := by
  by_cases hz0 : z = 0
  · rw [hz0, map_zero]; exact zero_le
  obtain ⟨n, hn⟩ := h z hz hz0
  rw [hn] at hlt ⊢
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at hlt ⊢
    rcases k with _ | k
    · simp at hlt
    · calc O.valuation (p : N) ^ (k + 1) ≤ O.valuation (p : N) ^ 1 :=
            pow_le_pow_right_of_le_one' hp1 (by omega)
        _ = _ := pow_one _
  · exfalso
    rw [zpow_neg, zpow_natCast] at hlt hn
    have hpk : O.valuation (p : N) ^ k ≤ 1 := pow_le_one₀ zero_le hp1
    have hpk0 : O.valuation (p : N) ^ k ≠ 0 := by
      intro h0
      rw [h0, inv_zero, map_eq_zero] at hn
      exact hz0 hn
    exact absurd hlt (not_lt.2 (one_le_inv₀ (pos_iff_ne_zero.2 hpk0) |>.2 hpk))

variable (O p) [hp : Fact p.Prime] [CharP (ResidueField O) p]

theorem valuation_natCast_eq_pow {n : ℕ} (hn : n ≠ 0) :
    ∃ k : ℕ, O.valuation (n : N) = O.valuation (p : N) ^ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  refine ⟨k, ?_⟩
  have hmv : O.valuation (m : N) = 1 := by
    have hunit : IsUnit (m : O) := by
      rw [← residue_ne_zero_iff_isUnit, map_natCast]
      exact fun h => hm ((CharP.cast_eq_zero_iff (ResidueField O) p m).1 h)
    have := (O.valuation_eq_one_iff (m : O)).1 hunit
    simpa using this
  rw [Nat.cast_mul, map_mul, hmv, mul_one, Nat.cast_pow, map_pow]

/-- `ℚ ⊆ N` is discrete: the restriction of `v` is `p`-adic. -/
theorem isDiscr_rat [CharZero N] : ∀ q : ℚ, (q : N) ≠ 0 →
    ∃ n : ℤ, O.valuation (q : N) = O.valuation (p : N) ^ n := by
  intro q hq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hnum : q.num.natAbs ≠ 0 := by simpa using hq0
  obtain ⟨k₁, hk₁⟩ := valuation_natCast_eq_pow O p hnum
  obtain ⟨k₂, hk₂⟩ := valuation_natCast_eq_pow O p q.den_nz
  have hp0 : O.valuation (p : N) ≠ 0 :=
    (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hnumv : O.valuation (q.num : N) = O.valuation (q.num.natAbs : N) := by
    rcases Int.natAbs_eq q.num with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [Rat.cast_def, map_div₀, hnumv, hk₁, hk₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]

end Discr

section Adjoin

variable {N : Type*} [Field N] {O : ValuationSubring N} {p : ℕ}

/-- **Adjoining a residually transcendental element** keeps a field discrete. -/
theorem isDiscr_adjoin_of_forall {F : Subfield N} (hF : IsDiscr O p F)
    (hp0 : O.valuation (p : N) ≠ 0) {r : N}
    (hr : ∀ f : F[X], f ≠ 0 → ∃ i, f.coeff i ≠ 0 ∧
      O.valuation (aeval r f) = O.valuation (f.coeff i : N)) :
    IsDiscr O p (IntermediateField.adjoin F {r} : Set N) := by
  intro z hz hz0
  rw [SetLike.mem_coe, IntermediateField.mem_adjoin_simple_iff] at hz
  obtain ⟨f, g, rfl⟩ := hz
  have hf0 : aeval r f ≠ 0 := fun h => hz0 (by rw [h, zero_div])
  have hg0 : aeval r g ≠ 0 := fun h => hz0 (by rw [h, div_zero])
  obtain ⟨i, hi, hvi⟩ := hr f (by rintro rfl; simp at hf0)
  obtain ⟨j, hj, hvj⟩ := hr g (by rintro rfl; simp at hg0)
  obtain ⟨a, ha⟩ := hF _ (f.coeff i).property (fun h => hi (Subtype.ext h))
  obtain ⟨b, hb⟩ := hF _ (g.coeff j).property (fun h => hj (Subtype.ext h))
  refine ⟨a - b, ?_⟩
  rw [map_div₀, hvi, hvj, ha, hb, zpow_sub₀ hp0]

/-- The elements of `F(r)`, `r` a root of a monic `h` of degree `m`, are `Σ_{i<m} aᵢ rⁱ`. -/
theorem adjoin_eq_sum {F : Subfield N} {r : N} {h : F[X]} (hm : h.Monic) (hr : aeval r h = 0)
    {z : N} (hz : z ∈ IntermediateField.adjoin F {r}) :
    ∃ a : ℕ → N, (∀ i, a i ∈ F) ∧ z = ∑ i ∈ Finset.range h.natDegree, a i * r ^ i := by
  have halg : IsAlgebraic F r := ⟨h, hm.ne_zero, hr⟩
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨f, rfl⟩ := hz
  have hh1 : h ≠ 1 := by
    rintro rfl; simp at hr
  have hlt := natDegree_modByMonic_lt f hm hh1
  refine ⟨fun i => ((f %ₘ h).coeff i : N), fun i => ((f %ₘ h).coeff i).property, ?_⟩
  change aeval r f = _
  rw [← aeval_modByMonic_eq_self_of_root hr, aeval_eq_sum_range' hlt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  rfl

/-- **Adjoining a root of a monic polynomial whose powers are residually independent** keeps
a field discrete. -/
theorem isDiscr_adjoin_of_monic {F : Subfield N} (hF : IsDiscr O p F) {r : N} (hrO : r ∈ O)
    {h : F[X]} (hm : h.Monic) (hr : aeval r h = 0)
    (hres : ∀ a : ℕ → N, (∀ i ∈ Finset.range h.natDegree, a i ∈ F ∧ O.valuation (a i) ≤ 1) →
      O.valuation (∑ i ∈ Finset.range h.natDegree, a i * r ^ i) < 1 →
        ∀ i ∈ Finset.range h.natDegree, O.valuation (a i) < 1) :
    IsDiscr O p (IntermediateField.adjoin F {r} : Set N) := by
  classical
  intro z hz hz0
  obtain ⟨a, haF, rfl⟩ := adjoin_eq_sum hm hr hz
  set s := Finset.range h.natDegree
  have hne : ∃ i ∈ s, a i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz0 (Finset.sum_eq_zero fun i hi => by rw [hcon i hi, zero_mul])
  obtain ⟨i0, hi0, hai0⟩ := hne
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s (fun i => O.valuation (a i)) ⟨i0, hi0⟩
  have hle := valuation_le_valuation_sum O F s (fun i => r ^ i) hres a (fun i _ => haF i) j hj
  have hge : O.valuation (∑ i ∈ s, a i * r ^ i) ≤ O.valuation (a j) := by
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [map_mul]
    calc O.valuation (a i) * O.valuation (r ^ i) ≤ O.valuation (a j) * 1 :=
          mul_le_mul' (hjmax i hi) ((O.valuation_le_one_iff _).2 (O.pow_mem hrO i))
      _ = _ := mul_one _
  have haj : a j ≠ 0 := by
    intro h0
    have := hjmax i0 hi0
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at this
    exact hai0 this
  obtain ⟨n, hn⟩ := hF _ (haF j) haj
  exact ⟨n, by rw [le_antisymm hge hle, hn]⟩

end Adjoin

section CoeffField

variable {N : Type u} [Field N] [CharZero N] (O : ValuationSubring N) (p : ℕ) [hp : Fact p.Prime]
  [CharP (ResidueField O) p] (K : Type u) [Field K] [IsAlgClosed K] [Algebra K N]

omit [CharZero N] in
theorem valuation_pow_sub_pow_lt_one {x y : N} (hx : x ∈ O) (hy : y ∈ O)
    (hxy : O.valuation (x - y) < 1) (i : ℕ) : O.valuation (x ^ i - y ^ i) < 1 := by
  have h1 : (⟨x, hx⟩ - ⟨y, hy⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff _).2 hxy
  have h2 : (⟨x, hx⟩ ^ i - ⟨y, hy⟩ ^ i : O) ∈ maximalIdeal O :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ i) h1
  rw [O.valuation_lt_one_iff] at h2
  simpa using h2

/-- **Discrete coefficient field** (Kuhlmann 2010, Lemma 4.11, first part): a maximal discrete
subfield `K₀` of `K` has the same residues as `K`. -/
theorem exists_discrCoeffField :
    ∃ K₀ : Subfield N, K₀ ≤ (algebraMap K N).fieldRange ∧ IsDiscr O p K₀ ∧
      ∀ c : K, O.valuation (algebraMap K N c) ≤ 1 →
        ∃ d ∈ K₀, O.valuation (algebraMap K N c - d) < 1 := by
  classical
  set S : Set (Subfield N) := {k | k ≤ (algebraMap K N).fieldRange ∧ IsDiscr O p k} with hS
  have hbot : (⊥ : Subfield N) ∈ S := by
    refine ⟨bot_le, fun z hz hz0 => ?_⟩
    have : z ∈ (Rat.castHom N).fieldRange :=
      (bot_le : (⊥ : Subfield N) ≤ (Rat.castHom N).fieldRange) hz
    obtain ⟨q, rfl⟩ := this
    exact isDiscr_rat O p q hz0
  obtain ⟨K₀, -, hm⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => ⟨sSup c,
    ⟨sSup_le fun k hk => (hcS hk).1, fun z hz => by
      obtain ⟨k, hk, hzk⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).1 hz
      exact (hcS hk).2 z hzk⟩, fun k hk => le_sSup hk⟩) ⊥ hbot
  have hK₀R : K₀ ≤ (algebraMap K N).fieldRange := hm.1.1
  have hK₀ : IsDiscr O p K₀ := hm.1.2
  -- maximality
  have hext : ∀ r : K, IsDiscr O p (IntermediateField.adjoin K₀ {algebraMap K N r} : Set N) →
      algebraMap K N r ∈ K₀ := by
    intro r hr
    set T := (IntermediateField.adjoin K₀ {algebraMap K N r}).toSubfield
    have hTS : T ∈ S := by
      refine ⟨fun z hz => ?_, hr⟩
      have hle : IntermediateField.adjoin K₀ {algebraMap K N r} ≤
          (algebraMap K N).fieldRange.toIntermediateField (fun c => hK₀R c.property) := by
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨r, rfl⟩
      exact hle hz
    have hmT : K₀ ≤ T := fun z hz =>
      (IntermediateField.adjoin K₀ {algebraMap K N r}).algebraMap_mem (⟨z, hz⟩ : K₀)
    exact hm.2 hTS hmT (IntermediateField.subset_adjoin K₀ _ rfl)
  let ψ := subfieldSection K hK₀R
  have hψ : (algebraMap K N).comp ψ = algebraMap K₀ N := RingHom.ext (algebraMap_subfieldSection hK₀R)
  have haevψ : ∀ (f : K₀[X]) (y : N), aeval y (f.map ψ) = aeval y f := by
    intro f y
    rw [aeval_def, eval₂_map, hψ, ← aeval_def]
  refine ⟨K₀, hK₀R, hK₀, fun c hc => ?_⟩
  by_contra hcon
  push Not at hcon
  set c' := algebraMap K N c
  have hc'O : c' ∈ O := (O.valuation_le_one_iff _).1 hc
  -- bad polynomials
  set Bad : K₀[X] → Prop := fun h => (∀ i, O.valuation (h.coeff i : N) ≤ 1) ∧
    (∃ i, O.valuation (h.coeff i : N) = 1) ∧ O.valuation (aeval c' h) < 1 with hBad
  have haevO : ∀ h : K₀[X], (∀ i, O.valuation (h.coeff i : N) ≤ 1) → ∀ y ∈ O, aeval y h ∈ O := by
    intro h hh y hy
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem O.toSubring fun i _ => ?_
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ ((O.valuation_le_one_iff _).1 (hh i)) (O.pow_mem hy _)
  by_cases hex : ∃ h, Bad h
  swap
  · -- residually transcendental: `K₀(c)` is discrete
    push Not at hex
    have hvp0 : O.valuation (p : N) ≠ 0 :=
      (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
    refine absurd (hcon c' (hext c (isDiscr_adjoin_of_forall hK₀ hvp0 fun f hf => ?_)))
      (by rw [sub_self, map_zero]; exact not_le.2 zero_lt_one)
    obtain ⟨i, hi, himax⟩ := Finset.exists_max_image f.support
      (fun i => O.valuation (f.coeff i : N)) (Polynomial.nonempty_support_iff.2 hf)
    have hfi : f.coeff i ≠ 0 := mem_support_iff.1 hi
    have hfi' : (f.coeff i : N) ≠ 0 := fun h => hfi (Subtype.ext h)
    have hvfi : O.valuation (f.coeff i : N) ≠ 0 := (_root_.map_ne_zero _).2 hfi'
    refine ⟨i, hfi, ?_⟩
    set h := Polynomial.C (f.coeff i)⁻¹ * f
    have hcoef : ∀ j, (h.coeff j : N) = (f.coeff j : N) / f.coeff i := by
      intro j; simp [h, coeff_C_mul, div_eq_inv_mul]
    have hle : ∀ j, O.valuation (h.coeff j : N) ≤ 1 := by
      intro j
      rw [hcoef, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hvfi)]
      by_cases hj : j ∈ f.support
      · exact himax j hj
      · rw [notMem_support_iff.1 hj]; simp
    have hbad : ¬ O.valuation (aeval c' h) < 1 := fun hlt =>
      hex h ⟨hle, ⟨i, by rw [hcoef, div_self hfi', map_one]⟩, hlt⟩
    rw [not_lt] at hbad
    have h1 : O.valuation (aeval c' h) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (haevO h hle c' hc'O)) hbad
    have : aeval c' h = (f.coeff i : N)⁻¹ * aeval c' f := by
      rw [map_mul, aeval_C, map_inv₀]; rfl
    rw [this, map_mul, map_inv₀, inv_mul_eq_one₀ hvfi] at h1
    exact h1.symm
  -- a bad polynomial of minimal degree
  have hexd : ∃ m, ∃ h, Bad h ∧ h.natDegree = m := by
    obtain ⟨h, hh⟩ := hex; exact ⟨_, h, hh, rfl⟩
  set m := Nat.find hexd
  obtain ⟨h, hBh, hhm⟩ := Nat.find_spec hexd
  have hmin : ∀ g, Bad g → m ≤ g.natDegree := fun g hg => Nat.find_min' hexd ⟨g, hg, rfl⟩
  obtain ⟨hhle, ⟨i₁, hi₁⟩, hhv⟩ := hBh
  -- the leading coefficient is a unit
  have hlc : O.valuation (h.leadingCoeff : N) = 1 := by
    refine le_antisymm (hhle _) ?_
    by_contra hlt
    push Not at hlt
    have hi₁m : i₁ ≠ h.natDegree := by
      rintro rfl; rw [coeff_natDegree] at hi₁; rw [hi₁] at hlt; exact lt_irrefl _ hlt
    have hg : Bad h.eraseLead := by
      refine ⟨fun i => ?_, ⟨i₁, by rw [eraseLead_coeff_of_ne _ hi₁m]; exact hi₁⟩, ?_⟩
      · by_cases hi : i = h.natDegree
        · rw [hi, eraseLead_coeff_natDegree]; simp
        · rw [eraseLead_coeff_of_ne _ hi]; exact hhle i
      · have : aeval c' h = aeval c' h.eraseLead + (h.leadingCoeff : N) * c' ^ h.natDegree := by
          conv_lhs => rw [← eraseLead_add_C_mul_X_pow h]
          rw [map_add, map_mul, aeval_C, map_pow, aeval_X]
          rfl
        rw [show aeval c' h.eraseLead = aeval c' h - (h.leadingCoeff : N) * c' ^ h.natDegree by
          rw [this]; ring]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hhv ?_)
        rw [map_mul]
        calc _ ≤ O.valuation (h.leadingCoeff : N) * 1 :=
              mul_le_mul_right ((O.valuation_le_one_iff _).2 (O.pow_mem hc'O _)) _
          _ < 1 := by rw [mul_one]; exact hlt
    have h1 := hmin _ hg
    rcases h.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h2 | h2
    · omega
    · obtain ⟨-, ⟨i, hi⟩, -⟩ := hg
      rw [h2, coeff_zero] at hi; simp at hi
  have hlc0 : h.leadingCoeff ≠ 0 := by
    intro h0; rw [h0] at hlc; simp at hlc
  set h₁ := Polynomial.C h.leadingCoeff⁻¹ * h with hh₁
  have hh₁m : h₁.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc0)
  have hh₁deg : h₁.natDegree = m := by
    rw [hh₁, natDegree_C_mul (inv_ne_zero hlc0), hhm]
  have hh₁coef : ∀ i, (h₁.coeff i : N) = (h.leadingCoeff : N)⁻¹ * h.coeff i := by
    intro i; simp [hh₁, coeff_C_mul]
  have hh₁le : ∀ i, O.valuation (h₁.coeff i : N) ≤ 1 := by
    intro i; rw [hh₁coef, map_mul, map_inv₀, hlc, inv_one, one_mul]; exact hhle i
  have hh₁v : O.valuation (aeval c' h₁) < 1 := by
    have : aeval c' h₁ = (h.leadingCoeff : N)⁻¹ * aeval c' h := by
      rw [hh₁, map_mul, aeval_C, map_inv₀]; rfl
    rw [this, map_mul, map_inv₀, hlc, inv_one, one_mul]; exact hhv
  have hm0 : 0 < m := by
    by_contra h0
    push Not at h0
    have hdeg : h₁.natDegree = 0 := by omega
    have : h₁ = 1 := hh₁m.degree_le_zero_iff_eq_one.1 (natDegree_eq_zero_iff_degree_le_zero.1 hdeg)
    rw [this, map_one, map_one] at hh₁v
    exact lt_irrefl _ hh₁v
  -- a root of `h₁` in `K` close to `c`
  set H := h₁.map ψ
  have hHm : H.Monic := hh₁m.map ψ
  have hsplit := (IsAlgClosed.splits H).eq_prod_roots
  rw [hHm.leadingCoeff, map_one, one_mul] at hsplit
  obtain ⟨r, hrH, hr⟩ : ∃ r ∈ H.roots, O.valuation (c' - algebraMap K N r) < 1 := by
    by_contra hcon'
    push Not at hcon'
    have : 1 ≤ O.valuation (aeval c' H) := by
      rw [hsplit, map_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
      refine Multiset.one_le_prod_of_one_le fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
      exact hcon' r hr
    rw [haevψ] at this
    exact absurd hh₁v (not_lt.2 this)
  set r' := algebraMap K N r
  have hr'root : aeval r' h₁ = 0 := by
    rw [← haevψ]
    have := (mem_roots hHm.ne_zero).1 hrH
    rw [IsRoot, ← coe_aeval_eq_eval] at this
    rw [show r' = algebraMap K N r from rfl, aeval_algebraMap_apply, this, map_zero]
  have hr'O : r' ∈ O := by
    have : r' = c' - (c' - r') := by ring
    rw [this]
    exact O.sub_mem hc'O ((O.valuation_le_one_iff _).1 hr.le)
  refine absurd hr (not_lt.2 (hcon r' (hext r (isDiscr_adjoin_of_monic hK₀ hr'O hh₁m hr'root ?_))))
  -- residual independence of the powers of `r'`
  intro a ha hlt i hi
  by_contra hai
  push Not at hai
  set a' : ℕ → K₀ := fun j => if hj : j ∈ Finset.range h₁.natDegree then ⟨a j, (ha j hj).1⟩ else 0
  have ha' : ∀ j ∈ Finset.range h₁.natDegree, ((a' j : K₀) : N) = a j := by
    intro j hj; simp [a', Finset.mem_range.1 hj]
  set g : K₀[X] := ∑ j ∈ Finset.range h₁.natDegree, Polynomial.C (a' j) * X ^ j with hg
  have hgcoef : ∀ j, g.coeff j = if j ∈ Finset.range h₁.natDegree then a' j else 0 := by
    intro j
    rw [hg, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hgdeg : g.natDegree < m := by
    rw [← hh₁deg, hg]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := h₁.natDegree - 1)
      fun j hj => ?_) (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]; have := Finset.mem_range.1 hj; omega
  have hgbad : Bad g := by
    refine ⟨fun j => ?_, ⟨i, ?_⟩, ?_⟩
    · rw [hgcoef]
      split_ifs with hj
      · rw [ha' j hj]; exact (ha j hj).2
      · simp
    · rw [hgcoef, ite_eq_left hi, ha' i hi]; exact le_antisymm (ha i hi).2 hai
    · have hsum : aeval c' g = ∑ j ∈ Finset.range h₁.natDegree, a j * r' ^ j +
          ∑ j ∈ Finset.range h₁.natDegree, a j * (c' ^ j - r' ^ j) := by
        rw [← Finset.sum_add_distrib, hg, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [map_mul, aeval_C, map_pow, aeval_X, show algebraMap K₀ N (a' j) = a j from ha' j hj]
        ring
      rw [hsum]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt ?_)
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      rw [map_mul]
      calc O.valuation (a j) * O.valuation (c' ^ j - r' ^ j) ≤ 1 * O.valuation (c' ^ j - r' ^ j) :=
            mul_le_mul_left (ha j hj).2 _
        _ < 1 := by rw [one_mul]; exact valuation_pow_sub_pow_lt_one O hc'O hr'O hr j
  exact absurd (hmin g hgbad) (not_le.2 hgdeg)

omit [IsAlgClosed K] [CharP (ResidueField O) p] in
/-- `K₀(x)` is discrete for a Gauss element `x` over `K ⊇ K₀`. -/
theorem isDiscr_adjoin_gauss {K₀ : Subfield N} (hK₀R : K₀ ≤ (algebraMap K N).fieldRange)
    (hK₀ : IsDiscr O p K₀) {x : N} (hx : IsGaussElement K O x) :
    IsDiscr O p (IntermediateField.adjoin K₀ {x} : Set N) := by
  have hvp0 : O.valuation (p : N) ≠ 0 :=
    (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  refine isDiscr_adjoin_of_forall hK₀ hvp0 fun f hf => ?_
  let ψ := subfieldSection K hK₀R
  have hψ : (algebraMap K N).comp ψ = algebraMap K₀ N :=
    RingHom.ext (algebraMap_subfieldSection hK₀R)
  have hf' : f.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).2 hf
  obtain ⟨i, hi, -, hv⟩ := hx.valuation_aeval hf'
  refine ⟨i, fun h => hi (by rw [coeff_map, h, map_zero]), ?_⟩
  have heq : aeval x (f.map ψ) = aeval x f := by rw [aeval_def, eval₂_map, hψ, ← aeval_def]
  rw [heq] at hv
  rw [hv, coeff_map, algebraMap_subfieldSection]

end CoeffField

end DartLean
