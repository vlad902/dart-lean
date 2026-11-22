module

public import DartLean.Slop.RingProperties.P_119.ConstantDenominator

/-!
# Ohm's integrality criterion for power series, and the assembly for `A⟦X⟧` integrally closed

**Ohm's Theorem 3.2** (J. Ohm, *Some counterexamples related to integral closure in `D[[x]]`*,
Trans. Amer. Math. Soc. 122 (1966) 321–333, Theorem 3.2, in the form below): let `(A, 𝔪)` be a
local ring, `K` an `A`-algebra and `B ⊆ K` an `A`-subalgebra with `𝔪 B ⊆ A`. If `ŵ ∈ K⟦X⟧` has
all its coefficients in `B` and is integral over `A⟦X⟧` (via `PowerSeries.map`), then every
coefficient of `ŵ` is integral over `A`.

Proof (Ohm): let `a_t` be the first non-integral coefficient and `v = ŵ - Σ_{i<t} a_i X^i`, again
integral. In a monic equation `Σ y_i v^i = 0` over `A⟦X⟧`, split each `y_i` into its unit
coefficients and its coefficients in `𝔪`; the `𝔪`-parts contribute elements of `A⟦X⟧` because
`𝔪 B ⊆ A`. Comparing the coefficients of lowest `X`-order in the unit parts yields a polynomial
relation over `A` for `a_t` with a unit leading coefficient, so `a_t` is integral.

**Assembly (Q6).** For `A` a local integrally closed domain with ADR's property `(P₁)`
(`DartLean.HasColonP1`), a power series `ŵ ∈ K⟦X⟧` integral over `A⟦X⟧` with a nonzero
denominator in `A⟦X⟧` lies in `A⟦X⟧` as soon as `t · coeff j ŵ ∈ A` for all `t ∈ 𝔪` and all `j`.
Consequently `A⟦X⟧` is integrally closed once `DartLean.PowerSeriesMaxIdealCoeffCondition A K`
holds; this condition is the remaining (analytic) input.

## Main results

* `DartLean.isIntegral_coeff_of_maximalIdeal_mul_mem` — Ohm's Theorem 3.2.
* `DartLean.mem_range_map_of_maximalIdeal_mul_mem` — the assembly lemma.
* `DartLean.PowerSeriesMaxIdealCoeffCondition` — the remaining hypothesis, as a `Prop`.
* `DartLean.isIntegrallyClosed_powerSeries_of_maxIdealCoeffCondition` — `A⟦X⟧` is integrally
  closed for `A` local, integrally closed, with `(P₁)` and the above condition.
-/

@[expose] public section

namespace DartLean

open PowerSeries IsLocalRing

section UnitPart

variable {A : Type*} [CommRing A]

/-- The part of a power series made of its unit coefficients (other coefficients replaced by
`0`). -/
noncomputable def powerSeriesUnitPart (f : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun j => by classical exact if IsUnit (coeff j f) then coeff j f else 0

theorem coeff_powerSeriesUnitPart_eq_zero_or_isUnit (f : A⟦X⟧) (j : ℕ) :
    coeff j (powerSeriesUnitPart f) = 0 ∨ IsUnit (coeff j (powerSeriesUnitPart f)) := by
  simp only [powerSeriesUnitPart, coeff_mk]
  split_ifs with h
  · exact Or.inr h
  · exact Or.inl rfl

theorem coeff_sub_powerSeriesUnitPart_mem [IsLocalRing A] (f : A⟦X⟧) (j : ℕ) :
    coeff j (f - powerSeriesUnitPart f) ∈ maximalIdeal A := by
  simp only [map_sub, powerSeriesUnitPart, coeff_mk]
  split_ifs with h
  · simp
  · simpa using h

theorem powerSeriesUnitPart_one [Nontrivial A] : powerSeriesUnitPart (1 : A⟦X⟧) = 1 := by
  ext j
  simp only [powerSeriesUnitPart, coeff_mk, coeff_one]
  split_ifs <;> simp_all

end UnitPart

section Ohm

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- Coefficients of powers of a power series with coefficients in a subalgebra `B` lie in `B`. -/
theorem coeff_pow_mem_of_forall_coeff_mem (B : Subalgebra A K) {F : K⟦X⟧}
    (hF : ∀ j, coeff j F ∈ B) (i j : ℕ) : coeff j (F ^ i) ∈ B := by
  have hF' : F ∈ (PowerSeries.map (B.val : B →+* K)).range :=
    (powerSeries_mem_range_map_iff _ _).mpr fun j => ⟨⟨_, hF j⟩, rfl⟩
  obtain ⟨y, hy⟩ := (powerSeries_mem_range_map_iff _ _).mp (pow_mem hF' i) j
  rw [← hy]
  exact y.property

/-- If `I • B ⊆ A`, the coefficients of `f ∈ A⟦X⟧` lie in `I` and those of `F ∈ K⟦X⟧` lie in
`B`, then `f F ∈ A⟦X⟧`. -/
theorem map_mul_mem_range_of_coeff_mem (B : Subalgebra A K) (I : Ideal A)
    (hB : ∀ t ∈ I, ∀ b ∈ B, algebraMap A K t * b ∈ (algebraMap A K).range)
    {f : A⟦X⟧} (hf : ∀ j, coeff j f ∈ I) {F : K⟦X⟧} (hF : ∀ j, coeff j F ∈ B) :
    PowerSeries.map (algebraMap A K) f * F ∈ (PowerSeries.map (algebraMap A K)).range := by
  rw [powerSeries_mem_range_map_iff]
  intro n
  rw [coeff_mul]
  exact sum_mem fun p _ => by rw [coeff_map]; exact hB _ (hf _) _ (hF _)

/-- An element `a` satisfying `Σ_{i<N} c_i a^(i+1) ∈ A`, where each `c_i` is zero or a unit and
not all `c_i` vanish, is integral over `A`. -/
theorem isIntegral_of_sum_mul_pow_succ_eq (c : ℕ → A) (N : ℕ)
    (hc : ∀ i < N, c i = 0 ∨ IsUnit (c i)) (hne : ∃ i < N, c i ≠ 0) {a : K} {y : A}
    (h : ∑ i ∈ Finset.range N, algebraMap A K (c i) * a ^ (i + 1) = algebraMap A K y) :
    IsIntegral A a := by
  classical
  let P : Polynomial A :=
    ∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ (i + 1) - Polynomial.C y
  have hcoeff : ∀ d, P.coeff (d + 1) = if d < N then c d else 0 := by
    intro d
    simp [P]
  have haval : Polynomial.aeval a P = 0 := by
    simp [P, h]
  obtain ⟨i, hi, hci⟩ := hne
  have hPi : P.coeff (i + 1) ≠ 0 := by rwa [hcoeff, ite_eq_left hi]
  have hP0 : P ≠ 0 := fun h0 => hPi (by rw [h0, Polynomial.coeff_zero])
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d + 1 :=
    Nat.exists_eq_add_one.mpr (lt_of_lt_of_le (Nat.succ_pos i)
      (Polynomial.le_natDegree_of_ne_zero hPi))
  have hlc : P.leadingCoeff = if d < N then c d else 0 := by
    rw [Polynomial.leadingCoeff, hd, hcoeff]
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hunit : IsUnit P.leadingCoeff := by
    by_cases hdN : d < N
    · rw [hlc, ite_eq_left hdN] at hlc0 ⊢
      exact (hc d hdN).resolve_left hlc0
    · rw [hlc, ite_eq_right hdN] at hlc0
      exact absurd rfl hlc0
  have hint : IsIntegral A (P.leadingCoeff • a) := isIntegral_leadingCoeff_smul P a haval
  obtain ⟨u, hu⟩ := hunit
  have : a = (↑u⁻¹ : A) • (P.leadingCoeff • a) := by
    rw [← hu, smul_smul, Units.inv_mul, one_smul]
  rw [this]
  exact hint.smul _

variable [IsLocalRing A]

/-- The core of Ohm's argument: if `v ∈ K⟦X⟧` has coefficients in `B` (with `𝔪 B ⊆ A`), is
integral over `A⟦X⟧`, and its coefficients below `t` vanish, then `coeff t v` is integral over
`A`. -/
theorem isIntegral_coeff_of_forall_lt_eq_zero (B : Subalgebra A K)
    (hB : ∀ t ∈ maximalIdeal A, ∀ b ∈ B, algebraMap A K t * b ∈ (algebraMap A K).range)
    {v : K⟦X⟧} (hvB : ∀ j, coeff j v ∈ B) (hv : IsIntegral A⟦X⟧ v) {t : ℕ}
    (ht : ∀ j < t, coeff j v = 0) : IsIntegral A (coeff t v) := by
  classical
  set μ : A⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (algebraMap A K) with hμ
  obtain ⟨p, hpm, hp⟩ := hv
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.elim (coeff t v) 0]
    exact isIntegral_zero
  set n := p.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hpm h0, Polynomial.eval₂_one] at hp
    exact one_ne_zero hp
  obtain ⟨v', rfl⟩ := X_pow_dvd_iff.mpr ht
  have ha : coeff t (X ^ t * v') = constantCoeff v' := by
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  rw [ha]
  -- the unit parts of the coefficients `y_{i+1}`, shifted by `X ^ (t (i+1))`
  let U : ℕ → A⟦X⟧ := fun i =>
    powerSeriesUnitPart (p.coeff (i + 1)) * X ^ (t * (i + 1))
  -- Step 1: `Σ_{i<n} U_i v' ^ (i+1) ∈ A⟦X⟧`
  have hsum : ∑ i ∈ Finset.range n, μ (U i) * v' ^ (i + 1) ∈ μ.range := by
    have e : ∀ i, μ (U i) * v' ^ (i + 1) + μ (p.coeff (i + 1) -
        powerSeriesUnitPart (p.coeff (i + 1))) * (X ^ t * v') ^ (i + 1) =
        algebraMap A⟦X⟧ K⟦X⟧ (p.coeff (i + 1)) * (X ^ t * v') ^ (i + 1) := by
      intro i
      rw [PowerSeries.algebraMap_apply'']
      simp only [U, map_sub, map_mul, map_pow, μ, map_X, pow_mul, mul_pow]
      ring
    have hp' := hp
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ'] at hp'
    have key : ∑ i ∈ Finset.range n, μ (U i) * v' ^ (i + 1) =
        -(μ (p.coeff 0) + ∑ i ∈ Finset.range n, μ (p.coeff (i + 1) -
          powerSeriesUnitPart (p.coeff (i + 1))) * (X ^ t * v') ^ (i + 1)) := by
      rw [eq_neg_iff_add_eq_zero, ← hp', ← hn]
      simp only [pow_zero, mul_one, ← e, Finset.sum_add_distrib]
      change _ = _ + _ + μ (p.coeff 0)
      ring
    rw [key]
    refine neg_mem (add_mem ⟨p.coeff 0, rfl⟩ (sum_mem fun i _ => ?_))
    exact map_mul_mem_range_of_coeff_mem B _ hB
      (coeff_sub_powerSeriesUnitPart_mem _) (coeff_pow_mem_of_forall_coeff_mem B hvB _)
  -- Step 2: the lowest `X`-order `m` among the `U i`
  have hex : ∃ m, ∃ i ∈ Finset.range n, coeff m (U i) ≠ 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hn0)
    refine ⟨t * (k + 1), k, Finset.mem_range.mpr (by omega), ?_⟩
    have h1 : p.coeff (k + 1) = 1 := by rw [← hk, hn, hpm.coeff_natDegree]
    simp only [U, h1, powerSeriesUnitPart_one, one_mul, coeff_X_pow_self]
    exact one_ne_zero
  set m := Nat.find hex with hm
  obtain ⟨i₀, hi₀, hi₀m⟩ := Nat.find_spec hex
  have hmin : ∀ j < m, ∀ i ∈ Finset.range n, coeff j (U i) = 0 := by
    intro j hj i hi
    by_contra h
    exact Nat.find_min hex hj ⟨i, hi, h⟩
  -- Step 3: compare the coefficients of `X ^ m`
  obtain ⟨y, hy⟩ := (powerSeries_mem_range_map_iff _ _).mp hsum m
  have hcoeffm : coeff m (∑ i ∈ Finset.range n, μ (U i) * v' ^ (i + 1)) =
      ∑ i ∈ Finset.range n, algebraMap A K (coeff m (U i)) * constantCoeff v' ^ (i + 1) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [powerSeries_coeff_mul_of_forall_lt _ fun j hj => by
      rw [hμ, coeff_map, hmin j hj i hi, map_zero]]
    rw [hμ, coeff_map, map_pow]
  rw [hcoeffm] at hy
  refine isIntegral_of_sum_mul_pow_succ_eq (fun i => coeff m (U i)) n (fun i hi => ?_)
    ⟨i₀, Finset.mem_range.mp hi₀, hi₀m⟩ hy.symm
  -- coefficients of `U i` are zero or units
  simp only [U, coeff_mul_X_pow']
  split_ifs
  · exact coeff_powerSeriesUnitPart_eq_zero_or_isUnit _ _
  · exact Or.inl rfl

/-- **Ohm's Theorem 3.2.** Let `(A, 𝔪)` be local, `K` an `A`-algebra and `B ⊆ K` an
`A`-subalgebra with `𝔪 B ⊆ A`. If `ŵ ∈ K⟦X⟧` has its coefficients in `B` and is integral over
`A⟦X⟧`, then every coefficient of `ŵ` is integral over `A`. -/
theorem isIntegral_coeff_of_maximalIdeal_mul_mem (B : Subalgebra A K)
    (hB : ∀ t ∈ maximalIdeal A, ∀ b ∈ B, algebraMap A K t * b ∈ (algebraMap A K).range)
    {w : K⟦X⟧} (hwB : ∀ j, coeff j w ∈ B) (hw : IsIntegral A⟦X⟧ w) :
    ∀ n, IsIntegral A (coeff n w) := by
  classical
  by_contra hcon
  push Not at hcon
  set t := Nat.find hcon
  have ht : ¬IsIntegral A (coeff t w) := Nat.find_spec hcon
  have hlt : ∀ j < t, IsIntegral A (coeff j w) := fun j hj => not_not.mp (Nat.find_min hcon hj)
  let P : K⟦X⟧ := ∑ j ∈ Finset.range t, C (coeff j w) * X ^ j
  have hPcoeff : ∀ k, coeff k P = if k < t then coeff k w else 0 := by
    intro k
    simp [P]
  have hX : IsIntegral A⟦X⟧ (X : K⟦X⟧) := by
    rw [← map_X (algebraMap A K)]
    exact isIntegral_algebraMap
  have hP : IsIntegral A⟦X⟧ P := by
    refine (integralClosure A⟦X⟧ K⟦X⟧).sum_mem fun j hj => ?_
    refine (integralClosure A⟦X⟧ K⟦X⟧).mul_mem ?_ ((integralClosure A⟦X⟧ K⟦X⟧).pow_mem hX _)
    exact (hlt j (Finset.mem_range.mp hj)).map_of_comp_eq (C (R := A)) (C (R := K))
      (by ext a : 1; simp [PowerSeries.algebraMap_apply''])
  have hv := hw.sub hP
  have hvB : ∀ j, coeff j (w - P) ∈ B := by
    intro j
    rw [map_sub, hPcoeff]
    split_ifs
    · rw [sub_self]; exact zero_mem B
    · rw [sub_zero]; exact hwB j
  have h0 : ∀ j < t, coeff j (w - P) = 0 := by
    intro j hj
    rw [map_sub, hPcoeff, ite_eq_left hj, sub_self]
  have := isIntegral_coeff_of_forall_lt_eq_zero B hB hvB hv h0
  rw [map_sub, hPcoeff, ite_eq_right (lt_irrefl t), sub_zero] at this
  exact ht this

end Ohm

section Assembly

variable {A K : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [CommRing K] [Algebra A K]
  [IsFractionRing A K] [IsIntegrallyClosed A]

/-- **Assembly lemma (Q6).** Let `A` be a local integrally closed domain with `(P₁)` and fraction
ring `K`, and let `ŵ ∈ K⟦X⟧` be integral over `A⟦X⟧` with `g ŵ ∈ A⟦X⟧` for some nonzero `g`.
If `t · coeff j ŵ ∈ A` for all `t ∈ 𝔪` and all `j`, then `ŵ ∈ A⟦X⟧`. -/
theorem mem_range_map_of_maximalIdeal_mul_mem (hP : HasColonP1 A K) {w : K⟦X⟧}
    (hw : IsIntegral A⟦X⟧ w) {g : A⟦X⟧} (hg : g ≠ 0)
    (hgw : PowerSeries.map (algebraMap A K) g * w ∈ (PowerSeries.map (algebraMap A K)).range)
    (hm : ∀ t ∈ maximalIdeal A, ∀ j, algebraMap A K t * coeff j w ∈ (algebraMap A K).range) :
    w ∈ (PowerSeries.map (algebraMap A K)).range := by
  let B := Algebra.adjoin A (Set.range fun n => coeff n w)
  have hB : ∀ t ∈ maximalIdeal A, ∀ b ∈ B, algebraMap A K t * b ∈ (algebraMap A K).range := by
    intro t ht b hb
    refine hP.mul_mem_of_mem_adjoin (fun u hu => ?_) hb
    obtain ⟨n, rfl⟩ := hu
    exact ⟨isAlmostIntegral_coeff hw hg hgw n, hm t ht n⟩
  have hint := isIntegral_coeff_of_maximalIdeal_mul_mem B hB
    (fun n => Algebra.subset_adjoin ⟨n, rfl⟩) hw
  rw [powerSeries_mem_range_map_iff]
  exact fun n => IsIntegrallyClosed.isIntegral_iff.mp (hint n)

variable (A K) in
/-- The remaining (analytic) input for "`A⟦X⟧` is integrally closed": every `ŵ ∈ K⟦X⟧` integral
over `A⟦X⟧` with a denominator `g ∈ A⟦X⟧`, `g(0) ≠ 0`, satisfies `t · coeff j ŵ ∈ A` for all
`t ∈ 𝔪` and all `j`. -/
def PowerSeriesMaxIdealCoeffCondition : Prop :=
  ∀ w : K⟦X⟧, IsIntegral A⟦X⟧ w → ∀ g : A⟦X⟧, constantCoeff g ≠ 0 →
    PowerSeries.map (algebraMap A K) g * w ∈ (PowerSeries.map (algebraMap A K)).range →
    ∀ t ∈ maximalIdeal A, ∀ j, algebraMap A K t * coeff j w ∈ (algebraMap A K).range

end Assembly

section Final

variable {A K : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A] [Field K]
  [Algebra A K] [IsFractionRing A K]

/-- `A⟦X⟧` is integrally closed when `A` is a local integrally closed domain with `(P₁)` (ADR,
relative to `A*`) satisfying `PowerSeriesMaxIdealCoeffCondition`. -/
theorem isIntegrallyClosed_powerSeries_of_maxIdealCoeffCondition (hP : HasColonP1 A K)
    (h : PowerSeriesMaxIdealCoeffCondition A K) : IsIntegrallyClosed A⟦X⟧ := by
  refine isIntegrallyClosed_powerSeries_of_forall (K := K) fun w hw ⟨g, hg, hgw⟩ => ?_
  obtain ⟨g', hg', hg'w⟩ := exists_constantCoeff_ne_zero_mul_mem_range _ hg hgw
  have hg'0 : g' ≠ 0 := fun h0 => hg' (by rw [h0, map_zero])
  exact mem_range_map_of_maximalIdeal_mul_mem hP hw hg'0 hg'w (h w hw g' hg' hg'w)

end Final

end DartLean
