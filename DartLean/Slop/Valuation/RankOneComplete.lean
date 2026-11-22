module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Etale.Basic
public import DartLean.Slop.Valuation.IntegralClosure
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

/-!
# Complete rank-one valued fields, defectless and unramified extensions

* `IsRankOneComplete O` — `O` is a valuation subring of Krull dimension `≤ 1`, `ϖ`-adically
  complete for some nonzero nonunit `ϖ` (algebraic stand-in for "complete rank-one valued field").
* `IsDefectless O E` — the integral closure of `O` in `E` is `O`-finite.
* `IsUnramifiedOver O E` — the integral closure of `O` in `E` is finite étale over `O`.
-/

universe u

namespace DartLean

open IsLocalRing

/-- `O` is a **complete rank-one valuation subring**: Krull dimension `≤ 1`, and complete and
separated for the `ϖ`-adic topology of some nonzero element `ϖ` of the maximal ideal (for a
rank-one valuation ring this is the valuation topology). -/
def IsRankOneComplete {N : Type u} [Field N] (O : ValuationSubring N) : Prop :=
  Ring.KrullDimLE 1 O ∧
    ∃ ϖ : O, ϖ ≠ 0 ∧ ϖ ∈ maximalIdeal O ∧ IsAdicComplete (Ideal.span {ϖ}) O

/-- `E/N` is **defectless** (for the valuation subring `O` of `N`): the integral closure of `O`
in `E` is a finite `O`-module.  For a complete rank-one `O` with divisible value group this is
`[E : N] = f(E/N)` (dimension criterion `finite_integralClosure_iff`); it is the only form in which
defectlessness is
used downstream. -/
def IsDefectless {N : Type u} [Field N] (O : ValuationSubring N) (E : Type u) [Field E]
    [Algebra N E] : Prop :=
  letI : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  Module.Finite O (integralClosure O E)

/-- `E/N` is **unramified** for `O`: the integral closure of `O` in `E` is finite and étale over
`O` (for complete `O`: `E = N(y)` with `y` a root of a monic lift of a separable irreducible
residue polynomial). -/
def IsUnramifiedOver {N : Type u} [Field N] (O : ValuationSubring N) (E : Type u) [Field E]
    [Algebra N E] : Prop :=
  letI : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  Module.Finite O (integralClosure O E) ∧ Algebra.Etale O (integralClosure O E)

/-!
## Complete rank-one valued fields

References: Endler, *Valuation Theory* (1972) §16–17 (henselian valuation rings), Kuhlmann's book
draft ch. 9 (Hensel's lemma); Mathlib `IsAdicComplete.henselianRing`, `HenselianLocalRing.TFAE`.

`O` is a valuation subring of the field `N` with `IsRankOneComplete O`.  Exported:

* `henselianLocalRing_of_isRankOneComplete` — Hensel's lemma (`(ϖ)`-adic completeness gives a
  henselian pair `(O, ϖO)`; `𝔪/ϖO` is nil because the rank is one; lift along the nil ideal).
* `exists_unique_extension` — for `E/N` finite, the integral closure of `O` in `E` is the unique
  valuation subring of `E` over `O`, and it is again complete of rank one.
* `isDefectless_of_tower`, `isDefectless_of_le` — defectlessness in towers.
* `exists_eq_mul_unit_of_divisible` — if the value group of `O` is divisible, every finite
  extension has the same value group (`e = 1`).

Reusable helpers (all proved here; `E/N` a finite extension, `W` a valuation subring of `E` with
`W.comap (algebraMap N E) = O`, `O` rank-one complete):

* `exists_rankOneData`/`RankOneData` — field-level form of `IsRankOneComplete O`
  (`ϖ ∈ O`, `ϖ⁻¹ ∉ O`, `Hausdorff`, `precomplete`).
* `exists_pow_eq_mul_unit` — **core lemma** (no completeness): for any valuation subring `W` of an
  algebraic extension `E/N` and `x ≠ 0`, a power `x ^ k` is `c * v` with `c ∈ N`, `v ∈ Wˣ`.
* `RankOneData.le_of_comap_eq` — uniqueness of the extension (`W₂ ≤ W₁`).
* `RankOneData.isIntegral_of_mem`/`RankOneData.mem_iff_isIntegral` — `W` is the integral closure of
  `O` in `E`.
* `RankOneData.isRankOneComplete_of_comap` — `W` is complete of rank one.
* `RankOneData.exists_valuationSubring_comap_eq` — existence of an extension (Chevalley).
* `exists_bound_coeffs`, `exists_limit_coeffs` — coordinates (in an `N`-independent family inside
  `W`) of elements of `W` have bounded denominators, and `ϖ`-Cauchy coordinate sequences converge
  (the "equivalence of norms" argument, done with valuation rings only).
* `module_finite_integralClosure_of_subfield` — over any valuation ring, finiteness of the
  integral closure passes to subfields.
* `module_finite_integralClosure_trans` — finiteness of integral closures in towers.
-/

section Hensel

open Polynomial

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma exists_pow_mem_span_of_mem_maximalIdeal [IsDomain R] [Ring.KrullDimLE 1 R] {ϖ : R}
    (h0 : ϖ ≠ 0) {c : R} (hc : c ∈ maximalIdeal R) :
    ∃ n : ℕ, c ^ n ∈ Ideal.span {ϖ} := by
  have : c ∈ (Ideal.span {ϖ}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP, hPp⟩
    have hne : P ≠ ⊥ := by
      rintro rfl
      exact h0 (by simpa using hP (Ideal.subset_span rfl))
    have := hPp.isMaximal_of_ne_bot hne
    rw [IsLocalRing.eq_maximalIdeal this]; exact hc
  exact this

lemma exists_approx_root [IsDomain R] [Ring.KrullDimLE 1 R] {ϖ : R} (h0 : ϖ ≠ 0) (f : R[X])
    (a₀ : R) (h₁ : f.eval a₀ ∈ maximalIdeal R) (h₂ : IsUnit (f.derivative.eval a₀)) :
    ∃ b : R, b - a₀ ∈ maximalIdeal R ∧ f.eval b ∈ Ideal.span {ϖ} := by
  obtain ⟨n, hn⟩ := exists_pow_mem_span_of_mem_maximalIdeal h0 h₁
  set c := f.eval a₀ with hc
  obtain ⟨u, hu⟩ := h₂.exists_right_inv
  have step : ∀ k : ℕ, ∃ b : R, c ∣ b - a₀ ∧ c ^ (k + 1) ∣ f.eval b := by
    intro k
    induction k with
    | zero => exact ⟨a₀, by simp, by simp [hc]⟩
    | succ k ih =>
      obtain ⟨b, hb1, hb2⟩ := ih
      obtain ⟨q, hq⟩ := binomExpansion f b (-(f.eval b * u))
      have hcf : c ∣ f.eval b := (dvd_pow_self c (Nat.succ_ne_zero k)).trans hb2
      have hder : c ∣ f.derivative.eval b - f.derivative.eval a₀ :=
        hb1.trans (Polynomial.sub_dvd_eval_sub _ _ _)
      refine ⟨b + -(f.eval b * u), ?_, ?_⟩
      · have : b + -(f.eval b * u) - a₀ = (b - a₀) - f.eval b * u := by ring
        rw [this]
        exact dvd_sub hb1 (hcf.mul_right _)
      · have e1 : f.eval (b + -(f.eval b * u)) =
            f.eval b * ((f.derivative.eval a₀ - f.derivative.eval b) * u) +
              q * u ^ 2 * f.eval b * f.eval b := by
          rw [hq]
          have : f.derivative.eval a₀ * u = 1 := hu
          linear_combination (-(f.eval b)) * this
        rw [e1]
        refine dvd_add ?_ ?_
        · rw [pow_succ]
          refine mul_dvd_mul hb2 ?_
          obtain ⟨t, ht⟩ := hder
          exact ⟨-(t * u), by linear_combination (-u) * ht⟩
        · have : c ^ (k + 1 + 1) ∣ f.eval b * f.eval b := by
            rw [pow_succ]
            exact mul_dvd_mul hb2 hcf
          have := this.mul_left (q * u ^ 2)
          simpa only [mul_assoc] using this
  obtain ⟨b, hb1, hb2⟩ := step n
  refine ⟨b, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hb1
    rw [ht]; exact Ideal.mul_mem_right _ _ h₁
  · obtain ⟨t, ht⟩ := hb2
    rw [ht, pow_succ]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hn)

theorem henselianLocalRing_of_nil [IsDomain R] [Ring.KrullDimLE 1 R] {ϖ : R} (h0 : ϖ ≠ 0)
    (hϖ : ϖ ∈ maximalIdeal R) [IsAdicComplete (Ideal.span {ϖ}) R] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ := by
    obtain ⟨b, hb, hfb⟩ := exists_approx_root h0 f a₀ h₁ h₂
    have hder : f.derivative.eval b - f.derivative.eval a₀ ∈ maximalIdeal R := by
      obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub b a₀ f.derivative
      rw [ht]; exact Ideal.mul_mem_right _ _ hb
    have hu : IsUnit (f.derivative.eval b) := by
      by_contra hn
      have hn' : f.derivative.eval b ∈ maximalIdeal R := (mem_maximalIdeal _).2 hn
      have : f.derivative.eval a₀ ∈ maximalIdeal R := by
        have := sub_mem hn' hder
        simpa using this
      exact (mem_maximalIdeal _).1 this h₂
    have hle : Ideal.span {ϖ} ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).2 hϖ
    obtain ⟨a, ha, hab⟩ := HenselianRing.is_henselian (I := Ideal.span {ϖ}) f hf b hfb
      (hu.map (Ideal.Quotient.mk _))
    refine ⟨a, ha, ?_⟩
    have := add_mem (hle hab) hb
    simpa using this

end Hensel

section CoreLemma

variable {N E : Type*} [Field N] [Field E] [Algebra N E]

/-- **Core lemma (`e`-finiteness).**  If `W` is a valuation subring of a field `E` algebraic over
`N` and `x ∈ E` is nonzero, then some positive power of `x` is a `W`-unit times an element of `N`.
(In the minimal polynomial relation `Σ aᵢ xⁱ = 0`, the minimal valuation among the terms is attained
twice.) -/
theorem exists_pow_eq_mul_unit [Algebra.IsAlgebraic N E] (W : ValuationSubring E) {x : E}
    (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : N, c ≠ 0 ∧ ∃ v : W, IsUnit v ∧ x ^ k = algebraMap N E c * (v : E) := by
  classical
  have hint : IsIntegral N x := Algebra.IsIntegral.isIntegral x
  obtain ⟨p, hp⟩ : ∃ p, p = minpoly N x := ⟨_, rfl⟩
  have h0 : p.coeff 0 ≠ 0 := hp ▸ minpoly.coeff_zero_ne_zero hint hx
  set s := (Finset.range (p.natDegree + 1)).filter (fun i => p.coeff i ≠ 0) with hs
  set t : ℕ → E := fun i => algebraMap N E (p.coeff i) * x ^ i with ht
  have htne : ∀ i ∈ s, t i ≠ 0 := by
    intro i hi
    have := (Finset.mem_filter.1 hi).2
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap N E).injective).2 this) (pow_ne_zero _ hx)
  have hsum : ∑ i ∈ s, t i = 0 := by
    have h1 := minpoly.aeval N x
    rw [Polynomial.aeval_eq_sum_range, ← hp] at h1
    rw [hs, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) h1
    intro i _
    by_cases h : p.coeff i = 0
    · simp [h]
    · simp [ht, h, Algebra.smul_def]
  have hmem0 : (0 : ℕ) ∈ s := by
    simp [hs, h0]
  obtain ⟨j, hj, hjne, h, hh⟩ := exists_max_coeff W E s t ⟨0, hmem0, htne 0 hmem0⟩
  have hh1 : ∀ i ∈ s, (h i : E) * t j = t i := hh
  have hsum' : ∑ i ∈ s, (h i : E) = 0 := by
    have : (∑ i ∈ s, (h i : E)) * t j = 0 := by
      rw [Finset.sum_mul, ← hsum]
      exact Finset.sum_congr rfl hh1
    exact (mul_eq_zero.1 this).resolve_right hjne
  have hhj : (h j : E) = 1 := by
    have := hh1 j hj
    exact mul_right_cancel₀ hjne (by rw [this, one_mul])
  obtain ⟨i, hi, hij, hu⟩ : ∃ i ∈ s, i ≠ j ∧ IsUnit (h i) := by
    by_contra hcon
    push Not at hcon
    have hsub : ∑ i ∈ s.erase j, h i ∈ IsLocalRing.maximalIdeal W := by
      refine Ideal.sum_mem _ fun i hi => ?_
      rw [IsLocalRing.mem_maximalIdeal]
      exact hcon i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    have : ∑ i ∈ s, h i = 0 := by
      apply Subtype.ext
      simpa using hsum'
    rw [← Finset.add_sum_erase s _ hj] at this
    have h1 : h j = 1 := Subtype.ext (by simpa using hhj)
    rw [h1] at this
    have h1m : (1 : W) ∈ IsLocalRing.maximalIdeal W := by
      have e : (1 : W) = -∑ i ∈ s.erase j, h i := eq_neg_of_add_eq_zero_left this
      rw [e]
      exact Ideal.neg_mem_iff _ |>.2 hsub
    exact (IsLocalRing.mem_maximalIdeal _).1 h1m isUnit_one
  have hai : p.coeff i ≠ 0 := (Finset.mem_filter.1 hi).2
  have haj : p.coeff j ≠ 0 := (Finset.mem_filter.1 hj).2
  have hrel : (h i : E) * (algebraMap N E (p.coeff j) * x ^ j) = algebraMap N E (p.coeff i) * x ^ i :=
    hh1 i hi
  have hai' : algebraMap N E (p.coeff i) ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hai
  have haj' : algebraMap N E (p.coeff j) ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 haj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · -- i < j
    refine ⟨j - i, Nat.sub_pos_of_lt hlt, p.coeff i / p.coeff j, div_ne_zero hai haj,
      ((hu.unit⁻¹ : Wˣ) : W), Units.isUnit _, ?_⟩
    have hj' : x ^ j = x ^ i * x ^ (j - i) := by rw [← pow_add]; congr 1; omega
    have hui : (((hu.unit⁻¹ : Wˣ) : W) : E) * (h i : E) = 1 := by
      have e : ((hu.unit⁻¹ : Wˣ) : W) * h i = 1 := hu.val_inv_mul
      exact_mod_cast congrArg (fun w : W => (w : E)) e
    set u : E := (((hu.unit⁻¹ : Wˣ) : W) : E)
    have hxi : x ^ i ≠ 0 := pow_ne_zero _ hx
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff haj']
    apply mul_left_cancel₀ hxi
    linear_combination u * hrel + (-(algebraMap N E (p.coeff j)) * x ^ j) * hui +
      (-(algebraMap N E (p.coeff j))) * hj'
  · -- j < i
    refine ⟨i - j, Nat.sub_pos_of_lt hgt, p.coeff j / p.coeff i, div_ne_zero haj hai, h i, hu, ?_⟩
    have hi' : x ^ i = x ^ j * x ^ (i - j) := by rw [← pow_add]; congr 1; omega
    rw [map_div₀]
    field_simp
    have hxj : x ^ j ≠ 0 := pow_ne_zero _ hx
    apply mul_left_cancel₀ hxj
    rw [hi'] at hrel
    linear_combination (-1 : E) * hrel

/-- In a valuation subring `W`, `z ^ k ∈ W` (`k > 0`) implies `z ∈ W`. -/
theorem mem_of_pow_mem_valuationSubring {W : ValuationSubring E} {z : E} {k : ℕ} (hk : 0 < k)
    (h1 : z ^ k ∈ W) : z ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at h1 ⊢
  rw [map_pow] at h1
  exact (pow_le_one_iff_of_nonneg zero_le hk.ne').1 h1

variable (O : ValuationSubring N)

/-- **`e = 1` over a divisible value group** (core of `exists_eq_mul_unit_of_divisible`). -/
theorem exists_eq_mul_unit_aux [Algebra.IsAlgebraic N E]
    (hdiv : ∀ x : N, x ≠ 0 → ∀ n : ℕ, 0 < n → ∃ y : N, y ≠ 0 ∧ x / y ^ n ∈ O ∧ y ^ n / x ∈ O)
    (W : ValuationSubring E) (hW : W.comap (algebraMap N E) = O) (x : E) (hx : x ≠ 0) :
    ∃ c : N, c ≠ 0 ∧ x / algebraMap N E c ∈ W ∧ algebraMap N E c / x ∈ W := by
  have hmemO : ∀ t : N, t ∈ O → algebraMap N E t ∈ W := fun t ht => by
    rw [← ValuationSubring.mem_comap, hW]; exact ht
  obtain ⟨k, hk, c, hc, v, hv, hxk⟩ := exists_pow_eq_mul_unit (N := N) W hx
  obtain ⟨y, hy, hy1, hy2⟩ := hdiv c hc k hk
  have hy' : algebraMap N E y ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hy
  have hv' : (v : E) ≠ 0 := by
    intro h; exact hv.ne_zero (Subtype.ext h)
  have hinv : ((v : E))⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hv.exists_right_inv
    have : ((v : E))⁻¹ = (u : E) := by
      have := congrArg (fun w : W => (w : E)) hu
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      field_simp
      exact this.symm
    rw [this]; exact u.property
  refine ⟨y, hy, ?_⟩
  have hz1 : (x / algebraMap N E y) ^ k ∈ W := by
    have : (x / algebraMap N E y) ^ k = algebraMap N E (c / y ^ k) * (v : E) := by
      rw [div_pow, hxk, map_div₀, map_pow]; ring
    rw [this]; exact W.mul_mem _ _ (hmemO _ hy1) v.property
  have hz2 : ((x / algebraMap N E y) ^ k)⁻¹ ∈ W := by
    have : ((x / algebraMap N E y) ^ k)⁻¹ = algebraMap N E (y ^ k / c) * ((v : E))⁻¹ := by
      rw [div_pow, hxk, map_div₀, map_pow]
      field_simp
    rw [this]; exact W.mul_mem _ _ (hmemO _ hy2) hinv
  have h1 := mem_of_pow_mem_valuationSubring hk hz1
  have h2 : (x / algebraMap N E y)⁻¹ ∈ W := mem_of_pow_mem_valuationSubring hk (by rwa [inv_pow])
  exact ⟨h1, by simpa [inv_div] using h2⟩

end CoreLemma

section Subextension

open scoped nonZeroDivisors

variable {O E E' : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [Field E] [Field E']
  [Algebra O E] [Algebra O E'] [Algebra E E'] [IsScalarTower O E E']

/-- **Pure subextension lemma.** Over a valuation ring `O`, if the integral closure of `O` in `E'` is
a finite `O`-module, so is the integral closure in any subfield `E ⊆ E'` (with `O → E` injective):
the quotient `S'/S` is finitely generated and torsion-free, hence flat, hence free, so `S` is a
direct summand of `S'`. -/
theorem module_finite_integralClosure_of_subfield (hinj : Function.Injective (algebraMap O E))
    [Module.Finite O (integralClosure O E')] : Module.Finite O (integralClosure O E) := by
  classical
  let g : E →ₐ[O] E' := IsScalarTower.toAlgHom O E E'
  have hg : Function.Injective g := (algebraMap E E').injective
  let F : integralClosure O E →ₐ[O] integralClosure O E' :=
    AlgHom.codRestrict (g.comp (integralClosure O E).val) (integralClosure O E')
      (fun x => by
        have := x.property.map g
        exact this)
  let f : integralClosure O E →ₗ[O] integralClosure O E' := F.toLinearMap
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply hg
    exact congrArg Subtype.val hxy
  let π := (LinearMap.range f).mkQ
  have htor : Submodule.torsion O (integralClosure O E' ⧸ LinearMap.range f) = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff q).1 hq
    obtain ⟨s', rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨s, hs⟩ := ha
    have ha0 : algebraMap O E (a : O) ≠ 0 := by
      intro h
      have : (a : O) = 0 := hinj (by simpa using h)
      exact nonZeroDivisors.coe_ne_zero a this
    have hs1 : algebraMap E E' (s : E) = algebraMap O E' (a : O) * (s' : E') := by
      have := congrArg Subtype.val hs
      simp only [Algebra.smul_def] at this
      exact this
    set e : E := (s : E) / algebraMap O E (a : O) with he
    have hge : algebraMap E E' e = (s' : E') := by
      have h2 : algebraMap O E' (a : O) = algebraMap E E' (algebraMap O E (a : O)) :=
        IsScalarTower.algebraMap_apply O E E' _
      have h3 : algebraMap E E' (algebraMap O E (a : O)) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap E E').injective).2 ha0
      rw [he, map_div₀, hs1, h2]
      field_simp
    have hint : IsIntegral O e := by
      have : IsIntegral O (g e) := by
        have h4 : g e = (s' : E') := hge
        rw [h4]; exact s'.property
      exact (isIntegral_algHom_iff g hg).1 this
    rw [Submodule.mem_bot]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨e, hint⟩, ?_⟩
    exact Subtype.ext hge
  have : Module.Flat O (integralClosure O E' ⧸ LinearMap.range f) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 htor
  have : Module.Free O (integralClosure O E' ⧸ LinearMap.range f) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id
    (Submodule.mkQ_surjective _)
  let h : integralClosure O E' →ₗ[O] integralClosure O E' := LinearMap.id - σ ∘ₗ π
  have hrange : LinearMap.range f = LinearMap.range h := by
    ext y
    constructor
    · intro hy
      refine ⟨y, ?_⟩
      have : π y = 0 := (Submodule.Quotient.mk_eq_zero _).2 hy
      simp [h, this]
    · rintro ⟨x, rfl⟩
      have : π (h x) = 0 := by
        have := LinearMap.congr_fun hσ (π x)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        simp [h, this]
      exact (Submodule.Quotient.mk_eq_zero _).1 this
  have : Module.Finite O (LinearMap.range h) := Module.Finite.range h
  exact Module.Finite.equiv ((LinearEquiv.ofInjective f hfinj).trans (LinearEquiv.ofEq _ _ hrange)).symm

end Subextension

section RankOneData

/-- `x ≡ y` modulo `(p)ⁿ • ⊤` iff `pⁿ ∣ x - y`. -/
lemma smodEq_span_pow_iff {R : Type*} [CommRing R] (p x y : R) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {p} ^ n • ⊤ : Submodule R R)] ↔ p ^ n ∣ x - y := by
  have key : (Ideal.span {p} ^ n • (⊤ : Submodule R R)) = (Ideal.span {p} ^ n : Ideal R) := by
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
  rw [SModEq.sub_mem, key, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

variable {N : Type*} [Field N]

/-- Concrete (field-level) form of `IsRankOneComplete O` used by all later arguments:
a nonzero `ϖ ∈ O` with `ϖ⁻¹ ∉ O`, `O` of dimension `≤ 1`, Hausdorff and complete for `(ϖ)`. -/
structure RankOneData (O : ValuationSubring N) (ϖ : N) : Prop where
  ne_zero : ϖ ≠ 0
  mem : ϖ ∈ O
  inv_notMem : ϖ⁻¹ ∉ O
  dim : Ring.KrullDimLE 1 O
  hausdorff : ∀ r ∈ O, (∀ n : ℕ, ∃ s ∈ O, r = ϖ ^ n * s) → r = 0
  precomplete : ∀ f : ℕ → N, (∀ n, f n ∈ O) → (∀ m n : ℕ, m ≤ n → ∃ s ∈ O, f n - f m = ϖ ^ m * s) →
    ∃ l ∈ O, ∀ n : ℕ, ∃ s ∈ O, l - f n = ϖ ^ n * s

theorem exists_rankOneData {O : ValuationSubring N} (h : IsRankOneComplete O) :
    ∃ ϖ : N, RankOneData O ϖ := by
  obtain ⟨hdim, ϖ, h0, hϖ, hcomp⟩ := h
  refine ⟨(ϖ : N), ?_⟩
  have hcomp' := hcomp
  refine ⟨?_, ϖ.property, ?_, hdim, ?_, ?_⟩
  · exact fun h => h0 (Subtype.ext h)
  · intro hinv
    have : IsUnit ϖ := by
      refine isUnit_iff_exists_inv.2 ⟨⟨(ϖ : N)⁻¹, hinv⟩, Subtype.ext ?_⟩
      have : (ϖ : N) ≠ 0 := fun h => h0 (Subtype.ext h)
      simp [this]
    exact (IsLocalRing.mem_maximalIdeal _).1 hϖ this
  · intro r hr hrn
    have := hcomp.toIsHausdorff.haus ⟨r, hr⟩ (fun n => by
      rw [smodEq_span_pow_iff, sub_zero]
      obtain ⟨s, hs, hrs⟩ := hrn n
      exact ⟨⟨s, hs⟩, Subtype.ext (by simpa using hrs)⟩)
    exact congrArg Subtype.val this
  · intro f hf hfm
    have hP := hcomp.toIsPrecomplete.prec (f := fun n => (⟨f n, hf n⟩ : O)) (fun {m n} hmn => by
      rw [smodEq_span_pow_iff]
      obtain ⟨s, hs, e⟩ := hfm m n hmn
      refine ⟨⟨-s, neg_mem hs⟩, Subtype.ext ?_⟩
      push_cast
      linear_combination -e)
    obtain ⟨L, hL⟩ := hP
    refine ⟨(L : N), L.property, fun n => ?_⟩
    have := (smodEq_span_pow_iff _ _ _ _).1 (hL n)
    obtain ⟨t, ht⟩ := this
    refine ⟨-(t : N), neg_mem t.property, ?_⟩
    have := congrArg Subtype.val ht
    push_cast at this
    linear_combination -this

namespace RankOneData

variable {O : ValuationSubring N} {ϖ : N}

/-- In a rank-one `O`, a nonunit `t` has a power divisible by any nonzero `z ∈ O`. -/
theorem exists_pow_eq_mul (D : RankOneData O ϖ) {t z : N} (ht : t ∈ O)
    (htn : t ∈ O.nonunits) (hz : z ∈ O) (hz0 : z ≠ 0) :
    ∃ n : ℕ, ∃ s ∈ O, t ^ n = z * s := by
  have := D.dim
  have hc : (⟨t, ht⟩ : O) ∈ IsLocalRing.maximalIdeal O := (O.coe_mem_nonunits_iff).1 htn
  obtain ⟨n, hn⟩ := exists_pow_mem_span_of_mem_maximalIdeal (R := O) (ϖ := ⟨z, hz⟩)
    (fun h => hz0 (congrArg Subtype.val h)) hc
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨n, s, s.property, ?_⟩
  have := congrArg Subtype.val hs
  push_cast at this
  rw [← this]; ring

/-- Archimedean property: if `ϖᵏ cᵐ ∈ O` for all `m` then `c ∈ O`. -/
theorem mem_of_forall_pow_mem (D : RankOneData O ϖ) {c : N} (hc : c ≠ 0) {k : ℕ}
    (h : ∀ m : ℕ, ϖ ^ k * c ^ m ∈ O) : c ∈ O := by
  by_contra hcO
  have htn : c⁻¹ ∈ O.nonunits := (O.inv_mem_nonunits_iff).2 (Or.inr hcO)
  have htO : c⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (le_of_lt htn)
  obtain ⟨n, s, hs, hns⟩ := D.exists_pow_eq_mul htO htn (O.pow_mem D.mem k)
    (pow_ne_zero _ D.ne_zero)
  have hr := h (n + 1)
  apply hcO
  have : c = (ϖ ^ k * c ^ (n + 1)) * s := by
    calc c = c ^ (n + 1) * c⁻¹ ^ n := by rw [pow_succ, inv_pow]; field_simp
      _ = c ^ (n + 1) * (ϖ ^ k * s) := by rw [hns]
      _ = _ := by ring
  rw [this]
  exact O.mul_mem _ _ hr hs

/-- A proper overring `V ≠ O` of a rank-one valuation ring contains `ϖ⁻¹`. -/
theorem inv_mem_of_ne (D : RankOneData O ϖ) {V : ValuationSubring N} (hle : O ≤ V) (hne : V ≠ O) :
    ϖ⁻¹ ∈ V := by
  obtain ⟨x, hxV, hxO⟩ : ∃ x ∈ V, x ∉ O := by
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm (fun x hx => hcon x hx) hle)
  have hx0 : x ≠ 0 := fun h => hxO (h ▸ O.zero_mem)
  have htn : x⁻¹ ∈ O.nonunits := (O.inv_mem_nonunits_iff).2 (Or.inr hxO)
  have htO : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (le_of_lt htn)
  obtain ⟨n, s, hs, hns⟩ := D.exists_pow_eq_mul htO htn D.mem D.ne_zero
  have h1 : ϖ * s = (x ^ n)⁻¹ := by rw [← hns, inv_pow]
  have h2 : ϖ * (s * x ^ n) = 1 := by
    rw [← mul_assoc, h1]; exact inv_mul_cancel₀ (pow_ne_zero _ hx0)
  have : ϖ⁻¹ = s * x ^ n := inv_eq_of_mul_eq_one_right h2
  rw [this]
  exact V.mul_mem _ _ (hle hs) (V.pow_mem hxV n)

/-- If an overring `V ⊇ O` contains `ϖ⁻¹` then `V = ⊤` (`O` has rank one). -/
theorem mem_of_inv_mem (D : RankOneData O ϖ) {V : ValuationSubring N} (hle : O ≤ V)
    (h : ϖ⁻¹ ∈ V) (y : N) : y ∈ V := by
  by_cases hy : y ∈ O
  · exact hle hy
  have hy0 : y ≠ 0 := fun h => hy (h ▸ O.zero_mem)
  have htn : y⁻¹ ∈ O.nonunits := (O.inv_mem_nonunits_iff).2 (Or.inr hy)
  have htO : y⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (le_of_lt htn)
  have hϖn : ϖ ∈ O.nonunits := by
    rw [O.mem_nonunits_iff_or]; exact Or.inr D.inv_notMem
  obtain ⟨m, s, hs, hms⟩ := D.exists_pow_eq_mul D.mem hϖn htO (inv_ne_zero hy0)
  have : y = ϖ⁻¹ ^ m * s := by
    have hϖ0 := D.ne_zero
    have h1 : s = ϖ ^ m * y := by rw [hms]; field_simp
    rw [h1, inv_pow]
    field_simp
  rw [this]
  exact V.mul_mem _ _ (V.pow_mem h m) (hle hs)

section Existence

variable {E : Type*} [Field E] [Algebra N E]

/-- **Existence of an extension** of `O` to `E`, via Chevalley. -/
theorem exists_valuationSubring_comap_eq (D : RankOneData O ϖ) :
    ∃ W : ValuationSubring E, W.comap (algebraMap N E) = O := by
  let f : O →+* E := (algebraMap N E).comp (algebraMap O N)
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨W, ?_⟩
  by_contra hne
  have hle : O ≤ W.comap (algebraMap N E) := fun x hx => hW ⟨x, hx⟩
  have hinv := D.inv_mem_of_ne hle hne
  have hinvW : algebraMap N E ϖ⁻¹ ∈ W := hinv
  have hu : IsUnit ((f.codRestrict W.toSubring hW) ⟨ϖ, D.mem⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap N E ϖ⁻¹, hinvW⟩, Subtype.ext ?_⟩
    simp [f, D.ne_zero]
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit _ hu)
  apply D.inv_notMem
  have hb' := congrArg Subtype.val hb
  push_cast at hb'
  have h2 : (b : N) = ϖ⁻¹ := by
    have := D.ne_zero
    field_simp
    linear_combination hb'
  rw [← h2]; exact b.property

end Existence

end RankOneData

section Over

variable {O : ValuationSubring N} {ϖ : N}

variable {E : Type*} [Field E] [Algebra N E] (W : ValuationSubring E)

theorem algebraMap_mem_iff {O : ValuationSubring N} (hW : W.comap (algebraMap N E) = O) {t : N} :
    algebraMap N E t ∈ W ↔ t ∈ O := by
  rw [← ValuationSubring.mem_comap, hW]

theorem inv_mem_of_isUnit {v : W} (hv : IsUnit v) : ((v : E))⁻¹ ∈ W := by
  obtain ⟨u, hu⟩ := hv.exists_right_inv
  have h : ((v : E))⁻¹ = (u : E) := by
    have hv0 : (v : E) ≠ 0 := fun h => hv.ne_zero (Subtype.ext h)
    have e := congrArg (fun w : W => (w : E)) hu
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at e
    field_simp
    exact e.symm
  rw [h]; exact u.property

/-- `⋂ ϖⁿ W = 0` for a valuation subring `W` of `E` over a rank-one complete `O`. -/
theorem hausdorff_of_comap [Algebra.IsAlgebraic N E] (D : RankOneData O ϖ)
    (hW : W.comap (algebraMap N E) = O) {x : E}
    (h : ∀ n : ℕ, ∃ y ∈ W, x = algebraMap N E ϖ ^ n * y) : x = 0 := by
  by_contra hx0
  obtain ⟨k, hk, c, hc, v, hv, hxk⟩ := exists_pow_eq_mul_unit (N := N) W hx0
  have hvinv := inv_mem_of_isUnit W hv
  have hv0 : (v : E) ≠ 0 := fun h => hv.ne_zero (Subtype.ext h)
  have hϖW : algebraMap N E ϖ ∈ W := (algebraMap_mem_iff W hW).2 D.mem
  have hϖ0 : algebraMap N E ϖ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap N E).injective).2 D.ne_zero
  have hcO : ∀ n : ℕ, ∃ s ∈ O, c = ϖ ^ n * s := by
    intro n
    obtain ⟨y, hy, hxy⟩ := h n
    refine ⟨c / ϖ ^ n, ?_, by field_simp [D.ne_zero]⟩
    rw [← algebraMap_mem_iff W hW, map_div₀, map_pow]
    have hAc : algebraMap N E c = x ^ k * ((v : E))⁻¹ := by
      rw [hxk]; field_simp
    have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk
    have : algebraMap N E c / algebraMap N E ϖ ^ n =
        algebraMap N E ϖ ^ (n * k - n) * (y ^ k * ((v : E))⁻¹) := by
      rw [hAc, hxy, mul_pow, ← pow_mul]
      have : n * k = n + (n * k - n) := by omega
      conv_lhs => rw [this, pow_add]
      field_simp
    rw [this]
    exact W.mul_mem _ _ (W.pow_mem hϖW _) (W.mul_mem _ _ (W.pow_mem hy _) hvinv)
  have hc0 : c = 0 := by
    obtain ⟨s0, hs0, e0⟩ := hcO 0
    refine D.hausdorff c (by simpa [e0] using hs0) hcO
  exact hc hc0

/-- **Completeness of coordinates.**  If the `e j` (`j ∈ s`) lie in `W` and have `ϖᵏ`-bounded
coordinates (`hbdd`), then a sequence of coordinate vectors `d n` which is `ϖ`-adically Cauchy for
`W` converges: coordinatewise limits exist because `O` is complete. -/
theorem exists_limit_coeffs (D : RankOneData O ϖ) (hW : W.comap (algebraMap N E) = O)
    {ι : Type*} (s : Finset ι) (e : ι → E) (he : ∀ j, e j ∈ W) (k : ℕ)
    (hbdd : ∀ c : ι → N, ∑ j ∈ s, c j • e j ∈ W → ∀ j ∈ s, ϖ ^ k * c j ∈ O)
    (d : ℕ → ι → N)
    (hd : ∀ m n : ℕ, m ≤ n → ∃ y ∈ W, ∑ j ∈ s, (d n j - d m j) • e j = algebraMap N E ϖ ^ m * y) :
    ∃ δ : ι → N, ∀ n : ℕ, ∃ y ∈ W, algebraMap N E ϖ ^ k * ∑ j ∈ s, (δ j - d n j) • e j =
      algebraMap N E ϖ ^ n * y := by
  classical
  have hϖ0 : ϖ ≠ 0 := D.ne_zero
  have hϖ0' : algebraMap N E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hϖ0
  have hdiff : ∀ m n : ℕ, m ≤ n → ∀ j ∈ s, ∃ r ∈ O, ϖ ^ k * (d n j - d m j) = ϖ ^ m * r := by
    intro m n hmn j hj
    obtain ⟨y, hy, hsum⟩ := hd m n hmn
    have hsum' : ∑ i ∈ s, (ϖ⁻¹ ^ m * (d n i - d m i)) • e i = y := by
      have : ∑ i ∈ s, (ϖ⁻¹ ^ m * (d n i - d m i)) • e i =
          ϖ⁻¹ ^ m • ∑ i ∈ s, (d n i - d m i) • e i := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
      rw [this, hsum, Algebra.smul_def, map_pow, map_inv₀, inv_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hϖ0'), one_mul]
    have := hbdd _ (hsum' ▸ hy) j hj
    refine ⟨_, this, ?_⟩
    have h1 : ϖ ^ m * ϖ⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hϖ0, one_pow]
    linear_combination (-(ϖ ^ k * (d n j - d m j))) * h1
  have hex : ∀ j, ∃ α : N, j ∈ s → (α ∈ O ∧ ∀ n : ℕ, ∃ t ∈ O,
      α - ϖ ^ k * (d n j - d 0 j) = ϖ ^ n * t) := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨l, hl, hl'⟩ := D.precomplete (fun n => ϖ ^ k * (d n j - d 0 j))
        (fun n => by
          obtain ⟨r, hr, e⟩ := hdiff 0 n (Nat.zero_le n) j hj
          simpa [e] using hr)
        (fun m n hmn => by
          obtain ⟨r, hr, e⟩ := hdiff m n hmn j hj
          exact ⟨r, hr, by linear_combination e⟩)
      exact ⟨l, fun _ => ⟨hl, hl'⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose α hα using hex
  refine ⟨fun j => d 0 j + ϖ⁻¹ ^ k * α j, fun n => ?_⟩
  have ht : ∀ j ∈ s, ∃ t ∈ O, ϖ ^ k * ((d 0 j + ϖ⁻¹ ^ k * α j) - d n j) = ϖ ^ n * t := by
    intro j hj
    obtain ⟨t, htO, e⟩ := (hα j hj).2 n
    refine ⟨t, htO, ?_⟩
    have : ϖ ^ k * ϖ⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hϖ0, one_pow]
    linear_combination e + α j * this
  choose! t htO htE using ht
  refine ⟨∑ j ∈ s, algebraMap N E (t j) * e j, ?_, ?_⟩
  · refine Subring.sum_mem W.toSubring fun j hj => W.mul_mem _ _ ?_ (he j)
    exact (algebraMap_mem_iff W hW).2 (htO j hj)
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, ← mul_assoc, ← map_pow, ← map_mul, htE j hj, map_mul, map_pow, mul_assoc]

theorem RankOneData.pow_mul_mem_of_le (D : RankOneData O ϖ) {k K : ℕ} (hkK : k ≤ K) {c : N}
    (h : ϖ ^ k * c ∈ O) : ϖ ^ K * c ∈ O := by
  have : ϖ ^ K * c = ϖ ^ (K - k) * (ϖ ^ k * c) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [this]
  exact O.mul_mem _ _ (O.pow_mem D.mem _) h

/-- **Bounded coordinates.**  If `e : ι → E` is `N`-linearly independent with values in a valuation
subring `W` of `E` over `O` (rank-one complete), then coordinates of elements of `W` with respect to
`e` have bounded denominators: `ϖᵏ cⱼ ∈ O` whenever `Σ cⱼ eⱼ ∈ W`.  (Proof as for equivalence of
norms over a complete field: distance from `eᵢ` to the span of the others is positive, by
completeness of `O` and induction on the number of vectors.) -/
theorem exists_bound_coeffs [Algebra.IsAlgebraic N E] (D : RankOneData O ϖ)
    (hW : W.comap (algebraMap N E) = O) {ι : Type*} (e : ι → E)
    (he : ∀ j, e j ∈ W) (hli : LinearIndependent N e) (s : Finset ι) :
    ∃ k : ℕ, ∀ c : ι → N, ∑ j ∈ s, c j • e j ∈ W → ∀ j ∈ s, ϖ ^ k * c j ∈ O := by
  classical
  have hϖ0 : ϖ ≠ 0 := D.ne_zero
  have hϖ0' : algebraMap N E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hϖ0
  have hϖW : algebraMap N E ϖ ∈ W := (algebraMap_mem_iff W hW).2 D.mem
  induction s using Finset.strongInduction with
  | H s ih =>
  have h1 : ∀ i ∈ s, ∃ k : ℕ, ∀ c : ι → N, ∑ j ∈ s.erase i, c j • e j ∈ W →
      ∀ j ∈ s.erase i, ϖ ^ k * c j ∈ O := fun i hi => ih _ (Finset.erase_ssubset hi)
  choose! kk hkk using h1
  set K := ∑ i ∈ s, kk i with hKdef
  have hK : ∀ i ∈ s, kk i ≤ K := fun i hi =>
    Finset.single_le_sum (f := kk) (fun _ _ => Nat.zero_le _) hi
  have claim : ∀ i ∈ s, ∃ L : ℕ, ∀ (d : ι → N) (y : E), y ∈ W →
      e i - ∑ j ∈ s.erase i, d j • e j ≠ algebraMap N E ϖ ^ L * y := by
    intro i hi
    by_contra hcon
    push Not at hcon
    choose d y hy hdy using hcon
    have hd : ∀ m n : ℕ, m ≤ n → ∃ y' ∈ W, ∑ j ∈ s.erase i, (d n j - d m j) • e j =
        algebraMap N E ϖ ^ m * y' := by
      intro m n hmn
      refine ⟨y m - algebraMap N E ϖ ^ (n - m) * y n,
        W.sub_mem (hy m) (W.mul_mem _ _ (W.pow_mem hϖW _) (hy n)), ?_⟩
      have e1 : ∑ j ∈ s.erase i, (d n j - d m j) • e j =
          ∑ j ∈ s.erase i, d n j • e j - ∑ j ∈ s.erase i, d m j • e j := by
        simp only [sub_smul, Finset.sum_sub_distrib]
      have e2 : ∑ j ∈ s.erase i, d n j • e j = e i - algebraMap N E ϖ ^ n * y n := by
        rw [← hdy n]; ring
      have e3 : ∑ j ∈ s.erase i, d m j • e j = e i - algebraMap N E ϖ ^ m * y m := by
        rw [← hdy m]; ring
      have e4 : algebraMap N E ϖ ^ n = algebraMap N E ϖ ^ m * algebraMap N E ϖ ^ (n - m) := by
        rw [← pow_add]; congr 1; omega
      rw [e1, e2, e3, e4]; ring
    obtain ⟨δ, hδ⟩ := exists_limit_coeffs W D hW (s.erase i) e he K
      (fun c hc j hj => D.pow_mul_mem_of_le (hK i hi) (hkk i hi c hc j hj)) d hd
    set z := e i - ∑ j ∈ s.erase i, δ j • e j with hz
    have hzn : ∀ n : ℕ, ∃ y' ∈ W, algebraMap N E ϖ ^ K * z = algebraMap N E ϖ ^ n * y' := by
      intro n
      obtain ⟨y', hy', hδn⟩ := hδ n
      refine ⟨algebraMap N E ϖ ^ K * y n - y',
        W.sub_mem (W.mul_mem _ _ (W.pow_mem hϖW _) (hy n)) hy', ?_⟩
      have e1 : z = (e i - ∑ j ∈ s.erase i, d n j • e j) - ∑ j ∈ s.erase i, (δ j - d n j) • e j := by
        rw [hz]; simp only [sub_smul, Finset.sum_sub_distrib]; ring
      rw [e1, mul_sub, hdy n, hδn]; ring
    have hz0 : algebraMap N E ϖ ^ K * z = 0 := by
      exact hausdorff_of_comap W D hW hzn
    have hz00 : z = 0 := by
      rcases mul_eq_zero.1 hz0 with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 hϖ0'
      · exact h
    -- contradiction with linear independence
    have hrel : ∑ j ∈ s, (Function.update (fun j => -δ j) i (1 : N)) j • e j = 0 := by
      rw [← Finset.add_sum_erase s _ hi]
      have : ∑ j ∈ s.erase i, (Function.update (fun j => -δ j) i (1 : N)) j • e j =
          ∑ j ∈ s.erase i, (-δ j) • e j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this, Function.update_self, one_smul]
      have : ∑ j ∈ s.erase i, (-δ j) • e j = -∑ j ∈ s.erase i, δ j • e j := by
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [this]
      rw [hz] at hz00
      linear_combination hz00
    have := linearIndependent_iff'.1 hli s _ hrel i hi
    simp at this
  choose! L hL using claim
  set Ls := ∑ i ∈ s, L i with hLs
  have hL' : ∀ i ∈ s, ∀ (d : ι → N) (y : E), y ∈ W →
      e i - ∑ j ∈ s.erase i, d j • e j ≠ algebraMap N E ϖ ^ Ls * y := by
    intro i hi d y hy heq
    have hle : L i ≤ Ls := Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) hi
    refine hL i hi d (algebraMap N E ϖ ^ (Ls - L i) * y)
      (W.mul_mem _ _ (W.pow_mem hϖW _) hy) ?_
    rw [heq, ← mul_assoc, ← pow_add]; congr 2; omega
  refine ⟨Ls, fun c hx i hi => ?_⟩
  by_contra hno
  have hci : c i ≠ 0 := by
    rintro h; rw [h, mul_zero] at hno; exact hno O.zero_mem
  have hinv : (ϖ ^ Ls * c i)⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hno
  apply hL' i hi (fun j => -(c j / c i)) (algebraMap N E (ϖ ^ Ls * c i)⁻¹ * ∑ j ∈ s, c j • e j)
    (W.mul_mem _ _ ((algebraMap_mem_iff W hW).2 hinv) hx)
  have hAci : algebraMap N E (c i) ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 hci
  have hs : ∑ j ∈ s, c j • e j = c i • e i + ∑ j ∈ s.erase i, c j • e j :=
    (Finset.add_sum_erase s _ hi).symm
  have e1 : algebraMap N E ϖ ^ Ls * algebraMap N E (ϖ ^ Ls * c i)⁻¹ = (algebraMap N E (c i))⁻¹ := by
    rw [← map_pow, ← map_mul, ← map_inv₀]
    congr 1
    field_simp
  rw [hs, ← mul_assoc, e1, mul_add, Finset.mul_sum]
  have e2 : (algebraMap N E (c i))⁻¹ * (c i • e i) = e i := by
    rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hAci, one_mul]
  rw [e2]
  have e3 : ∑ j ∈ s.erase i, (-(c j / c i)) • e j =
      -∑ j ∈ s.erase i, (algebraMap N E (c i))⁻¹ * (c j • e j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_smul, Algebra.smul_def, Algebra.smul_def, map_div₀]
    field_simp
  simp only [e3]
  ring

/-- Elements integral over a subring `R ⊆ W` lie in the valuation subring `W`. -/
theorem mem_of_isIntegral_of_algebraMap_mem {R : Type*} [CommRing R] [Algebra R E]
    (hR : ∀ r : R, algebraMap R E r ∈ W) {x : E} (hx : IsIntegral R x) : x ∈ W := by
  let φ : R →+* W := (algebraMap R E).codRestrict W.toSubring hR
  let : Algebra R W := φ.toAlgebra
  have : IsScalarTower R W E := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  have h1 : IsIntegral W x := hx.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := E)).1 h1
  rw [← hy]; exact y.property

variable (O) in
/-- A basis of `E/N` consisting of elements integral over `O`. -/
theorem exists_basis_integral [FiniteDimensional N E] [Algebra O E] [IsScalarTower O N E] :
    ∃ B : Module.Basis (Fin (Module.finrank N E)) N E, ∀ i, IsIntegral O (B i) := by
  let b := Module.finBasis N E
  have h : ∀ i, ∃ y : O, y ≠ 0 ∧ IsIntegral O (y • b i) := fun i => by
    have : IsAlgebraic O (b i) :=
      (IsFractionRing.isAlgebraic_iff O N E).2 (Algebra.IsAlgebraic.isAlgebraic _)
    exact IsAlgebraic.exists_integral_multiple this
  choose y hy0 hyint using h
  have hy : ∀ i, algebraMap O N (y i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective O N)).2 (hy0 i)
  refine ⟨b.unitsSMul (fun i => Units.mk0 _ (hy i)), fun i => ?_⟩
  rw [Module.Basis.unitsSMul_apply]
  have : (Units.mk0 (algebraMap O N (y i)) (hy i)) • b i = y i • b i := by
    rw [Units.smul_def, Units.val_mk0]; exact algebraMap_smul N (y i) (b i)
  rw [this]; exact hyint i

/-- **Uniqueness of the extension.**  Over a rank-one complete `O`, two valuation subrings of a
finite extension `E/N` lying over `O` coincide. -/
theorem RankOneData.le_of_comap_eq [FiniteDimensional N E] (D : RankOneData O ϖ) (W₁ W₂ : ValuationSubring E)
    (h₁ : W₁.comap (algebraMap N E) = O) (h₂ : W₂.comap (algebraMap N E) = O) : W₂ ≤ W₁ := by
  classical
  let : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨B, hB⟩ := exists_basis_integral O (N := N) (E := E)
  have hBW : ∀ (W : ValuationSubring E), W.comap (algebraMap N E) = O → ∀ i, B i ∈ W := by
    intro W hW i
    refine mem_of_isIntegral_of_algebraMap_mem W (R := O) (fun r => ?_) (hB i)
    exact (algebraMap_mem_iff W hW).2 r.property
  obtain ⟨k, hk⟩ := exists_bound_coeffs W₂ D h₂ B (hBW W₂ h₂) B.linearIndependent Finset.univ
  have hϖ0' : algebraMap N E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 D.ne_zero
  have hϖW₁ : algebraMap N E ϖ ∈ W₁ := (algebraMap_mem_iff W₁ h₁).2 D.mem
  -- every `x ∈ W₂` has `ϖᵏ x ∈ W₁`
  have hmain : ∀ x ∈ W₂, algebraMap N E ϖ ^ k * x ∈ W₁ := by
    intro x hx
    have hx' : ∑ i, B.repr x i • B i = x := B.sum_repr x
    have hc := hk (fun i => B.repr x i) (by rw [hx']; exact hx)
    rw [← hx', Finset.mul_sum]
    refine Subring.sum_mem W₁.toSubring fun i _ => ?_
    have := hc i (Finset.mem_univ i)
    rw [Algebra.smul_def, ← mul_assoc, ← map_pow, ← map_mul]
    exact W₁.mul_mem _ _ ((algebraMap_mem_iff W₁ h₁).2 this) (hBW W₁ h₁ i)
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact W₁.zero_mem
  obtain ⟨j, hj, c, hc, v, hv, hxj⟩ := exists_pow_eq_mul_unit (N := N) W₁ hx0
  have hvinv := inv_mem_of_isUnit W₁ hv
  have hcO : c ∈ O := by
    refine D.mem_of_forall_pow_mem hc (k := k) fun m => ?_
    have h1 : algebraMap N E ϖ ^ k * x ^ (j * m) ∈ W₁ := hmain _ (W₂.pow_mem hx _)
    have h2 : algebraMap N E ϖ ^ k * x ^ (j * m) =
        algebraMap N E (ϖ ^ k * c ^ m) * (v : E) ^ m := by
      rw [pow_mul, hxj, mul_pow, map_mul, map_pow, map_pow]; ring
    rw [h2] at h1
    have h3 : algebraMap N E (ϖ ^ k * c ^ m) =
        algebraMap N E (ϖ ^ k * c ^ m) * (v : E) ^ m * (((v : E))⁻¹) ^ m := by
      have hv0 : (v : E) ≠ 0 := fun h => hv.ne_zero (Subtype.ext h)
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hv0, one_pow, mul_one]
    rw [← algebraMap_mem_iff W₁ h₁, h3]
    exact W₁.mul_mem _ _ h1 (W₁.pow_mem hvinv _)
  have hxjW : x ^ j ∈ W₁ := by
    rw [hxj]; exact W₁.mul_mem _ _ ((algebraMap_mem_iff W₁ h₁).2 hcO) v.property
  exact mem_of_pow_mem_valuationSubring hj hxjW

/-- **The valuation subring over `O` is the integral closure.** -/
theorem RankOneData.isIntegral_of_mem [FiniteDimensional N E] (D : RankOneData O ϖ) (W : ValuationSubring E)
    (hW : W.comap (algebraMap N E) = O) [Algebra O E] [IsScalarTower O N E] {x : E} (hx : x ∈ W) :
    IsIntegral O x := by
  by_contra hxint
  have hxR : x ∉ (integralClosure O E).toSubring := hxint
  have : IsIntegrallyClosedIn (integralClosure O E).toSubring E := inferInstance
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have hle : O ≤ V.comap (algebraMap N E) := fun t ht => by
    have : IsIntegral O (algebraMap O E ⟨t, ht⟩) := isIntegral_algebraMap
    have h2 : algebraMap O E ⟨t, ht⟩ ∈ (integralClosure O E).toSubring := this
    have := hRV h2
    rwa [IsScalarTower.algebraMap_apply O N E] at this
  by_cases hV : V.comap (algebraMap N E) = O
  · exact hxV (D.le_of_comap_eq V W hV hW hx)
  · have hinv := D.inv_mem_of_ne hle hV
    have hall : ∀ y : N, algebraMap N E y ∈ V := fun y => D.mem_of_inv_mem hle hinv y
    exact hxV (mem_of_isIntegral_of_algebraMap_mem V (R := N) hall
      (Algebra.IsIntegral.isIntegral x))

/-- There is a basis of `E/N` lying in every valuation subring of `E` over `O`. -/
theorem exists_basis_mem_of_comap [FiniteDimensional N E] :
    ∃ B : Module.Basis (Fin (Module.finrank N E)) N E,
      ∀ W : ValuationSubring E, W.comap (algebraMap N E) = O → ∀ i, B i ∈ W := by
  let : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O N E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨B, hB⟩ := exists_basis_integral O (N := N) (E := E)
  refine ⟨B, fun W hW i => ?_⟩
  refine mem_of_isIntegral_of_algebraMap_mem W (R := O) (fun r => ?_) (hB i)
  exact (algebraMap_mem_iff W hW).2 r.property

/-- A valuation subring of a finite extension over a rank-one complete `O` has Krull dimension
`≤ 1`. -/
theorem RankOneData.krullDimLE_one_of_comap [FiniteDimensional N E] (D : RankOneData O ϖ)
    (W : ValuationSubring E) (hW : W.comap (algebraMap N E) = O) : Ring.KrullDimLE 1 W := by
  have := D.dim
  let φ : O →+* W := ((algebraMap N E).comp (algebraMap O N)).codRestrict W.toSubring
    (fun r => (algebraMap_mem_iff W hW).2 r.property)
  have hφ : ∀ r : O, ((φ r : W) : E) = algebraMap N E (r : N) := fun r => rfl
  refine Ring.KrullDimLE.mk₁' fun I hI0 hI => ?_
  have hmax_le : IsLocalRing.maximalIdeal O ≤ I.comap φ := by
    obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    have hyE : (y : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
    obtain ⟨k, hk, c, hc, v, hv, hyk⟩ := exists_pow_eq_mul_unit (N := N) W hyE
    have hcO : c ∈ O := by
      have : algebraMap N E c = (y : E) ^ k * ((v : E))⁻¹ := by
        have hv0 : (v : E) ≠ 0 := fun h => hv.ne_zero (Subtype.ext h)
        rw [hyk]; field_simp
      rw [← algebraMap_mem_iff W hW, this]
      exact W.mul_mem _ _ (W.pow_mem y.property _) (inv_mem_of_isUnit W hv)
    have hcI : φ ⟨c, hcO⟩ ∈ I := by
      obtain ⟨u, hu⟩ := hv.exists_right_inv
      have : φ ⟨c, hcO⟩ = y ^ k * u := by
        apply Subtype.ext
        rw [hφ]
        have e := congrArg (fun w : W => (w : E)) hu
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at e
        push_cast
        have h4 : (y : E) ^ k * (u : E) = algebraMap N E c * ((v : E) * (u : E)) := by
          rw [hyk]; ring
        rw [h4, e, mul_one]
      rw [this]
      exact I.mul_mem_right _ (I.pow_mem_of_mem hyI k hk)
    have hP : (I.comap φ).IsPrime := Ideal.comap_isPrime φ I
    have hP0 : I.comap φ ≠ ⊥ := by
      intro h
      have : (⟨c, hcO⟩ : O) ∈ I.comap φ := hcI
      rw [h, Ideal.mem_bot] at this
      exact hc (congrArg Subtype.val this)
    have := hP.isMaximal_of_ne_bot hP0
    rw [IsLocalRing.eq_maximalIdeal this]
  have hle : IsLocalRing.maximalIdeal W ≤ I := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]; exact I.zero_mem
    have hzE : (z : E) ≠ 0 := fun h => hz0 (Subtype.ext h)
    obtain ⟨j, hj, c, hc, v, hv, hzj⟩ := exists_pow_eq_mul_unit (N := N) W hzE
    have hcW : algebraMap N E c = (z : E) ^ j * ((v : E))⁻¹ := by
      have hv0 : (v : E) ≠ 0 := fun h => hv.ne_zero (Subtype.ext h)
      rw [hzj]; field_simp
    have hcO : c ∈ O := by
      rw [← algebraMap_mem_iff W hW, hcW]
      exact W.mul_mem _ _ (W.pow_mem z.property _) (inv_mem_of_isUnit W hv)
    have hcm : (⟨c, hcO⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : IsUnit (φ ⟨c, hcO⟩) := hu.map φ
      have h2 : φ ⟨c, hcO⟩ ∈ IsLocalRing.maximalIdeal W := by
        obtain ⟨u, hu⟩ := hv.exists_right_inv
        have e := congrArg (fun w : W => (w : E)) hu
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at e
        have : φ ⟨c, hcO⟩ = z ^ j * u := by
          apply Subtype.ext
          rw [hφ]
          push_cast
          have h4 : (z : E) ^ j * (u : E) = algebraMap N E c * ((v : E) * (u : E)) := by
            rw [hzj]; ring
          rw [h4, e, mul_one]
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hz _ hj)
      exact (IsLocalRing.mem_maximalIdeal _).1 h2 h1
    have hcI : φ ⟨c, hcO⟩ ∈ I := hmax_le hcm
    have : z ^ j ∈ I := by
      have h3 : z ^ j = φ ⟨c, hcO⟩ * v := by
        apply Subtype.ext
        change (z : E) ^ j = ((φ ⟨c, hcO⟩ : W) : E) * (v : E)
        rw [hφ, hzj]
      rw [h3]; exact I.mul_mem_right _ hcI
    exact hI.mem_of_pow_mem j this
  have : I = IsLocalRing.maximalIdeal W :=
    le_antisymm (IsLocalRing.le_maximalIdeal hI.ne_top) hle
  rw [this]
  exact IsLocalRing.maximalIdeal.isMaximal W

/-- **Completeness of the extension.**  A valuation subring `W` of a finite extension `E/N` lying
over a rank-one complete `O` is again rank-one complete (for the same uniformizer `ϖ`). -/
theorem RankOneData.isRankOneComplete_of_comap [FiniteDimensional N E] (D : RankOneData O ϖ)
    (W : ValuationSubring E) (hW : W.comap (algebraMap N E) = O) : IsRankOneComplete W := by
  classical
  have hϖ0' : algebraMap N E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap N E).injective).2 D.ne_zero
  have hϖW : algebraMap N E ϖ ∈ W := (algebraMap_mem_iff W hW).2 D.mem
  set ϖ' : W := ⟨algebraMap N E ϖ, hϖW⟩ with hϖ'
  have hϖ'pow : ∀ n : ℕ, ((ϖ' ^ n : W) : E) = algebraMap N E ϖ ^ n := fun n => rfl
  refine ⟨D.krullDimLE_one_of_comap W hW, ϖ', ?_, ?_, ?_⟩
  · intro h; exact hϖ0' (congrArg Subtype.val h)
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply D.inv_notMem
    have := inv_mem_of_isUnit W hu
    have h2 : algebraMap N E ϖ⁻¹ ∈ W := by rwa [map_inv₀]
    exact (algebraMap_mem_iff W hW).1 h2
  · obtain ⟨B, hBmem⟩ := exists_basis_mem_of_comap (O := O) (N := N) (E := E)
    have hBW : ∀ i, B i ∈ W := fun i => hBmem W hW i
    obtain ⟨k, hk⟩ := exists_bound_coeffs W D hW B hBW B.linearIndependent Finset.univ
    refine
      { toIsHausdorff := ⟨fun x hx => ?_⟩
        toIsPrecomplete := ⟨fun f hf => ?_⟩ }
    · have h := fun n => (smodEq_span_pow_iff ϖ' x 0 n).1 (hx n)
      refine Subtype.ext (hausdorff_of_comap W D hW fun n => ?_)
      obtain ⟨y, hy⟩ := h n
      refine ⟨y, y.property, ?_⟩
      rw [sub_zero] at hy
      have := congrArg Subtype.val hy
      rw [this]; rfl
    · have hf' : ∀ m n : ℕ, m ≤ n → ∃ g : W, f m - f n = ϖ' ^ m * g := fun m n hmn =>
        (smodEq_span_pow_iff ϖ' _ _ m).1 (hf hmn)
      obtain ⟨δ, hδ⟩ := exists_limit_coeffs W D hW Finset.univ B hBW k hk
        (fun n j => B.repr (f n : E) j) (fun m n hmn => by
          obtain ⟨g, hg⟩ := hf' m n hmn
          refine ⟨-(g : E), (-g).property, ?_⟩
          have e1 : ∑ j, (B.repr (f n : E) j - B.repr (f m : E) j) • B j = (f n : E) - f m := by
            simp only [sub_smul, Finset.sum_sub_distrib, B.sum_repr]
          have e2 := congrArg Subtype.val hg
          rw [e1]
          push_cast at e2 ⊢
          linear_combination -e2)
      set Lq : E := ∑ j, δ j • B j with hLq
      have hLn : ∀ n : ℕ, ∃ y ∈ W, Lq - (f n : E) = algebraMap N E ϖ ^ n * y := by
        intro n
        obtain ⟨y, hy, hyE⟩ := hδ (n + k)
        have e1 : ∑ j, (δ j - B.repr (f (n + k) : E) j) • B j = Lq - (f (n + k) : E) := by
          simp only [sub_smul, Finset.sum_sub_distrib, B.sum_repr, hLq]
        rw [e1, pow_add] at hyE
        have hyE' : Lq - (f (n + k) : E) = algebraMap N E ϖ ^ n * y := by
          apply mul_left_cancel₀ (pow_ne_zero k hϖ0')
          linear_combination hyE
        obtain ⟨g, hg⟩ := hf' n (n + k) (by omega)
        have e2 := congrArg Subtype.val hg
        push_cast at e2
        refine ⟨y - g, W.sub_mem hy g.property, ?_⟩
        linear_combination hyE' - e2
      have hLW : Lq ∈ W := by
        obtain ⟨y, hy, hyE⟩ := hLn 0
        have : Lq = (f 0 : E) + y := by rw [pow_zero, one_mul] at hyE; linear_combination hyE
        rw [this]; exact W.add_mem _ _ (f 0).property hy
      refine ⟨⟨Lq, hLW⟩, fun n => (smodEq_span_pow_iff ϖ' _ _ n).2 ?_⟩
      obtain ⟨y, hy, hyE⟩ := hLn n
      refine ⟨-⟨y, hy⟩, Subtype.ext ?_⟩
      push_cast
      linear_combination -hyE

end Over

end RankOneData

section Towers

variable {R W E' : Type*} [CommRing R] [CommRing W] [Field E'] [Algebra R W] [Algebra W E']
  [Algebra R E'] [IsScalarTower R W E']

/-- Finiteness of integral closures in a tower: if `W` is finite and integral over `R` and the
integral closure of `W` in `E'` is `W`-finite, then the integral closure of `R` in `E'` is
`R`-finite. -/
theorem module_finite_integralClosure_trans [Module.Finite R W] [Algebra.IsIntegral R W]
    (h : Module.Finite W (integralClosure W E')) : Module.Finite R (integralClosure R E') := by
  have : Module.Finite R (integralClosure W E') := Module.Finite.trans W _
  let f : integralClosure W E' →ₗ[R] integralClosure R E' :=
    { toFun := fun x => ⟨x, isIntegral_trans (R := R) (A := W) (x : E') x.property⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        apply Subtype.ext
        simp }
  refine Module.Finite.of_surjective f fun y => ?_
  exact ⟨⟨y, y.property.tower_top⟩, Subtype.ext rfl⟩

end Towers

section Towers2

variable {R E : Type*} [CommRing R] [Field E] [Algebra R E] (W : ValuationSubring E)
  [Algebra R W] [IsScalarTower R W E]

/-- If `W` is exactly the set of elements of `E` integral over `R`, and the integral closure is
`R`-finite, then `W` is `R`-finite. -/
theorem module_finite_of_mem_iff_isIntegral (hW : ∀ x : E, x ∈ W ↔ IsIntegral R x)
    [Module.Finite R (integralClosure R E)] : Module.Finite R W := by
  let f : integralClosure R E →ₗ[R] W :=
    { toFun := fun x => ⟨x, (hW x).2 x.property⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        apply Subtype.ext
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R W E] }
  exact Module.Finite.of_surjective f fun y => ⟨⟨y, (hW y).1 y.property⟩, Subtype.ext rfl⟩

theorem isIntegral_of_mem_iff (hW : ∀ x : E, x ∈ W ↔ IsIntegral R x) : Algebra.IsIntegral R W :=
  ⟨fun w => (isIntegral_algHom_iff (IsScalarTower.toAlgHom R W E) Subtype.val_injective).1
    ((hW w).1 w.property)⟩

end Towers2

section Exports

variable {N : Type u} [Field N] (O : ValuationSubring N)

/-- `O` has **divisible value group**: every nonzero `x` is a unit times an `n`-th power. -/
def HasDivisibleValueGroup : Prop :=
  ∀ x : N, x ≠ 0 → ∀ n : ℕ, 0 < n → ∃ y : N, y ≠ 0 ∧ x / y ^ n ∈ O ∧ y ^ n / x ∈ O

/-- **Hensel's lemma** for complete rank-one valuation rings.  Proof: `(O, ϖO)` is a
henselian pair (`IsAdicComplete.henselianRing`); an approximate simple root modulo `𝔪` is first
improved by Newton iteration to a root modulo `ϖ` (possible since `𝔪/ϖO` is nil: rank one), and
then lifted by the henselian pair. -/
theorem henselianLocalRing_of_isRankOneComplete (h : IsRankOneComplete O) :
    HenselianLocalRing O := by
  obtain ⟨hdim, ϖ, h0, hϖ, hcomp⟩ := h
  have := hdim
  have := hcomp
  exact henselianLocalRing_of_nil h0 hϖ

/-- The valuation subring over `O` is the integral closure: `x ∈ W ↔ x` integral over `O`. -/
theorem RankOneData.mem_iff_isIntegral {ϖ : N} (D : RankOneData O ϖ) {E : Type*} [Field E]
    [Algebra N E] [FiniteDimensional N E] (W : ValuationSubring E)
    (hW : W.comap (algebraMap N E) = O) [Algebra O E] [IsScalarTower O N E] {x : E} :
    x ∈ W ↔ IsIntegral O x :=
  ⟨D.isIntegral_of_mem W hW, mem_of_isIntegral_of_algebraMap_mem W (R := O)
    (fun r => by rw [IsScalarTower.algebraMap_apply O N E r]; exact (algebraMap_mem_iff W hW).2 r.property)⟩

/-- **Unique extension.** For a finite extension `E/N`, there is a unique valuation subring
`W` of `E` lying over `O`, and it is complete of rank one.  (Consequently `W` is the integral
closure of `O` in `E`, see `RankOneData.mem_iff_isIntegral`.)  Proof: existence by Chevalley;
uniqueness and completeness by the "equivalence of norms" argument (`exists_bound_coeffs`,
`exists_limit_coeffs`) using completeness of `O` and the core lemma `exists_pow_eq_mul_unit`. -/
theorem exists_unique_extension (h : IsRankOneComplete O) (E : Type u) [Field E] [Algebra N E]
    [FiniteDimensional N E] :
    ∃ W : ValuationSubring E, W.comap (algebraMap N E) = O ∧ IsRankOneComplete W ∧
      ∀ W' : ValuationSubring E, W'.comap (algebraMap N E) = O → W' = W := by
  obtain ⟨ϖ, D⟩ := exists_rankOneData h
  obtain ⟨W, hW⟩ := D.exists_valuationSubring_comap_eq (E := E)
  exact ⟨W, hW, D.isRankOneComplete_of_comap W hW, fun W' hW' =>
    le_antisymm (D.le_of_comap_eq W W' hW hW') (D.le_of_comap_eq W' W hW' hW)⟩

/-- **Towers.** If `E/N` is defectless and `E'/E` is defectless for the extension `W` of
`O` to `E`, then `E'/N` is defectless (completeness makes `W` the integral closure of `O`). -/
theorem isDefectless_of_tower (hO : IsRankOneComplete O) (E E' : Type u) [Field E] [Field E']
    [Algebra N E] [Algebra E E'] [Algebra N E'] [IsScalarTower N E E'] [FiniteDimensional N E]
    (W : ValuationSubring E)
    (hW : W.comap (algebraMap N E) = O) (h₁ : IsDefectless O E) (h₂ : IsDefectless W E') :
    IsDefectless O E' := by
  obtain ⟨ϖ, D⟩ := exists_rankOneData hO
  let aOE : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  let aOE' : Algebra O E' := ((algebraMap N E').comp (algebraMap O N)).toAlgebra
  let aWE' : Algebra W E' := ((algebraMap E E').comp (algebraMap W E)).toAlgebra
  have : IsScalarTower O N E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let aOW : Algebra O W := (((algebraMap N E).comp (algebraMap O N)).codRestrict W.toSubring
    (fun r => (algebraMap_mem_iff W hW).2 r.property)).toAlgebra
  have : IsScalarTower O W E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O W E' := IsScalarTower.of_algebraMap_eq fun r =>
    IsScalarTower.algebraMap_apply N E E' (r : N)
  have hWiff : ∀ x : E, x ∈ W ↔ IsIntegral O x := fun x => D.mem_iff_isIntegral O W hW
  have h₁' : Module.Finite O (integralClosure O E) := h₁
  have h₂' : Module.Finite W (integralClosure W E') := h₂
  have : Module.Finite O W := module_finite_of_mem_iff_isIntegral W hWiff
  have : Algebra.IsIntegral O W := isIntegral_of_mem_iff W hWiff
  exact module_finite_integralClosure_trans (R := O) (W := W) (E' := E') h₂'

/-- **Subextensions.** If `E'/N` is finite and defectless and `E ⊆ E'`, then `E/N` is
defectless (the integral closure in `E` is a pure, hence direct-summand, submodule of a finite
free module over the valuation ring `O`). -/
theorem isDefectless_of_le (E E' : Type u) [Field E] [Field E'] [Algebra N E] [Algebra E E']
    [Algebra N E'] [IsScalarTower N E E'] [FiniteDimensional N E'] (h : IsDefectless O E') :
    IsDefectless O E := by
  let aOE : Algebra O E := ((algebraMap N E).comp (algebraMap O N)).toAlgebra
  let aOE' : Algebra O E' := ((algebraMap N E').comp (algebraMap O N)).toAlgebra
  have : IsScalarTower O E E' := IsScalarTower.of_algebraMap_eq fun r =>
    IsScalarTower.algebraMap_apply N E E' (r : N)
  have hinj : Function.Injective (algebraMap O E) :=
    (algebraMap N E).injective.comp Subtype.val_injective
  have h' : Module.Finite O (integralClosure O E') := h
  exact module_finite_integralClosure_of_subfield (E := E) (E' := E') hinj

/-- **`e = 1` over a divisible value group.** If `O` has divisible value group and `W` is a
valuation subring of a finite extension `E` lying over `O`, then every nonzero element of `E` is
a `W`-unit times an element of `N` (`Γ_W/Γ_O` is torsion, `Γ_O` divisible). -/
theorem exists_eq_mul_unit_of_divisible (hdiv : HasDivisibleValueGroup O) (E : Type u) [Field E]
    [Algebra N E] [FiniteDimensional N E] (W : ValuationSubring E)
    (hW : W.comap (algebraMap N E) = O) (x : E) (hx : x ≠ 0) :
    ∃ c : N, c ≠ 0 ∧ x / algebraMap N E c ∈ W ∧ algebraMap N E c / x ∈ W :=
  exists_eq_mul_unit_aux O hdiv W hW x hx

end Exports

end DartLean
