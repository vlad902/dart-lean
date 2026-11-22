module

public import Mathlib.RingTheory.Unramified.LocalRing
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.FrobeniusBasis
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.Defs
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Fields of representatives (Kuhlmann 2010, Lemma 4.10)

`K` algebraically closed of characteristic `p`, `N` inertially generated over `K`
(`IsInertiallyGenerated K N O`).  We construct (residue-free) a **lifting of the residue field**:

* a subfield `k ⊆ K` (`k ≤ (algebraMap K N).fieldRange`), algebraically closed, trivially valued,
  mapping onto the residue field of `K` (`exists_coeffField`: Zorn on trivially valued subfields
  of `K`);
* an intermediate field `L = k(x, y)` of `N/k`, trivially valued, mapping onto the residue field
  of `N` (`x` the Gauss element, `y` a Hensel lift of a primitive element of the separable residue
  extension of the unramified `N/N₀`), which is a function field of one variable over `k`;
* such that `K[L]` is dense in `N` (Kuhlmann 2010 Lemma 4.9, via `denseSubfield`).

All of this is packaged in `ReprData` and `exists_reprData`.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section CoeffField

variable {N : Type u} [Field N] (O : ValuationSubring N)

/-- Polynomials with coefficients in a subfield `k ⊆ O`, evaluated at an element of `O`,
lie in `O`. -/
theorem aeval_mem_of_subfield {k : Subfield N} (hk : ∀ z ∈ k, z ∈ O) {c : N} (hc : c ∈ O)
    (r : k[X]) : aeval c r ∈ O := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem O.toSubring fun i _ => ?_
  rw [Algebra.smul_def]
  exact O.mul_mem _ _ (hk _ (r.coeff i).property) (O.pow_mem hc _)

theorem valuation_eq_one_of_mem_subfield {k : Subfield N} (hk : ∀ z ∈ k, z ∈ O) {z : N}
    (hz : z ∈ k) (hz0 : z ≠ 0) : O.valuation z = 1 :=
  valuation_eq_one_of_isAlgebraic_of_subfield O hk (isAlgebraic_algebraMap (⟨z, hz⟩ : k)) hz0

variable (K : Type u) [Field K] [IsAlgClosed K] [Algebra K N]

/-- **Coefficient field** (field of representatives of the residue field of `K` inside `K`):
a maximal trivially valued subfield of `K` is algebraically closed and maps onto the residue
field of `K`. -/
theorem exists_coeffField (p : ℕ) [Fact p.Prime] [CharP N p] :
    ∃ k : Subfield N, k ≤ (algebraMap K N).fieldRange ∧ (∀ z ∈ k, z ∈ O) ∧ IsAlgClosed k ∧
      ∀ c : K, O.valuation (algebraMap K N c) ≤ 1 →
        ∃ d ∈ k, O.valuation (algebraMap K N c - d) < 1 := by
  classical
  set S : Set (Subfield N) := {k | k ≤ (algebraMap K N).fieldRange ∧ ∀ z ∈ k, z ∈ O} with hS
  have hbot : (⊥ : Subfield N) ∈ S := by
    refine ⟨bot_le, fun z hz => ?_⟩
    have : z ∈ (ZMod.castHom (dvd_refl p) N).fieldRange :=
      (bot_le : (⊥ : Subfield N) ≤ (ZMod.castHom (dvd_refl p) N).fieldRange) hz
    obtain ⟨i, rfl⟩ := this
    rw [← ZMod.natCast_zmod_val i, map_natCast]
    exact _root_.natCast_mem O.toSubring _
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => ⟨sSup c,
    ⟨sSup_le fun k hk => (hcS hk).1, fun z hz => by
      obtain ⟨k, hk, hzk⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).1 hz
      exact (hcS hk).2 z hzk⟩, fun k hk => le_sSup hk⟩) ⊥ hbot
  have hmR : m ≤ (algebraMap K N).fieldRange := hm.1.1
  have hmO : ∀ z ∈ m, z ∈ O := hm.1.2
  -- maximality: an element whose adjunction stays trivially valued lies in `m`
  have hext : ∀ r : K, (∀ z ∈ IntermediateField.adjoin m {algebraMap K N r}, z ∈ O) →
      algebraMap K N r ∈ m := by
    intro r hr
    set T := (IntermediateField.adjoin m {algebraMap K N r}).toSubfield
    have hTS : T ∈ S := by
      refine ⟨fun z hz => ?_, hr⟩
      have hle : IntermediateField.adjoin m {algebraMap K N r} ≤
          (algebraMap K N).fieldRange.toIntermediateField (fun c => hmR c.property) := by
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨r, rfl⟩
      exact hle hz
    have hmT : m ≤ T := fun z hz =>
      (IntermediateField.adjoin m {algebraMap K N r}).algebraMap_mem (⟨z, hz⟩ : m)
    exact hm.2 hTS hmT (IntermediateField.subset_adjoin m _ rfl)
  -- the section `m → K`
  let e := (algebraMap K N).rangeRestrictFieldEquiv
  let ψ : m →+* K := e.symm.toRingHom.comp (Subfield.inclusion hmR)
  have hψ : ∀ c : m, algebraMap K N (ψ c) = c := by
    intro c
    have := congrArg Subtype.val (e.apply_symm_apply (Subfield.inclusion hmR c))
    exact this
  have hψ' : (algebraMap K N).comp ψ = algebraMap m N := RingHom.ext hψ
  -- `m` is algebraically closed
  have hac : IsAlgClosed m := by
    refine IsAlgClosed.of_exists_root _ fun f hfm hfi => ?_
    have hdeg : (f.map ψ).degree ≠ 0 := by
      rw [degree_map]
      exact fun h => hfi.not_isUnit (isUnit_iff_degree_eq_zero.2 h)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map ψ) hdeg
    have hroot : aeval (algebraMap K N r) f = 0 := by
      rw [aeval_def, ← hψ', ← hom_eval₂, ← eval_map, hr.eq_zero, map_zero]
    have hint : IsIntegral m (algebraMap K N r) := ⟨f, hfm, hroot⟩
    have hrm : algebraMap K N r ∈ m := by
      refine hext r fun z hz => ?_
      have := IntermediateField.adjoin.finiteDimensional hint
      have hzint : IsIntegral m z :=
        (Algebra.IsIntegral.isIntegral (R := m) (⟨z, hz⟩ :
          IntermediateField.adjoin m {algebraMap K N r})).map
          (IntermediateField.adjoin m {algebraMap K N r}).val
      exact mem_of_isIntegral_of_subfield O hmO hzint
    refine ⟨⟨_, hrm⟩, (algebraMap m N).injective ?_⟩
    rw [map_zero, ← hroot, ← coe_aeval_eq_eval]
    exact (aeval_algebraMap_apply N (⟨_, hrm⟩ : m) f).symm
  refine ⟨m, hmR, hmO, hac, fun c hc => ?_⟩
  by_contra hcon
  push Not at hcon
  have hcO : algebraMap K N c ∈ O := (O.valuation_le_one_iff _).1 hc
  have hunit : ∀ d ∈ m, O.valuation (algebraMap K N c - d) = 1 := fun d hd =>
    le_antisymm ((O.valuation_le_one_iff _).2 (O.sub_mem hcO (hmO d hd))) (hcon d hd)
  have hcm : algebraMap K N c ∈ m := by
    refine hext c fun z hz => ?_
    rw [IntermediateField.mem_adjoin_simple_iff] at hz
    obtain ⟨r, s, rfl⟩ := hz
    by_cases hs : s = 0
    · simp [hs]
    have hsv : O.valuation (aeval (algebraMap K N c) s) = 1 := by
      have hsplit := (IsAlgClosed.splits s).eq_prod_roots
      rw [hsplit, map_mul, aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
        map_multiset_prod, Multiset.map_map]
      have hl : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hs
      change O.valuation (s.leadingCoeff : N) * _ = 1
      rw [valuation_eq_one_of_mem_subfield O hmO (s.leadingCoeff).property
        (by simpa using hl), one_mul]
      refine Multiset.prod_eq_one fun w hw => ?_
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hw
      simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
      exact hunit _ a.property
    rw [← O.valuation_le_one_iff, map_div₀, hsv, div_one, O.valuation_le_one_iff]
    exact aeval_mem_of_subfield O hmO hcO r
  exact absurd (hcon _ hcm) (by simp)

end CoeffField

section GaussField

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- The Gauss property in valuation form: `v (f x) = maxⱼ v (fⱼ)`. -/
theorem IsGaussElement.valuation_aeval {x : N} (hx : IsGaussElement K O x) {f : K[X]}
    (hf : f ≠ 0) : ∃ i, f.coeff i ≠ 0 ∧
      (∀ j, O.valuation (algebraMap K N (f.coeff j)) ≤ O.valuation (algebraMap K N (f.coeff i))) ∧
      O.valuation (aeval x f) = O.valuation (algebraMap K N (f.coeff i)) := by
  obtain ⟨hne, i, hi, hj, h1, h2⟩ := hx.2 f hf
  have hci : algebraMap K N (f.coeff i) ≠ 0 := (_root_.map_ne_zero _).2 hi
  have hpos : 0 < O.valuation (algebraMap K N (f.coeff i)) :=
    pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hci)
  have hposf : 0 < O.valuation (aeval x f) := pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hne)
  refine ⟨i, hi, fun j => ?_, ?_⟩
  · have := (O.valuation_le_one_iff _).2 (hj j)
    rwa [map_div₀, map_div₀, div_le_one₀ hpos] at this
  · have h1' := (O.valuation_le_one_iff _).2 h1
    have h2' := (O.valuation_le_one_iff _).2 h2
    rw [map_div₀, div_le_one₀ hpos] at h1'
    rw [map_div₀, div_le_one₀ hposf] at h2'
    exact le_antisymm h1' h2'

variable (K) in
/-- The section `k → K` of `algebraMap K N` on a subfield `k` of its range. -/
noncomputable def subfieldSection {k : Subfield N} (hk : k ≤ (algebraMap K N).fieldRange) :
    k →+* K :=
  ((algebraMap K N).rangeRestrictFieldEquiv).symm.toRingHom.comp (Subfield.inclusion hk)

theorem algebraMap_subfieldSection {k : Subfield N} (hk : k ≤ (algebraMap K N).fieldRange)
    (c : k) : algebraMap K N (subfieldSection K hk c) = c :=
  congrArg Subtype.val
    (((algebraMap K N).rangeRestrictFieldEquiv).apply_symm_apply (Subfield.inclusion hk c))

variable {k : Subfield N} (hkR : k ≤ (algebraMap K N).fieldRange) (hkO : ∀ z ∈ k, z ∈ O)
  {x : N} (hx : IsGaussElement K O x)
include hkR hkO hx

/-- Nonzero polynomials over the coefficient field have unit values at the Gauss element. -/
theorem valuation_aeval_eq_one {r : k[X]} (hr : r ≠ 0) : O.valuation (aeval x r) = 1 := by
  have hψ : (algebraMap K N).comp (subfieldSection K hkR) = algebraMap k N :=
    RingHom.ext (algebraMap_subfieldSection hkR)
  have hf : r.map (subfieldSection K hkR) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (subfieldSection K hkR).injective).2 hr
  obtain ⟨i, hi, -, hv⟩ := hx.valuation_aeval hf
  have heq : aeval x (r.map (subfieldSection K hkR)) = aeval x r := by
    rw [aeval_def, eval₂_map, hψ, ← aeval_def]
  rw [heq] at hv
  rw [hv, coeff_map, algebraMap_subfieldSection]
  rw [coeff_map] at hi
  refine valuation_eq_one_of_mem_subfield O hkO (r.coeff i).property fun h => hi ?_
  rw [show r.coeff i = 0 from Subtype.ext h, map_zero]

/-- `k(x)` is trivially valued. -/
theorem valuation_eq_one_of_mem_adjoin {z : N} (hz : z ∈ IntermediateField.adjoin k {x})
    (hz0 : z ≠ 0) : O.valuation z = 1 := by
  rw [IntermediateField.mem_adjoin_simple_iff] at hz
  obtain ⟨r, s, rfl⟩ := hz
  have hr : r ≠ 0 := by rintro rfl; simp at hz0
  have hs : s ≠ 0 := by rintro rfl; simp at hz0
  rw [map_div₀, valuation_aeval_eq_one hkR hkO hx hr, valuation_aeval_eq_one hkR hkO hx hs,
    div_one]

theorem mem_of_mem_adjoin {z : N} (hz : z ∈ IntermediateField.adjoin k {x}) : z ∈ O := by
  by_cases hz0 : z = 0
  · rw [hz0]; exact O.zero_mem
  · exact (O.valuation_le_one_iff z).1 (valuation_eq_one_of_mem_adjoin hkR hkO hx hz hz0).le

omit hkR hkO in
/-- Residues of `K(x)` come from `k(x)`, given that residues of `K` come from `k`. -/
theorem exists_mem_adjoin_sub_lt
    (hlift : ∀ c : K, O.valuation (algebraMap K N c) ≤ 1 →
      ∃ d ∈ k, O.valuation (algebraMap K N c - d) < 1)
    {w₀ : N} (hw₀ : w₀ ∈ IntermediateField.adjoin K {x}) (hw₀v : O.valuation w₀ ≤ 1) :
    ∃ w ∈ IntermediateField.adjoin k {x}, O.valuation (w₀ - w) < 1 := by
  classical
  rw [IntermediateField.mem_adjoin_simple_iff] at hw₀
  obtain ⟨f, g, rfl⟩ := hw₀
  by_cases hf0 : aeval x f = 0
  · exact ⟨0, IntermediateField.zero_mem _, by simp [hf0]⟩
  by_cases hg0 : aeval x g = 0
  · exact ⟨0, IntermediateField.zero_mem _, by simp [hg0]⟩
  have hf : f ≠ 0 := by rintro rfl; simp at hf0
  have hg : g ≠ 0 := by rintro rfl; simp at hg0
  have hxO : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).2 hx.1
  obtain ⟨i, hi, hgmax, hgv⟩ := hx.valuation_aeval hg
  obtain ⟨j, -, hfmax, hfv⟩ := hx.valuation_aeval hf
  set gi := algebraMap K N (g.coeff i) with hgi
  have hgi0 : gi ≠ 0 := (_root_.map_ne_zero _).2 hi
  have hvgi : 0 < O.valuation gi := pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hgi0)
  have hfg : O.valuation (aeval x f) ≤ O.valuation gi := by
    rw [map_div₀, hgv, div_le_one₀ hvgi] at hw₀v
    exact hw₀v
  -- normalized coefficients and their lifts to `k`
  have hfa : ∀ l, O.valuation (algebraMap K N (f.coeff l / g.coeff i)) ≤ 1 := fun l => by
    rw [map_div₀, map_div₀, ← hgi, div_le_one₀ hvgi]; exact (hfmax l).trans (hfv ▸ hfg)
  have hgb : ∀ l, O.valuation (algebraMap K N (g.coeff l / g.coeff i)) ≤ 1 := fun l => by
    rw [map_div₀, map_div₀, ← hgi, div_le_one₀ hvgi]; exact hgmax l
  choose da hdak hdav using fun l => hlift _ (hfa l)
  choose db hdbk hdbv using fun l => hlift _ (hgb l)
  set P := ∑ l ∈ Finset.range (f.natDegree + 1), da l * x ^ l with hP
  set Q := ∑ l ∈ Finset.range (g.natDegree + 1), db l * x ^ l with hQ
  set F := IntermediateField.adjoin k {x}
  have hxF : x ∈ F := IntermediateField.subset_adjoin k {x} rfl
  have hPF : P ∈ F := F.sum_mem fun l _ =>
    F.mul_mem (F.algebraMap_mem (⟨da l, hdak l⟩ : k)) (pow_mem hxF l)
  have hQF : Q ∈ F := F.sum_mem fun l _ =>
    F.mul_mem (F.algebraMap_mem (⟨db l, hdbk l⟩ : k)) (pow_mem hxF l)
  set A := aeval x f / gi with hA
  set G := aeval x g / gi with hG
  have hAsum : A = ∑ l ∈ Finset.range (f.natDegree + 1),
      algebraMap K N (f.coeff l / g.coeff i) * x ^ l := by
    rw [hA, aeval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_div₀]; ring
  have hGsum : G = ∑ l ∈ Finset.range (g.natDegree + 1),
      algebraMap K N (g.coeff l / g.coeff i) * x ^ l := by
    rw [hG, aeval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_div₀]; ring
  have hα : O.valuation (A - P) < 1 := by
    rw [hAsum, hP, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
    rw [← sub_mul, map_mul]
    calc _ ≤ O.valuation (algebraMap K N (f.coeff l / g.coeff i) - da l) * 1 :=
          mul_le_mul_right (by rw [map_pow]; exact pow_le_one₀ zero_le hxO) _
      _ < 1 := by rw [mul_one]; exact hdav l
  have hβ : O.valuation (G - Q) < 1 := by
    rw [hGsum, hQ, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
    rw [← sub_mul, map_mul]
    calc _ ≤ O.valuation (algebraMap K N (g.coeff l / g.coeff i) - db l) * 1 :=
          mul_le_mul_right (by rw [map_pow]; exact pow_le_one₀ zero_le hxO) _
      _ < 1 := by rw [mul_one]; exact hdbv l
  have hGv : O.valuation G = 1 := by
    rw [hG, map_div₀, hgv, div_self ((_root_.map_ne_zero _).2 hgi0)]
  have hAv : O.valuation A ≤ 1 := by
    rw [hA, map_div₀, div_le_one₀ hvgi]; exact hfg
  have hQv : O.valuation Q = 1 := by
    have : Q = G - (G - Q) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (hGv ▸ hβ), hGv]
  have hQ0 : Q ≠ 0 := by intro h; rw [h, map_zero] at hQv; exact zero_ne_one hQv
  have hG0 : G ≠ 0 := by intro h; rw [h, map_zero] at hGv; exact zero_ne_one hGv
  refine ⟨P / Q, F.div_mem hPF hQF, ?_⟩
  have hw : aeval x f / aeval x g = A / G := by
    rw [hA, hG]; field_simp
  have : A / G - P / Q = (-(A * (G - Q)) + (A - P) * G) / (G * Q) := by
    field_simp; ring
  rw [hw, this, map_div₀, map_mul, hGv, hQv, one_mul, div_one]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [Valuation.map_neg, map_mul]
    calc _ ≤ 1 * O.valuation (G - Q) := mul_le_mul_left hAv _
      _ < 1 := by rw [one_mul]; exact hβ
  · rw [map_mul, hGv, mul_one]; exact hα

end GaussField

section Generator

variable {K N : Type u} [Field K] [IsAlgClosed K] [Field N] [Algebra K N]
  {O : ValuationSubring N}

omit [IsAlgClosed K] in
/-- **Lifting a residue generator** (Kuhlmann 2010, proof of Lemma 4.10).  For `N`
inertially generated (`N/N₀` unramified, `K(x)` dense in `N₀`) and a coefficient field `k`, there
is `y ∈ O` integral over `k(x)` such that every residue class of `O` contains a polynomial in `y`
over `k(x)`, and `O` is spanned by the powers of `y` over `N₀ ∩ O`. -/
theorem exists_residue_generator (hN : IsInertiallyGenerated K N O) {k : Subfield N}
    (hkR : k ≤ (algebraMap K N).fieldRange) (hkO : ∀ z ∈ k, z ∈ O)
    (hklift : ∀ c : K, O.valuation (algebraMap K N c) ≤ 1 →
      ∃ d ∈ k, O.valuation (algebraMap K N c - d) < 1) :
    ∃ (x : N) (N₀ : IntermediateField K N), IsGaussElement K O x ∧ x ∈ N₀ ∧
      (∀ z ∈ N₀, ∀ ε : N, ε ≠ 0 →
        ∃ w ∈ IntermediateField.adjoin K {x}, O.valuation (z - w) ≤ O.valuation ε) ∧
      ∃ y : N, y ∈ O ∧ IsIntegral (IntermediateField.adjoin k {x}) y ∧
        (∀ z ∈ O, ∃ q : (IntermediateField.adjoin k {x})[X], O.valuation (z - aeval y q) < 1) ∧
        (∀ z ∈ O, ∃ (s : Finset ℕ) (c : ℕ → N), (∀ i, c i ∈ N₀) ∧ z = ∑ i ∈ s, c i * y ^ i) := by
  classical
  obtain ⟨x, N₀, hxN₀, hx, hdense, hcompl₀, hfin, hunr⟩ := hN.gen
  have hdense' : ∀ z ∈ N₀, ∀ ε : N, ε ≠ 0 →
      ∃ w ∈ IntermediateField.adjoin K {x}, O.valuation (z - w) ≤ O.valuation ε := by
    intro z hz ε hε
    obtain ⟨w, hw, hzw⟩ := hdense z hz ε hε
    refine ⟨w, hw, ?_⟩
    have := (O.valuation_le_one_iff _).2 hzw
    rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hε))] at this
  refine ⟨x, N₀, hx, hxN₀, hdense', ?_⟩
  have := hfin
  set O₀ := O.comap (algebraMap N₀ N) with hO₀
  obtain ⟨ϖ₀, D₀⟩ := exists_rankOneData hcompl₀
  obtain ⟨ϖ, D⟩ := exists_rankOneData hN.gauss.complete
  have hϖv : O.valuation ϖ < 1 := by
    have h1 := (O.valuation_le_one_iff ϖ).2 D.mem
    refine lt_of_le_of_ne h1 fun h => D.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  -- the algebra `O₀ → O`
  let φ : O₀ →+* O :=
    ((algebraMap N₀ N).comp (algebraMap O₀ N₀)).codRestrict O.toSubring (fun r => r.property)
  let : Algebra O₀ O := φ.toAlgebra
  have hOW : ∀ r : O₀, ((algebraMap O₀ O r : O) : N) = algebraMap N₀ N r := fun r => rfl
  have : IsLocalHom (algebraMap O₀ O) := isLocalHom_of_comap (O := O₀) (W := O) rfl hOW
  -- transfer of `IsUnramifiedOver` to `O`
  let aO₀N : Algebra O₀ N := ((algebraMap N₀ N).comp (algebraMap O₀ N₀)).toAlgebra
  have : IsScalarTower O₀ N₀ N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hmemI : ∀ z : N, z ∈ O ↔ IsIntegral O₀ z := fun z => D₀.mem_iff_isIntegral O₀ O rfl
  obtain ⟨hfinI, hetI⟩ := hunr
  let fI : integralClosure O₀ N →ₐ[O₀] O :=
    { toFun := fun z => ⟨z, (hmemI z).2 z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hfIbij : Function.Bijective fI :=
    ⟨fun a b h => Subtype.ext (congrArg (fun t : O => (t : N)) h),
      fun o => ⟨⟨o, (hmemI o).1 o.property⟩, rfl⟩⟩
  let eI := AlgEquiv.ofBijective fI hfIbij
  have : Algebra.Etale O₀ O := Algebra.Etale.of_equiv eI
  have : Module.Finite O₀ O := Module.Finite.equiv eI.toLinearEquiv
  have hmax : (maximalIdeal O₀).map (algebraMap O₀ O) = maximalIdeal O :=
    Algebra.FormallyUnramified.map_maximalIdeal
  -- the field `F = k(x)` and the isomorphism `F ≅ κ(O₀)`
  set F := IntermediateField.adjoin k {x} with hF
  have hFN₀ : ∀ z ∈ F, z ∈ N₀ := by
    intro z hz
    have hle : F ≤ (N₀.toSubfield).toIntermediateField (K := k) (fun c => by
      obtain ⟨a, ha⟩ := hkR c.property
      change (c : N) ∈ N₀
      rw [← ha]; exact N₀.algebraMap_mem a) := by
      rw [hF, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hxN₀
    exact hle hz
  have hFO : ∀ z ∈ F, z ∈ O := fun z hz => mem_of_mem_adjoin hkR hkO hx hz
  let ιF₀ : F →+* O₀ :=
    { toFun := fun z => ⟨⟨z.val, hFN₀ z.val z.property⟩, hFO z.val z.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hιF₀ : ∀ z : F, (((ιF₀ z : O₀) : N₀) : N) = z := fun _ => rfl
  have hval₀ : ∀ t : O₀, O₀.valuation (t : N₀) < 1 ↔ O.valuation ((t : N₀) : N) < 1 :=
    fun t => (valuation_algebraMap_lt_one_iff (O := O₀) (W := O) rfl).symm
  let resF : F →+* ResidueField O₀ := (residue O₀).comp ιF₀
  have hresF : Function.Surjective resF := by
    intro yb
    obtain ⟨a, rfl⟩ := residue_surjective yb
    set z₀ : N := ((a : N₀) : N)
    have hz₀ : O.valuation z₀ ≤ 1 := (O.valuation_le_one_iff _).2 a.property
    obtain ⟨w₀, hw₀, hzw₀⟩ := hdense' z₀ (a : N₀).property ϖ D.ne_zero
    have hw₀v : O.valuation w₀ ≤ 1 := by
      have : w₀ = z₀ - (z₀ - w₀) := by ring
      rw [this]
      exact O.valuation.map_sub_le hz₀ (hzw₀.trans hϖv.le)
    obtain ⟨w, hwF, hww⟩ := exists_mem_adjoin_sub_lt hx hklift hw₀ hw₀v
    refine ⟨⟨w, hwF⟩, ?_⟩
    change residue O₀ (ιF₀ ⟨w, hwF⟩) = residue O₀ a
    refine (Ideal.Quotient.eq).2 ?_
    rw [O₀.valuation_lt_one_iff]
    refine (hval₀ _).2 ?_
    change O.valuation (w - z₀) < 1
    rw [← neg_sub, Valuation.map_neg]
    have : z₀ - w = (z₀ - w₀) + (w₀ - w) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hzw₀ hϖv) hww)
  let eF : F ≃+* ResidueField O₀ := RingEquiv.ofBijective resF ⟨resF.injective, hresF⟩
  have heF : ∀ z : F, eF z = residue O₀ (ιF₀ z) := fun _ => rfl
  -- compatibility of residues
  have hcompat : (residue O).comp (φ.comp ιF₀) =
      (algebraMap (ResidueField O₀) (ResidueField O)).comp eF.toRingHom := by
    ext z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, heF,
      IsLocalRing.ResidueField.algebraMap_residue]
    rfl
  -- primitive element of the separable residue extension and its Hensel lift
  obtain ⟨yb, hyb⟩ := Field.exists_primitive_element (ResidueField O₀) (ResidueField O)
  have hybint : IsIntegral (ResidueField O₀) yb := Algebra.IsIntegral.isIntegral yb
  set μ := minpoly (ResidueField O₀) yb with hμ
  have hsep : μ.Separable := Algebra.IsSeparable.isSeparable (ResidueField O₀) yb
  set μF : F[X] := μ.map eF.symm.toRingHom with hμF
  set μO : O[X] := μF.map (φ.comp ιF₀) with hμO
  have hμFm : μF.Monic := (minpoly.monic hybint).map _
  have hμOm : μO.Monic := hμFm.map _
  have hμOres : μO.map (residue O) = μ.map (algebraMap (ResidueField O₀) (ResidueField O)) := by
    rw [hμO, hμF, Polynomial.map_map, Polynomial.map_map, hcompat, RingHom.comp_assoc]
    congr 2
    ext z
    simp
  have hreseval : ∀ (P : O[X]) (a : O), residue O (P.eval a) = (P.map (residue O)).eval
      (residue O a) := fun P a => by rw [eval_map, eval₂_hom]
  obtain ⟨a₀, ha₀⟩ := residue_surjective yb
  have h₁ : μO.eval a₀ ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, hreseval, hμOres, ha₀, eval_map, ← aeval_def]
    exact minpoly.aeval _ _
  have h₂ : IsUnit (μO.derivative.eval a₀) := by
    rw [← residue_ne_zero_iff_isUnit, hreseval, ← derivative_map, hμOres, ha₀, derivative_map,
      eval_map, ← aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have := henselianLocalRing_of_isRankOneComplete O hN.gauss.complete
  obtain ⟨y₁, hy₁root, hy₁⟩ := HenselianLocalRing.is_henselian μO hμOm a₀ h₁ h₂
  have hy₁res : residue O y₁ = yb := by
    rw [← ha₀]; exact (Ideal.Quotient.eq).2 hy₁
  set y : N := (y₁ : N) with hy
  have hring : O.subtype.comp (φ.comp ιF₀) = algebraMap F N := RingHom.ext fun _ => rfl
  have hevalq : ∀ q : F[X], aeval y q = ((q.map (φ.comp ιF₀)).eval y₁).val := by
    intro q
    rw [eval_map]
    change _ = O.subtype _
    rw [hom_eval₂, hring, aeval_def]
    rfl
  -- residues of polynomial values
  have hresq : ∀ q : F[X], ∃ hq : aeval y q ∈ O,
      residue O ⟨aeval y q, hq⟩ = aeval yb (q.map eF.toRingHom) := by
    intro q
    have hval := hevalq q
    refine ⟨hval ▸ ((q.map (φ.comp ιF₀)).eval y₁).property, ?_⟩
    have : (⟨aeval y q, hval ▸ ((q.map (φ.comp ιF₀)).eval y₁).property⟩ : O) =
        (q.map (φ.comp ιF₀)).eval y₁ := Subtype.ext hval
    rw [this, hreseval, Polynomial.map_map, hcompat, hy₁res, ← Polynomial.map_map, eval_map,
      ← aeval_def]
  have hyint : IsIntegral F y := by
    refine ⟨μF, hμFm, ?_⟩
    rw [← aeval_def, hevalq, ← hμO, hy₁root.eq_zero]
    rfl
  -- every residue class contains a polynomial in `y` over `F`
  have hlift : ∀ z ∈ O, ∃ q : F[X], O.valuation (z - aeval y q) < 1 := by
    intro z hz
    have htop : residue O ⟨z, hz⟩ ∈ (IntermediateField.adjoin (ResidueField O₀) {yb}) := by
      rw [hyb]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hybint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at htop
    obtain ⟨q₀, hq₀⟩ := htop
    refine ⟨q₀.map eF.symm.toRingHom, ?_⟩
    obtain ⟨hq, hqres⟩ := hresq (q₀.map eF.symm.toRingHom)
    rw [Polynomial.map_map] at hqres
    have hid : eF.toRingHom.comp eF.symm.toRingHom = RingHom.id _ := by
      ext; simp
    rw [hid, Polynomial.map_id] at hqres
    have hzq : (⟨z, hz⟩ : O) - ⟨_, hq⟩ ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, map_sub, hqres]
      exact sub_eq_zero.2 hq₀.symm
    rw [O.valuation_lt_one_iff] at hzq
    exact hzq
  refine ⟨y, y₁.property, hyint, hlift, ?_⟩
  -- Nakayama: `O` is spanned by the powers of `y` over `O₀`
  have hspan : (⊤ : Submodule O₀ O) ≤ Submodule.span O₀ (Set.range fun i : ℕ => y₁ ^ i) := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal O₀)
      (Module.finite_def.1 inferInstance) (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge ?_
    intro z _
    obtain ⟨q, hq⟩ := hlift z z.property
    obtain ⟨hqO, -⟩ := hresq q
    have hmem1 : (⟨_, hqO⟩ : O) ∈ Submodule.span O₀ (Set.range fun i : ℕ => y₁ ^ i) := by
      have : (⟨_, hqO⟩ : O) = ∑ i ∈ Finset.range (q.natDegree + 1), ιF₀ (q.coeff i) • y₁ ^ i := by
        apply Subtype.ext
        change aeval y q = _
        rw [aeval_eq_sum_range]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmem2 : z - ⟨_, hqO⟩ ∈ maximalIdeal O := by
      rw [O.valuation_lt_one_iff]; exact hq
    have hmem2' : z - ⟨_, hqO⟩ ∈ (maximalIdeal O₀) • (⊤ : Submodule O₀ O) := by
      rw [Ideal.smul_top_eq_map, hmax]; exact hmem2
    have : z = ⟨_, hqO⟩ + (z - ⟨_, hqO⟩) := by ring
    rw [this]
    exact Submodule.add_mem_sup hmem1 hmem2'
  intro z hz
  have hzspan := hspan (Submodule.mem_top (x := (⟨z, hz⟩ : O)))
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hzspan
  refine ⟨c.support, fun i => (((c i : O₀) : N₀) : N), fun i => ((c i : O₀) : N₀).property, ?_⟩
  rw [show z = ((⟨z, hz⟩ : O) : N) from rfl, ← hc, Finsupp.sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  rfl

end Generator

section ReprData

/-- **Lifted residue field data** (Kuhlmann 2010, Lemmas 4.9 and 4.10, residue-free): a
trivially valued algebraically closed coefficient subfield `k ⊆ K`, a trivially valued function
field `L/k` of one variable inside `N` mapping onto the residue field of `N`, residues of `K`
coming from `k`, and `K[L]` dense in `N`. -/
structure ReprData (K : Type u) {N : Type u} [Field K] [Field N] [Algebra K N]
    (O : ValuationSubring N) (k : Subfield N) (L : IntermediateField k N) : Prop where
  le_range : k ≤ (algebraMap K N).fieldRange
  isAlgClosed : IsAlgClosed k
  mem : ∀ z ∈ L, z ∈ O
  eq_zero : ∀ z ∈ L, O.valuation z < 1 → z = 0
  lift : ∀ z ∈ O, ∃ ℓ ∈ L, O.valuation (z - ℓ) < 1
  liftK : ∀ c : K, O.valuation (algebraMap K N c) ≤ 1 →
    ∃ d ∈ k, O.valuation (algebraMap K N c - d) < 1
  dense : ∀ z ε : N, ε ≠ 0 →
    ∃ r ∈ Algebra.adjoin K (L : Set N), O.valuation (z - r) ≤ O.valuation ε
  funField : IsFunctionFieldOneVar k L

variable {K N : Type u} [Field K] [IsAlgClosed K] [Field N] [Algebra K N]
  {O : ValuationSubring N}

/-- **Kuhlmann 2010, Lemma 4.10** (residue-transcendental, equal characteristic, residue-free):
an inertially generated `N` admits lifted residue field data. -/
theorem exists_reprData (hN : IsInertiallyGenerated K N O) (p : ℕ) [Fact p.Prime] [CharP N p] :
    ∃ (k : Subfield N) (L : IntermediateField k N), ReprData K O k L := by
  classical
  obtain ⟨k, hkR, hkO, hkac, hklift⟩ := exists_coeffField O K p
  obtain ⟨x, N₀, hx, hxN₀, hdense', y, hyO, hyint, hlift, hspan⟩ :=
    exists_residue_generator hN hkR hkO hklift
  obtain ⟨ϖ, D⟩ := exists_rankOneData hN.gauss.complete
  have hϖv : O.valuation ϖ < 1 := by
    have h1 := (O.valuation_le_one_iff ϖ).2 D.mem
    refine lt_of_le_of_ne h1 fun h => D.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  set F := IntermediateField.adjoin k {x} with hF
  set L := IntermediateField.adjoin k {x, y} with hL
  have hFO : ∀ z ∈ F, z ∈ O := fun z hz => mem_of_mem_adjoin hkR hkO hx hz
  have hxL : x ∈ L := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hyL : y ∈ L := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hFL : ∀ z ∈ F, z ∈ L := fun z hz =>
    (IntermediateField.adjoin.mono k _ _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))) hz
  have hLalg : ∀ z ∈ L, IsAlgebraic F z := by
    intro z hz
    have hle : L ≤ (algebraicClosure F N).restrictScalars k := by
      rw [hL, IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · exact (mem_algebraicClosure_iff).2
          (isAlgebraic_algebraMap (⟨w, IntermediateField.mem_adjoin_simple_self k w⟩ : F))
      · rw [Set.mem_singleton_iff] at hw
        subst hw
        exact (mem_algebraicClosure_iff).2 hyint.isAlgebraic
    exact (mem_algebraicClosure_iff).1 (hle hz)
  have hLO : ∀ z ∈ L, z ∈ O := fun z hz =>
    mem_of_isIntegral_of_algebraMap_mem O (R := F) (fun r => hFO r r.property) (hLalg z hz).isIntegral
  have hLzero : ∀ z ∈ L, O.valuation z < 1 → z = 0 := by
    intro z hz hlt
    by_contra hz0
    have h1 : z⁻¹ ∈ O := mem_of_isIntegral_of_algebraMap_mem O (R := F) (fun r => hFO r r.property)
      (hLalg z hz).inv.isIntegral
    rw [← O.valuation_le_one_iff, map_inv₀] at h1
    have hpos : 0 < O.valuation z := pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hz0)
    exact absurd ((inv_le_one₀ hpos).1 h1) (not_le.2 hlt)
  have hLlift : ∀ z ∈ O, ∃ ℓ ∈ L, O.valuation (z - ℓ) < 1 := by
    intro z hz
    obtain ⟨q, hq⟩ := hlift z hz
    refine ⟨aeval y q, ?_, hq⟩
    rw [aeval_eq_sum_range]
    refine L.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact L.mul_mem (hFL _ (q.coeff i).property) (pow_mem hyL i)
  -- density (Kuhlmann 2010, Lemma 4.9)
  set T := (Algebra.adjoin K (L : Set N)).toSubring with hT
  have hLT : ∀ z ∈ L, z ∈ T := fun z hz => Algebra.subset_adjoin hz
  have hKT : ∀ c : K, algebraMap K N c ∈ T := fun c => (Algebra.adjoin K (L : Set N)).algebraMap_mem c
  have hval : ∀ r ∈ T, r ≠ 0 → ∃ c ∈ T, c ≠ 0 ∧ c⁻¹ ∈ T ∧ O.valuation (r * c⁻¹) = 1 := by
    intro r _ hr0
    obtain ⟨c, hc0, h1, h2⟩ := hN.gauss.value_eq r hr0
    refine ⟨algebraMap K N c, hKT c, (_root_.map_ne_zero _).2 hc0, by rw [← map_inv₀]; exact hKT _,
      ?_⟩
    rw [← div_eq_mul_inv]
    refine le_antisymm ((O.valuation_le_one_iff _).2 h1) ?_
    have h2' := (O.valuation_le_one_iff _).2 h2
    have hne : O.valuation (r / algebraMap K N c) ≠ 0 :=
      (_root_.map_ne_zero _).2 (div_ne_zero hr0 ((_root_.map_ne_zero _).2 hc0))
    rw [← inv_div, map_inv₀] at h2'
    exact (inv_le_one₀ (pos_iff_ne_zero.2 hne)).1 h2'
  have hlift' : ∀ r ∈ T, O.valuation r = 1 → ∃ ℓ ∈ T, O.valuation (r * ℓ - 1) < 1 := by
    intro r _ hr1
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr1
    have hrinv : r⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hr1, inv_one]
    obtain ⟨ℓ, hℓL, hℓ⟩ := hLlift _ hrinv
    refine ⟨ℓ, hLT ℓ hℓL, ?_⟩
    have : r * ℓ - 1 = r * -(r⁻¹ - ℓ) := by field_simp; ring
    rw [this, map_mul, hr1, one_mul, Valuation.map_neg]
    exact hℓ
  have hπ : ∃ π : N, π ≠ 0 ∧ O.valuation π < 1 := ⟨ϖ, D.ne_zero, hϖv⟩
  set Fd := denseSubfield O T hπ (isDenseIn_inv_of_residue D T hval hlift') with hFd
  have hKx : ∀ w ∈ IntermediateField.adjoin K {x}, w ∈ Fd := by
    intro w hw
    have hle : IntermediateField.adjoin K {x} ≤ Fd.toIntermediateField (K := K)
        (fun c => isDenseIn_of_mem (hKT c)) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact isDenseIn_of_mem (hLT x hxL)
    exact hle hw
  have hN₀ : ∀ z ∈ N₀, z ∈ Fd := fun z hz =>
    IsDenseIn.trans (T' := (IntermediateField.adjoin K {x} : Set N)) hKx (hdense' z hz)
  have hall : ∀ z : N, z ∈ Fd := by
    intro z
    by_cases hz0 : z = 0
    · rw [hz0]; exact Fd.zero_mem
    obtain ⟨c, hc0, h1, -⟩ := hN.gauss.value_eq z hz0
    obtain ⟨s, a, haN₀, hsum⟩ := hspan _ h1
    have hc : algebraMap K N c ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have : z = algebraMap K N c * ∑ i ∈ s, a i * y ^ i := by
      rw [← hsum]; field_simp
    rw [this]
    refine Fd.mul_mem (isDenseIn_of_mem (hKT c)) (Fd.sum_mem fun i _ => ?_)
    exact Fd.mul_mem (hN₀ _ (haN₀ i)) (Fd.pow_mem (isDenseIn_of_mem (hLT y hyL)) i)
  -- `L` is a function field of one variable over `k`
  have htr : Transcendental k x := by
    rintro ⟨r, hr0, hr⟩
    have := valuation_aeval_eq_one hkR hkO hx hr0
    rw [hr, map_zero] at this
    exact zero_ne_one this
  have hfun : IsFunctionFieldOneVar k L := by
    set xL : L := ⟨x, hxL⟩
    set yL : L := ⟨y, hyL⟩
    have hmapA : (IntermediateField.adjoin k {xL}).map L.val = F := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    have htop : IntermediateField.adjoin k ((({xL, yL} : Finset L)) : Set L) = ⊤ := by
      apply IntermediateField.map_injective L.val
      rw [Finset.coe_insert, Finset.coe_singleton, IntermediateField.adjoin_map,
        Set.image_insert_eq, Set.image_singleton]
      change IntermediateField.adjoin k {x, y} = _
      ext z
      rw [IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, trivial, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.property⟩
    refine ⟨⟨{xL, yL}, htop⟩, xL, ?_, ?_⟩
    · rw [← transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective L N)]
      exact htr
    set A := IntermediateField.adjoin k {xL}
    let eA : A ≃ₐ[k] F := (A.equivMap L.val).trans (IntermediateField.equivOfEq hmapA)
    have hcomp : (L.val.toRingHom.comp (algebraMap A L)) =
        (algebraMap F N).comp eA.toRingHom := RingHom.ext fun _ => rfl
    refine ⟨fun z => ?_⟩
    obtain ⟨P, hP0, hP⟩ := hLalg z z.property
    refine ⟨P.map eA.symm.toRingHom,
      (Polynomial.map_ne_zero_iff eA.symm.toRingHom.injective).2 hP0, ?_⟩
    apply L.val.injective
    rw [map_zero, ← hP, aeval_def, aeval_def]
    change L.val.toRingHom (eval₂ _ _ _) = _
    rw [hom_eval₂, hcomp, ← eval₂_map, Polynomial.map_map]
    have hid : eA.toRingHom.comp eA.symm.toRingHom = RingHom.id _ := by
      ext; simp
    rw [hid, Polynomial.map_id]
    rfl
  exact ⟨k, L, ⟨hkR, hkac, hLO, hLzero, hLlift, hklift, fun z ε hε => hall z ε hε, hfun⟩⟩

end ReprData

end DartLean
