module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.Representatives
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar.Basic

@[expose] public section

/-!
# The residue field as a function field (Kuhlmann 2010, Lemma 4.11)

* `resSubfield K O` — the residues of `K ∩ O`, a subfield `k̄` of `κ = κ(O)`; algebraically closed
  when `K` is (`isAlgClosed_resSubfield`).
* `residue_mem_adjoin_of_mem_adjoin` — residues of `K₀(x) ∩ O` lie in `k̄(x̄)` (`x` a Gauss
  element, `K₀ ⊆ K`).
* `transcendental_residue` — `x̄` is transcendental over `k̄`.
* `isFunctionFieldOneVar_residueField` — with the residue generator `y` of `exists_residue_generator'`,
  `κ = k̄(x̄, ȳ)` is a function field of one variable over `k̄` (input to
  `exists_frobeniusClosed_basis'`).
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section ResSubfield

variable (K : Type*) {N : Type*} [Field K] [Field N] [Algebra K N] (O : ValuationSubring N)

/-- The residues of `K ∩ O` form a subfield of `κ(O)`. -/
def resSubfield : Subfield (ResidueField O) where
  carrier := {r | ∃ c : K, ∃ h : algebraMap K N c ∈ O, residue O ⟨algebraMap K N c, h⟩ = r}
  zero_mem' := ⟨0, by simp [O.zero_mem], by
    rw [show (⟨algebraMap K N 0, _⟩ : O) = 0 from Subtype.ext (map_zero _), map_zero]⟩
  one_mem' := ⟨1, by simp [O.one_mem], by
    rw [show (⟨algebraMap K N 1, _⟩ : O) = 1 from Subtype.ext (map_one _), map_one]⟩
  add_mem' := by
    rintro _ _ ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩
    refine ⟨c₁ + c₂, by rw [map_add]; exact O.add_mem _ _ h₁ h₂, ?_⟩
    rw [← map_add (residue O)]
    congr 1
    exact Subtype.ext (map_add _ _ _)
  neg_mem' := by
    rintro _ ⟨c, h, rfl⟩
    refine ⟨-c, by rw [map_neg]; exact O.neg_mem _ h, ?_⟩
    rw [← map_neg (residue O)]
    congr 1
    exact Subtype.ext (map_neg _ _)
  mul_mem' := by
    rintro _ _ ⟨c₁, h₁, rfl⟩ ⟨c₂, h₂, rfl⟩
    refine ⟨c₁ * c₂, by rw [map_mul]; exact O.mul_mem _ _ h₁ h₂, ?_⟩
    rw [← map_mul (residue O)]
    congr 1
    exact Subtype.ext (map_mul _ _ _)
  inv_mem' := by
    rintro _ ⟨c, h, rfl⟩
    by_cases h0 : residue O ⟨algebraMap K N c, h⟩ = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp [O.zero_mem], by
        rw [show (⟨algebraMap K N 0, _⟩ : O) = 0 from Subtype.ext (map_zero _), map_zero]⟩
    have hu : IsUnit (⟨algebraMap K N c, h⟩ : O) := (residue_ne_zero_iff_isUnit _).1 h0
    have hv : O.valuation (algebraMap K N c) = 1 := (O.valuation_eq_one_iff _).1 hu
    have hc0 : algebraMap K N c ≠ 0 := by intro h'; rw [h', map_zero] at hv; exact zero_ne_one hv
    have hinv : algebraMap K N c⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, hv, inv_one]
    refine ⟨c⁻¹, hinv, ?_⟩
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul (residue O)]
    rw [show (⟨algebraMap K N c⁻¹, hinv⟩ * ⟨algebraMap K N c, h⟩ : O) = 1 from
      Subtype.ext (by push_cast; rw [map_inv₀, inv_mul_cancel₀ hc0]), map_one]

variable {K O}

theorem residue_mem_resSubfield {c : K} (h : algebraMap K N c ∈ O) :
    residue O ⟨algebraMap K N c, h⟩ ∈ resSubfield K O := ⟨c, h, rfl⟩

theorem residue_mem_resSubfield' {z : N} (hz : z ∈ (algebraMap K N).fieldRange) (h : z ∈ O) :
    residue O ⟨z, h⟩ ∈ resSubfield K O := by
  obtain ⟨c, rfl⟩ := hz
  exact residue_mem_resSubfield h

theorem isAlgClosed_resSubfield [IsAlgClosed K] : IsAlgClosed (resSubfield K O) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun f hfm hfi => ?_
  -- lift the coefficients
  have hlift : ∀ r : resSubfield K O, ∃ c : K, ∃ h : algebraMap K N c ∈ O,
      residue O ⟨algebraMap K N c, h⟩ = r := fun r => r.property
  choose cl hclO hcl using hlift
  set n := f.natDegree
  have hn : 0 < n := hfi.natDegree_pos
  set F : K[X] := X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (cl (f.coeff i)) * X ^ i with hF
  have hdeglt : (∑ i ∈ Finset.range n, Polynomial.C (cl (f.coeff i)) * X ^ i).degree <
      (X ^ n : K[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.1 hi
  have hFdeg : F.degree ≠ 0 := by
    rw [hF, degree_add_eq_left_of_degree_lt hdeglt, degree_X_pow]
    exact_mod_cast hn.ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root F hFdeg
  set c' := algebraMap K N c
  have hroot : c' ^ n + ∑ i ∈ Finset.range n, algebraMap K N (cl (f.coeff i)) * c' ^ i = 0 := by
    have := congrArg (algebraMap K N) hc.eq_zero
    simpa [hF, eval_finsetSum, map_sum, c'] using this
  have hc'O : c' ∈ O := by
    rw [← O.valuation_le_one_iff]
    refine valuation_le_one_of_pow_add_sum_eq O (c := fun i => algebraMap K N (cl (f.coeff i)))
      (A := -algebraMap K N (cl (f.coeff 0))) hn
      (fun i _ => (O.valuation_le_one_iff _).2 (hclO _))
      (by rw [Valuation.map_neg]; exact (O.valuation_le_one_iff _).2 (hclO _)) ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn] at hroot
    rw [eq_neg_iff_add_eq_zero, ← hroot]
    simp only [pow_zero, mul_one]
    ring
  refine ⟨⟨residue O ⟨c', hc'O⟩, residue_mem_resSubfield hc'O⟩,
    (algebraMap (resSubfield K O) (ResidueField O)).injective ?_⟩
  rw [map_zero, ← coe_aeval_eq_eval, ← aeval_algebraMap_apply]
  change aeval (residue O ⟨c', hc'O⟩) f = 0
  have hsum : (⟨c' ^ n + ∑ i ∈ Finset.range n, algebraMap K N (cl (f.coeff i)) * c' ^ i,
      by rw [hroot]; exact O.zero_mem⟩ : O) = 0 := Subtype.ext hroot
  have hsum' : (⟨c' ^ n + ∑ i ∈ Finset.range n, algebraMap K N (cl (f.coeff i)) * c' ^ i,
      by rw [hroot]; exact O.zero_mem⟩ : O) = ⟨c', hc'O⟩ ^ n +
        ∑ i ∈ Finset.range n, ⟨algebraMap K N (cl (f.coeff i)), hclO _⟩ * ⟨c', hc'O⟩ ^ i := by
    apply Subtype.ext; push_cast; rfl
  have := congrArg (residue O) hsum
  rw [hsum', map_zero, map_add, map_pow, map_sum] at this
  simp_rw [map_mul, map_pow, hcl] at this
  conv_lhs => rw [hfm.as_sum]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [← this]
  rfl

end ResSubfield

section Gauss

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}
  {K₀ : Subfield N} (hK₀R : K₀ ≤ (algebraMap K N).fieldRange) {x : N}
  (hx : IsGaussElement K O x)
include hK₀R hx

/-- The Gauss property for polynomials over `K₀ ⊆ K`. -/
theorem IsGaussElement.valuation_aeval_subfield {f : K₀[X]} (hf : f ≠ 0) :
    ∃ i, f.coeff i ≠ 0 ∧ (∀ j, O.valuation (f.coeff j : N) ≤ O.valuation (f.coeff i : N)) ∧
      O.valuation (aeval x f) = O.valuation (f.coeff i : N) := by
  let ψ := subfieldSection K hK₀R
  have hψ : (algebraMap K N).comp ψ = algebraMap K₀ N :=
    RingHom.ext (algebraMap_subfieldSection hK₀R)
  have hf' : f.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).2 hf
  obtain ⟨i, hi, hmax, hv⟩ := hx.valuation_aeval hf'
  have heq : aeval x (f.map ψ) = aeval x f := by rw [aeval_def, eval₂_map, hψ, ← aeval_def]
  refine ⟨i, fun h => hi (by rw [coeff_map, h, map_zero]), fun j => ?_, ?_⟩
  · have := hmax j
    rwa [coeff_map, coeff_map, algebraMap_subfieldSection, algebraMap_subfieldSection] at this
  · rw [heq] at hv
    rw [hv, coeff_map, algebraMap_subfieldSection]

/-- Residues of `K₀[x]`-polynomials with integral coefficients lie in `k̄(x̄)`. -/
theorem residue_aeval_mem {g : K₀[X]} (hg : ∀ j, O.valuation (g.coeff j : N) ≤ 1) :
    ∃ hgO : aeval x g ∈ O, residue O ⟨aeval x g, hgO⟩ ∈
      IntermediateField.adjoin (resSubfield K O) {residue O ⟨x, hx.1⟩} := by
  have hcO : ∀ j, (g.coeff j : N) ∈ O := fun j => (O.valuation_le_one_iff _).1 (hg j)
  have hgO : aeval x g ∈ O := by
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem O.toSubring fun i _ => ?_
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hcO i) (O.pow_mem hx.1 _)
  refine ⟨hgO, ?_⟩
  have : (⟨aeval x g, hgO⟩ : O) = ∑ i ∈ Finset.range (g.natDegree + 1),
      (⟨g.coeff i, hcO i⟩ : O) * ⟨x, hx.1⟩ ^ i := by
    apply Subtype.ext
    change aeval x g = _
    rw [aeval_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    rfl
  set L := IntermediateField.adjoin (resSubfield K O) {residue O ⟨x, hx.1⟩}
  have hxL : residue O ⟨x, hx.1⟩ ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have hk : ∀ r ∈ resSubfield K O, r ∈ L := fun r hr => L.algebraMap_mem ⟨r, hr⟩
  rw [this, map_sum]
  refine L.sum_mem fun i _ => ?_
  rw [map_mul, map_pow]
  exact L.mul_mem (hk _ (residue_mem_resSubfield' (hK₀R (g.coeff i).property) (hcO i))) (pow_mem hxL _)

/-- **Residues of `K₀(x) ∩ O` lie in `k̄(x̄)`.** -/
theorem residue_mem_adjoin_of_mem_adjoin {a : N} (ha : a ∈ IntermediateField.adjoin K₀ {x})
    (haO : a ∈ O) : residue O ⟨a, haO⟩ ∈
      IntermediateField.adjoin (resSubfield K O) {residue O ⟨x, hx.1⟩} := by
  by_cases ha0 : a = 0
  · rw [show (⟨a, haO⟩ : O) = 0 from Subtype.ext ha0, map_zero]
    exact IntermediateField.zero_mem _
  rw [IntermediateField.mem_adjoin_simple_iff] at ha
  obtain ⟨f, g, hfg⟩ := ha
  have hf0 : aeval x f ≠ 0 := fun h => ha0 (by rw [hfg, h, zero_div])
  have hg0 : aeval x g ≠ 0 := fun h => ha0 (by rw [hfg, h, div_zero])
  obtain ⟨i, hi, hgmax, hgv⟩ := hx.valuation_aeval_subfield hK₀R (f := g)
    (by rintro rfl; simp at hg0)
  obtain ⟨k, -, hfmax, hfv⟩ := hx.valuation_aeval_subfield hK₀R (f := f)
    (by rintro rfl; simp at hf0)
  have hgi : (g.coeff i : N) ≠ 0 := fun h => hi (Subtype.ext h)
  have hvgi : O.valuation (g.coeff i : N) ≠ 0 := (_root_.map_ne_zero _).2 hgi
  set f' := Polynomial.C (g.coeff i)⁻¹ * f
  set g' := Polynomial.C (g.coeff i)⁻¹ * g
  have hcoef : ∀ (h : K₀[X]) j, ((Polynomial.C (g.coeff i)⁻¹ * h).coeff j : N) =
      (h.coeff j : N) / g.coeff i := by
    intro h j; simp [coeff_C_mul, div_eq_inv_mul]
  have haev : ∀ h : K₀[X], aeval x (Polynomial.C (g.coeff i)⁻¹ * h) =
      (g.coeff i : N)⁻¹ * aeval x h := by
    intro h; rw [map_mul, aeval_C, map_inv₀]; rfl
  have hav : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 haO
  have hg'le : ∀ j, O.valuation (g'.coeff j : N) ≤ 1 := by
    intro j
    rw [hcoef, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hvgi)]
    exact hgmax j
  have hf'le : ∀ j, O.valuation (f'.coeff j : N) ≤ 1 := by
    intro j
    rw [hcoef, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hvgi)]
    refine (hfmax j).trans ?_
    rw [← hfv, ← hgv]
    rw [hfg, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hg0))] at hav
    exact hav
  obtain ⟨hf'O, hf'L⟩ := residue_aeval_mem hK₀R hx hf'le
  obtain ⟨hg'O, hg'L⟩ := residue_aeval_mem hK₀R hx hg'le
  have hg'v : O.valuation (aeval x g') = 1 := by
    rw [haev, map_mul, map_inv₀, hgv, inv_mul_cancel₀ hvgi]
  have hg'res : residue O ⟨aeval x g', hg'O⟩ ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]; exact hg'v
  have hmul : (⟨a, haO⟩ : O) * ⟨aeval x g', hg'O⟩ = ⟨aeval x f', hf'O⟩ := by
    apply Subtype.ext
    push_cast
    rw [haev, haev, hfg]
    field_simp
  have : residue O ⟨a, haO⟩ = residue O ⟨aeval x f', hf'O⟩ / residue O ⟨aeval x g', hg'O⟩ := by
    rw [eq_div_iff hg'res, ← map_mul, hmul]
  rw [this]
  exact IntermediateField.div_mem _ hf'L hg'L

omit hK₀R in
/-- `x̄` is transcendental over `k̄`. -/
theorem transcendental_residue :
    Transcendental (resSubfield K O) (residue O ⟨x, hx.1⟩) := by
  classical
  rintro ⟨r, hr0, hr⟩
  have hlift : ∀ s : resSubfield K O, ∃ c : K, ∃ h : algebraMap K N c ∈ O,
      residue O ⟨algebraMap K N c, h⟩ = s := fun s => s.property
  choose cl hclO hcl using hlift
  set n := r.natDegree
  set F : K[X] := ∑ i ∈ Finset.range (n + 1), Polynomial.C (cl (r.coeff i)) * X ^ i with hF
  have hFcoef : ∀ j, F.coeff j = if j ∈ Finset.range (n + 1) then cl (r.coeff j) else 0 := by
    intro j
    rw [hF, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hlc : O.valuation (algebraMap K N (cl (r.coeff n))) = 1 := by
    rw [← O.valuation_eq_one_iff ⟨_, hclO _⟩, ← residue_ne_zero_iff_isUnit, hcl]
    intro h
    have h' : r.coeff n = 0 := Subtype.ext (by simpa using h)
    exact hr0 (leadingCoeff_eq_zero.1 h')
  have hF0 : F ≠ 0 := by
    intro h0
    have := hFcoef n
    rw [h0, coeff_zero, ite_eq_left (Finset.self_mem_range_succ n)] at this
    rw [← this, map_zero, map_zero] at hlc
    exact zero_ne_one hlc
  obtain ⟨i, -, hmax, hv⟩ := hx.valuation_aeval hF0
  have h1 : 1 ≤ O.valuation (aeval x F) := by
    rw [hv]
    have := hmax n
    rwa [hFcoef, ite_eq_left (Finset.self_mem_range_succ n), hlc] at this
  have hFO : aeval x F ∈ O := by
    rw [hF, map_sum]
    refine Subring.sum_mem O.toSubring fun j _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact O.mul_mem _ _ (hclO _) (O.pow_mem hx.1 _)
  have hres : residue O ⟨aeval x F, hFO⟩ = 0 := by
    have : (⟨aeval x F, hFO⟩ : O) = ∑ j ∈ Finset.range (n + 1),
        (⟨algebraMap K N (cl (r.coeff j)), hclO _⟩ : O) * ⟨x, hx.1⟩ ^ j := by
      apply Subtype.ext
      change aeval x F = _
      rw [hF, map_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, aeval_C, map_pow, aeval_X]
    rw [this, map_sum]
    simp_rw [map_mul, map_pow, hcl]
    rw [← hr, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subfield.smul_def]
    rfl
  rw [residue_eq_zero_iff, O.valuation_lt_one_iff] at hres
  exact absurd hres (not_lt.2 h1)

end Gauss

section FunctionField

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- **The residue field is a function field of one variable** over `k̄` (Kuhlmann 2010,
Lemma 4.11; input to `exists_frobeniusClosed_basis'`). -/
theorem isFunctionFieldOneVar_residueField {K₀ : Subfield N}
    (hK₀R : K₀ ≤ (algebraMap K N).fieldRange) {x : N} (hx : IsGaussElement K O x) {y : N}
    (hyO : y ∈ O) {μ : (IntermediateField.adjoin K₀ {x}).toSubfield[X]} (hμm : μ.Monic)
    (hμcoef : ∀ i, ((μ.coeff i : (IntermediateField.adjoin K₀ {x}).toSubfield) : N) ∈ O)
    (hyroot : aeval y μ = 0)
    (hlift : ∀ z ∈ O, ∃ a : ℕ → N, (∀ i, a i ∈ IntermediateField.adjoin K₀ {x} ∧ a i ∈ O) ∧
      O.valuation (z - ∑ i ∈ Finset.range μ.natDegree, a i * y ^ i) < 1) :
    IsFunctionFieldOneVar (resSubfield K O) (ResidueField O) := by
  classical
  set k := resSubfield K O
  set xb := residue O ⟨x, hx.1⟩
  set yb := residue O ⟨y, hyO⟩
  set L := IntermediateField.adjoin k {xb}
  set m := μ.natDegree
  -- every residue is `Σ bᵢ ȳⁱ` with `bᵢ ∈ k̄(x̄)`
  have hrep : ∀ zb : ResidueField O, ∃ b : ℕ → ResidueField O, (∀ i, b i ∈ L) ∧
      zb = ∑ i ∈ Finset.range m, b i * yb ^ i := by
    intro zb
    obtain ⟨z, rfl⟩ := residue_surjective zb
    obtain ⟨a, ha, hlt⟩ := hlift z z.property
    refine ⟨fun i => residue O ⟨a i, (ha i).2⟩, fun i =>
      residue_mem_adjoin_of_mem_adjoin hK₀R hx (ha i).1 (ha i).2, ?_⟩
    have hsO : (∑ i ∈ Finset.range m, a i * y ^ i) ∈ O :=
      Subring.sum_mem O.toSubring fun i _ => O.mul_mem _ _ (ha i).2 (O.pow_mem hyO _)
    have h1 : residue O z = residue O ⟨_, hsO⟩ := by
      refine (Ideal.Quotient.eq).2 ?_
      rw [O.valuation_lt_one_iff]; exact hlt
    have h2 : (⟨_, hsO⟩ : O) = ∑ i ∈ Finset.range m, (⟨a i, (ha i).2⟩ : O) * ⟨y, hyO⟩ ^ i := by
      apply Subtype.ext; push_cast; rfl
    rw [h1, h2, map_sum]
    simp_rw [map_mul, map_pow]
    rfl
  -- `ȳ` is integral over `k̄(x̄)`
  have hμL : ∀ i, residue O ⟨_, hμcoef i⟩ ∈ L := fun i =>
    residue_mem_adjoin_of_mem_adjoin hK₀R hx (μ.coeff i).property (hμcoef i)
  have hyint : IsIntegral L yb := by
    set μL : L[X] := X ^ m + ∑ i ∈ Finset.range m, Polynomial.C ⟨_, hμL i⟩ * X ^ i
    have hdeglt : (∑ i ∈ Finset.range m, Polynomial.C (⟨_, hμL i⟩ : L) * X ^ i).degree <
        (X ^ m : L[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
      refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast Finset.mem_range.1 hi
    refine ⟨μL, (monic_X_pow m).add_of_left hdeglt, ?_⟩
    rw [← aeval_def]
    have hroot' : (⟨y, hyO⟩ : O) ^ m + ∑ i ∈ Finset.range m,
        (⟨_, hμcoef i⟩ : O) * ⟨y, hyO⟩ ^ i = 0 := by
      apply Subtype.ext
      push_cast
      rw [← hyroot]
      conv_rhs => rw [hμm.as_sum]
      simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
      rfl
    have := congrArg (residue O) hroot'
    rw [map_zero, map_add, map_pow, map_sum] at this
    simp_rw [map_mul, map_pow] at this
    simp only [μL, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [← this]
    rfl
  have hint : ∀ zb : ResidueField O, IsIntegral L zb := by
    intro zb
    obtain ⟨b, hb, rfl⟩ := hrep zb
    refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (hyint.pow i)
    exact isIntegral_algebraMap (x := (⟨b i, hb i⟩ : L))
  refine ⟨⟨{xb, yb}, ?_⟩, xb, transcendental_residue hx, ⟨fun zb => (hint zb).isAlgebraic⟩⟩
  rw [eq_top_iff]
  intro zb _
  obtain ⟨b, hb, rfl⟩ := hrep zb
  have hLle : L ≤ IntermediateField.adjoin k (({xb, yb} : Finset (ResidueField O)) :
      Set (ResidueField O)) := by
    refine IntermediateField.adjoin.mono _ _ _ ?_
    simp
  refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ (hLle (hb i))
    (pow_mem (IntermediateField.subset_adjoin _ _ (by simp)) _)

end FunctionField

end DartLean
