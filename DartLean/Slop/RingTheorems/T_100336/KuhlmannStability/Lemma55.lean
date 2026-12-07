module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.Inertial

@[expose] public section

/-!
# Kuhlmann 2010, Lemma 5.5 (residue-transcendental case)

`N ∈ 𝒞` over an algebraically closed `K`.

* `isGaussElement_of_transcendental` — a lift of an element of `κ(N)` transcendental over the
  residue field `k̄` of `K` is a Gauss element.
* `exists_residue_eq_of_mem_adjoin` — every element of `k̄(x̄)` is the residue of an element of
  `K(x) ∩ O`.
* `IsGaussCompletion.isFunctionField_residueField` — `κ(N)` is a function field of one variable
  over `k̄`.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section Residue

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- `K(t)` and `K₀(t)` for `K₀` the image of `K` coincide as sets. -/
theorem mem_adjoin_fieldRange {t z : N} (hz : z ∈ IntermediateField.adjoin K {t}) :
    z ∈ IntermediateField.adjoin (algebraMap K N).fieldRange {t} := by
  have h1 := IntermediateField.adjoin_toSubfield K {t}
  have h2 := IntermediateField.adjoin_toSubfield (algebraMap K N).fieldRange {t}
  have hr : Set.range (algebraMap (algebraMap K N).fieldRange N) = Set.range (algebraMap K N) := by
    ext y
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact hw
    · rintro ⟨c, rfl⟩; exact ⟨⟨algebraMap K N c, ⟨c, rfl⟩⟩, rfl⟩
  rw [← IntermediateField.mem_toSubfield, h2, hr, ← h1]
  exact hz

/-- **Gauss elements from residue-transcendental lifts.** -/
theorem isGaussElement_of_transcendental {x : N} (hxO : x ∈ O)
    (htr : Transcendental (resSubfield K O) (residue O ⟨x, hxO⟩)) : IsGaussElement K O x := by
  classical
  refine ⟨hxO, fun f hf => ?_⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image f.support
    (fun j => O.valuation (algebraMap K N (f.coeff j))) (support_nonempty.2 hf)
  have hci : f.coeff i ≠ 0 := mem_support_iff.1 hi
  set c := algebraMap K N (f.coeff i) with hcdef
  have hc0 : c ≠ 0 := (_root_.map_ne_zero _).2 hci
  have hvc : O.valuation c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hratio : ∀ j, algebraMap K N (f.coeff j / f.coeff i) ∈ O := by
    intro j
    rw [← O.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hvc)]
    by_cases hj : j ∈ f.support
    · exact hmax j hj
    · rw [notMem_support_iff.1 hj, map_zero, map_zero]; exact zero_le
  set g : K[X] := Polynomial.C (f.coeff i)⁻¹ * f with hgdef
  have hgc : ∀ j, g.coeff j = f.coeff j / f.coeff i := fun j => by
    rw [hgdef, coeff_C_mul, div_eq_inv_mul]
  have hgO : ∀ j, algebraMap K N (g.coeff j) ∈ O := fun j => by rw [hgc]; exact hratio j
  have hgi : g.coeff i = 1 := by rw [hgc, div_self hci]
  have hev : aeval x g = ∑ j ∈ Finset.range (g.natDegree + 1), algebraMap K N (g.coeff j) * x ^ j :=
    by rw [aeval_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
  have hgxO : aeval x g ∈ O := by
    rw [hev]
    exact Subring.sum_mem O.toSubring fun j _ => O.mul_mem _ _ (hgO j) (O.pow_mem hxO _)
  -- the residue polynomial
  set P : (resSubfield K O)[X] := ∑ j ∈ Finset.range (g.natDegree + 1),
    Polynomial.C ⟨residue O ⟨algebraMap K N (g.coeff j), hgO j⟩,
      residue_mem_resSubfield (K := K) (O := O) (hgO j)⟩ * X ^ j with hPdef
  have hPcoeff : P.coeff i = 1 := by
    have hig : i ≤ g.natDegree := le_natDegree_of_ne_zero (by rw [hgi]; exact one_ne_zero)
    rw [hPdef, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, show i < g.natDegree + 1 by omega, ↓reduceIte]
    apply Subtype.ext
    have h1 : (⟨algebraMap K N (g.coeff i), hgO i⟩ : O) = 1 := Subtype.ext (by simp [hgi])
    change residue O ⟨algebraMap K N (g.coeff i), hgO i⟩ = 1
    rw [h1, map_one]
  have hP0 : P ≠ 0 := fun h => by rw [h, coeff_zero] at hPcoeff; exact zero_ne_one hPcoeff
  have hPev : aeval (residue O ⟨x, hxO⟩) P = residue O ⟨aeval x g, hgxO⟩ := by
    have : (⟨aeval x g, hgxO⟩ : O) = ∑ j ∈ Finset.range (g.natDegree + 1),
        (⟨algebraMap K N (g.coeff j), hgO j⟩ : O) * ⟨x, hxO⟩ ^ j := by
      apply Subtype.ext
      change aeval x g = _
      rw [hev]
      push_cast
      rfl
    rw [this, map_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow]
    rfl
  have hres0 : residue O ⟨aeval x g, hgxO⟩ ≠ 0 := by
    rw [← hPev]; exact fun h => htr ⟨P, hP0, h⟩
  have hgv : O.valuation (aeval x g) = 1 := by
    rw [residue_ne_zero_iff_isUnit] at hres0
    exact (O.valuation_eq_one_iff ⟨_, hgxO⟩).1 hres0
  have hfg : aeval x f = c * aeval x g := by
    rw [hgdef, map_mul, aeval_C, ← mul_assoc, map_inv₀, mul_inv_cancel₀ hc0, one_mul]
  have hg0 : aeval x g ≠ 0 := by intro h; rw [h, map_zero] at hgv; exact zero_ne_one hgv
  refine ⟨by rw [hfg]; exact mul_ne_zero hc0 hg0, i, hci, hratio, ?_, ?_⟩
  · rw [hfg, mul_div_cancel_left₀ _ hc0]; exact hgxO
  · rw [hfg, div_mul_eq_div_div, div_self hc0, one_div, ← O.valuation_le_one_iff, map_inv₀, hgv,
      inv_one]

/-- **Every element of `k̄(x̄)` is a residue of `K(x) ∩ O`.** -/
theorem exists_residue_eq_of_mem_adjoin {x : N} (hxO : x ∈ O) {ρ : ResidueField O}
    (hρ : ρ ∈ IntermediateField.adjoin (resSubfield K O) {residue O ⟨x, hxO⟩}) :
    ∃ a ∈ IntermediateField.adjoin K {x}, ∃ ha : a ∈ O, residue O ⟨a, ha⟩ = ρ := by
  set A := IntermediateField.adjoin K {x}
  let S : Subfield (ResidueField O) :=
    { carrier := {ρ | ∃ a ∈ A, ∃ ha : a ∈ O, residue O ⟨a, ha⟩ = ρ}
      zero_mem' := ⟨0, A.zero_mem, O.zero_mem, by rw [← map_zero (residue O)]; rfl⟩
      one_mem' := ⟨1, A.one_mem, O.one_mem, by rw [← map_one (residue O)]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, haA, haO, rfl⟩ ⟨b, hbA, hbO, rfl⟩
        exact ⟨a + b, A.add_mem haA hbA, O.add_mem _ _ haO hbO, by rw [← map_add]; rfl⟩
      neg_mem' := by
        rintro _ ⟨a, haA, haO, rfl⟩
        exact ⟨-a, A.neg_mem haA, O.neg_mem _ haO, by rw [← map_neg]; rfl⟩
      mul_mem' := by
        rintro _ _ ⟨a, haA, haO, rfl⟩ ⟨b, hbA, hbO, rfl⟩
        exact ⟨a * b, A.mul_mem haA hbA, O.mul_mem _ _ haO hbO, by rw [← map_mul]; rfl⟩
      inv_mem' := by
        rintro _ ⟨a, haA, haO, rfl⟩
        by_cases h0 : residue O ⟨a, haO⟩ = 0
        · rw [h0, inv_zero]
          exact ⟨0, A.zero_mem, O.zero_mem, by rw [← map_zero (residue O)]; rfl⟩
        have hu : IsUnit (⟨a, haO⟩ : O) := (residue_ne_zero_iff_isUnit _).1 h0
        have hainv : a⁻¹ ∈ O := inv_mem_of_isUnit (E := N) O hu
        refine ⟨a⁻¹, A.inv_mem haA, hainv, ?_⟩
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul]
        have : (⟨a⁻¹, hainv⟩ : O) * ⟨a, haO⟩ = 1 := by
          apply Subtype.ext
          have ha0 : a ≠ 0 := fun h => by
            apply h0; rw [show (⟨a, haO⟩ : O) = 0 from Subtype.ext h, map_zero]
          change a⁻¹ * a = 1
          exact inv_mul_cancel₀ ha0
        rw [this, map_one] }
  have hle : IntermediateField.adjoin (resSubfield K O) {residue O ⟨x, hxO⟩} ≤
      S.toIntermediateField (K := resSubfield K O) (fun c => by
        obtain ⟨d, hd, hc⟩ := c.property
        exact ⟨algebraMap K N d, A.algebraMap_mem d, hd, hc⟩) := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨x, IntermediateField.mem_adjoin_simple_self K x, hxO, rfl⟩
  exact hle hρ

end Residue

section FunctionField

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- Residues of a dense subset exhaust the residue field. -/
theorem exists_residue_eq_of_dense {A : Set N} (hA : ∀ z ε : N, ε ≠ 0 → ∃ w ∈ A, (z - w) / ε ∈ O)
    {ϖ : N} (D : RankOneData O ϖ) (ρ : ResidueField O) :
    ∃ w ∈ A, ∃ hw : w ∈ O, residue O ⟨w, hw⟩ = ρ := by
  obtain ⟨z, rfl⟩ := residue_surjective ρ
  obtain ⟨w, hwA, hw⟩ := hA z ϖ D.ne_zero
  have hϖv : O.valuation ϖ < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 D.mem) fun h => D.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  have hdec : (z : N) - w = ϖ * (((z : N) - w) / ϖ) := by field_simp [D.ne_zero]
  have hzw : O.valuation ((z : N) - w) < 1 := by
    rw [hdec, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hw)) hϖv
  have hwO : w ∈ O := by
    have : w = (z : N) - ((z : N) - w) := by ring
    rw [this]; exact O.sub_mem z.property ((O.valuation_le_one_iff _).1 hzw.le)
  refine ⟨w, hwA, hwO, ?_⟩
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, O.valuation_lt_one_iff]
  rw [← Valuation.map_neg] at hzw
  convert hzw using 2
  push_cast; ring

/-- **The residue field of a member of `𝒞` is a function field of one variable** over the
residue field `k̄` of `K` (the residue of the Gauss element is a transcendental parameter:
residually independent lifts are `K(t)`-independent in the finite extension `K(t)(s)`). -/
theorem IsGaussCompletion.isFunctionField_residueField (hN : IsGaussCompletion K N O) :
    TauCeti.IsFunctionField (resSubfield K O) (ResidueField O) := by
  classical
  obtain ⟨s, t, hts, ht, halg, hdense⟩ := hN.dense_gauss
  obtain ⟨ϖ, D⟩ := exists_rankOneData hN.complete
  set kb := resSubfield K O
  set tb := residue O ⟨t, ht.1⟩
  set L := IntermediateField.adjoin kb {tb}
  set Kt := IntermediateField.adjoin K {t}
  set F' := IntermediateField.adjoin Kt (s : Set N)
  have hF'fin : FiniteDimensional Kt F' := IntermediateField.finiteDimensional_adjoin fun z hz =>
    (halg z (IntermediateField.subset_adjoin K _ hz)).isIntegral
  have hFF' : ∀ z ∈ IntermediateField.adjoin K (s : Set N), z ∈ F' := by
    intro z hz
    have hle : IntermediateField.adjoin K (s : Set N) ≤ F'.restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      exact IntermediateField.subset_adjoin Kt _ hw
    exact hle hz
  suffices hfin : FiniteDimensional L (ResidueField O) from
    (transcendental_residue ht).isFunctionField_adjoin.finite_extension
  have hlift := fun ρ : ResidueField O => exists_residue_eq_of_dense hdense D ρ
  choose r hrA hrO hr using hlift
  have hbound : ∀ S : Finset (ResidueField O),
      LinearIndependent L (Subtype.val : S → ResidueField O) → S.card ≤ Module.finrank Kt F' := by
    intro S hS
    let f : S → F' := fun ρ => ⟨r ρ, hFF' _ (hrA ρ)⟩
    have hres : ∀ a : S → N, (∀ ρ ∈ Finset.univ, a ρ ∈ Kt.toSubfield ∧ O.valuation (a ρ) ≤ 1) →
        O.valuation (∑ ρ ∈ Finset.univ, a ρ * r ρ) < 1 →
          ∀ ρ ∈ Finset.univ, O.valuation (a ρ) < 1 := by
      intro a ha hlt
      have haO : ∀ ρ, a ρ ∈ O := fun ρ => (O.valuation_le_one_iff _).1 (ha ρ (Finset.mem_univ _)).2
      have haL : ∀ ρ, residue O ⟨a ρ, haO ρ⟩ ∈ L := fun ρ =>
        residue_mem_adjoin_of_mem_adjoin (K := K) (le_refl _) ht
          (mem_adjoin_fieldRange (ha ρ (Finset.mem_univ _)).1) (haO ρ)
      have hsum : ∑ ρ : S, (⟨residue O ⟨a ρ, haO ρ⟩, haL ρ⟩ : L) • (ρ : ResidueField O) = 0 := by
        have hmem : (∑ ρ : S, a ρ * r ρ) ∈ O :=
          Subring.sum_mem O.toSubring fun ρ _ => O.mul_mem _ _ (haO ρ) (hrO ρ)
        have h0 : residue O ⟨_, hmem⟩ = 0 := by
          rw [residue_eq_zero_iff, O.valuation_lt_one_iff]; exact hlt
        rw [← h0]
        have : (⟨∑ ρ : S, a ρ * r ρ, hmem⟩ : O) = ∑ ρ : S, (⟨a ρ, haO ρ⟩ : O) * ⟨r ρ, hrO ρ⟩ := by
          apply Subtype.ext; push_cast; rfl
        rw [this, map_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [map_mul, hr]
        rfl
      have := (Fintype.linearIndependent_iff.1 hS) _ hsum
      intro ρ _
      have h := congrArg Subtype.val (this ρ)
      rw [ZeroMemClass.coe_zero, residue_eq_zero_iff, O.valuation_lt_one_iff] at h
      exact h
    have hli : LinearIndependent Kt f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ρ
      have h := valuation_le_valuation_sum O Kt.toSubfield Finset.univ (fun ρ : S => r ρ) hres
        (fun ρ => (g ρ : N)) (fun ρ _ => (g ρ).property) ρ (Finset.mem_univ _)
      have h0 : ∑ j ∈ Finset.univ, (g j : N) * r j = 0 := by
        have := congrArg (fun x : F' => (x : N)) hg
        simpa [f, Algebra.smul_def] using this
      rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
      exact Subtype.ext h
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe] at this
  have hrank : Module.rank L (ResidueField O) ≤ Module.finrank Kt F' :=
    rank_le fun S hS => hbound S hS
  exact Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))

end FunctionField

section Closed

variable {N : Type*} [Field N] {O : ValuationSubring N} {ϖ : N}

/-- Valuation subrings induced on subfields of a rank-one field have dimension `≤ 1`. -/
theorem RankOneData.krullDimLE_comap {F : Type*} [Field F] (D : RankOneData O ϖ) (f : F →+* N) :
    Ring.KrullDimLE 1 (O.comap f) := by
  refine Ring.KrullDimLE.mk₁' fun I hI0 hI => ?_
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have ha0' : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hle : IsLocalRing.maximalIdeal (O.comap f) ≤ I := by
    intro m hm
    by_cases hm0 : (m : F) = 0
    · rw [show m = 0 from Subtype.ext hm0]; exact I.zero_mem
    have hmn : f m ∈ O.nonunits := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
      rw [O.mem_nonunits_iff_or]
      right
      intro hinv
      apply hm
      refine isUnit_iff_exists_inv.2 ⟨⟨(m : F)⁻¹, by
        change f (m : F)⁻¹ ∈ O; rw [map_inv₀]; exact hinv⟩, Subtype.ext ?_⟩
      change (m : F) * (m : F)⁻¹ = 1
      exact mul_inv_cancel₀ hm0
    obtain ⟨n, s, hs, hns⟩ := D.exists_pow_eq_mul m.property hmn a.property ((_root_.map_ne_zero f).2 ha0')
    have hq : ((m : F) ^ n / a) ∈ O.comap f := by
      change f ((m : F) ^ n / a) ∈ O
      rw [map_div₀, map_pow, hns, mul_div_cancel_left₀ _ ((_root_.map_ne_zero f).2 ha0')]
      exact hs
    have : m ^ n = a * ⟨_, hq⟩ := Subtype.ext (by
      push_cast
      field_simp)
    exact hI.mem_of_pow_mem n (this ▸ I.mul_mem_right _ haI)
  have : I = IsLocalRing.maximalIdeal _ := le_antisymm (IsLocalRing.le_maximalIdeal hI.ne_top) hle
  rw [this]; exact IsLocalRing.maximalIdeal.isMaximal _

/-- **Closed subfields of a complete rank-one field are complete.** -/
theorem RankOneData.comap_of_closed {F : Type*} [Field F] [Algebra F N] (D : RankOneData O ϖ)
    (Z : IntermediateField F N) (hϖZ : ϖ ∈ Z)
    (hclosed : ∀ z : N, z ∈ O → (∀ n : ℕ, ∃ w ∈ Z, ∃ y ∈ O, z - w = ϖ ^ n * y) → z ∈ Z) :
    RankOneData (O.comap (algebraMap Z N)) ⟨ϖ, hϖZ⟩ := by
  refine ⟨fun h => D.ne_zero (congrArg Subtype.val h), D.mem, fun h => D.inv_notMem ?_,
    D.krullDimLE_comap _, fun r hr hn => Subtype.ext (D.hausdorff _ hr fun n => ?_),
    fun f hf hc => ?_⟩
  · change ((⟨ϖ, hϖZ⟩ : Z)⁻¹ : N) ∈ O at h
    simpa using h
  · obtain ⟨s, hs, e⟩ := hn n
    exact ⟨s, hs, by simpa using congrArg Subtype.val e⟩
  · obtain ⟨l, hl, hl'⟩ := D.precomplete (fun n => (f n : N)) hf fun m n hmn => by
      obtain ⟨s, hs, e⟩ := hc m n hmn
      exact ⟨s, hs, by simpa using congrArg Subtype.val e⟩
    have hlZ : l ∈ Z := hclosed l hl fun n => by
      obtain ⟨s, hs, e⟩ := hl' n
      exact ⟨f n, (f n).property, s, hs, e⟩
    refine ⟨⟨l, hlZ⟩, hl, fun n => ?_⟩
    obtain ⟨s, hs, e⟩ := hl' n
    have hsZ : s ∈ Z := by
      have : s = (l - f n) / ϖ ^ n := by rw [e]; field_simp [D.ne_zero]
      rw [this]
      exact Z.div_mem (Z.sub_mem hlZ (f n).property) (pow_mem hϖZ n)
    exact ⟨⟨s, hsZ⟩, hs, Subtype.ext (by simpa using e)⟩

end Closed

section Generator

variable {K X : Type u} [Field K] [Field X] [Algebra K X] {O : ValuationSubring X}

/-- **Inertial generation from a generator.**  If `N₀ ⊆ X` is complete with `K(x)` dense in it
(`x` a Gauss element) and `X = N₀(y)` with `y` a root of a monic integral polynomial with
separable reduction, then `X` is inertially generated. -/
theorem isInertiallyGenerated_of_gen (hX : IsGaussCompletion K X O) {x : X}
    (hx : IsGaussElement K O x) (N₀ : IntermediateField K X) (hxN₀ : x ∈ N₀)
    (hdense : ∀ z ∈ N₀, ∀ ε : X, ε ≠ 0 → ∃ w ∈ IntermediateField.adjoin K {x}, (z - w) / ε ∈ O)
    (hc : IsRankOneComplete (O.comap (algebraMap N₀ X))) {y : X}
    (hgen : IntermediateField.adjoin N₀ {y} = ⊤) (μ : (O.comap (algebraMap N₀ X))[X])
    (hμm : μ.Monic) (hμy : aeval y (μ.map (algebraMap (O.comap (algebraMap N₀ X)) N₀)) = 0)
    (hsep : (μ.map (residue (O.comap (algebraMap N₀ X)))).Separable) :
    IsInertiallyGenerated K X O := by
  classical
  let R := O.comap (algebraMap N₀ X)
  obtain ⟨ϖ, D⟩ := exists_rankOneData hc
  let : Algebra R X := ((algebraMap N₀ X).comp (algebraMap R N₀)).toAlgebra
  have : IsScalarTower R N₀ X := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hμy' : aeval y μ = 0 := by rw [← aeval_map_algebraMap N₀]; exact hμy
  have hyint : IsIntegral R y := ⟨μ, hμm, by rw [← aeval_def]; exact hμy'⟩
  have hfin : FiniteDimensional N₀ X := by
    have := IntermediateField.adjoin.finiteDimensional (hyint.tower_top (A := N₀))
    rw [hgen] at this
    exact (IntermediateField.topEquiv (F := N₀) (E := X)).toLinearEquiv.finiteDimensional
  refine ⟨hX, x, N₀, hxN₀, hx, hdense, hc, hfin, ?_⟩
  have : Module.IsTorsionFree R X := Ramification.isTorsionFree_of_tower (K := N₀) R
  have hsepy : ((minpoly R y).map (residue R)).Separable :=
    Polynomial.Separable.of_dvd hsep
      (Polynomial.map_dvd (residue R) (minpoly.isIntegrallyClosed_dvd hyint hμy'))
  have heq := Ramification.integralClosure_eq_adjoin R hyint hsepy hgen
  have hloc : IsLocalRing (integralClosure R X) := Ramification.isLocalRing_integralClosure D
  change Module.Finite R (integralClosure R X) ∧ Algebra.Etale R (integralClosure R X)
  rw [heq] at hloc ⊢
  exact ⟨Ramification.finite_adjoin (K := N₀) R hyint,
    Ramification.etale_adjoin (K := N₀) R hyint hsepy⟩

end Generator

section Lift

variable {F N : Type*} [Field F] [Field N] {O : ValuationSubring N}

/-- Separability of reductions descends along the inclusion of a valuation subring of a subfield
(`O.comap f`). -/
theorem separable_map_residue_comap (f : F →+* N) {μR : (O.comap f)[X]} {μ : O[X]}
    (hμ : μR.map (f.restrict (O.comap f) O.toSubring fun _ h => h) = μ)
    (hsep : (μ.map (residue O)).Separable) : (μR.map (residue (O.comap f))).Separable := by
  set φ : O.comap f →+* O := f.restrict (O.comap f) O.toSubring fun _ h => h
  have : IsLocalHom φ := by
    refine ⟨fun r hr => ?_⟩
    have hv : O.valuation (f r) = 1 := (O.valuation_eq_one_iff (φ r)).1 hr
    have hr0 : (r : F) ≠ 0 := by
      intro h0
      rw [show f (r : F) = 0 by rw [h0, map_zero], map_zero] at hv
      exact zero_ne_one hv
    have hinv : (f r)⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, hv, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨(r : F)⁻¹, by
      change f (r : F)⁻¹ ∈ O; rw [map_inv₀]; exact hinv⟩, Subtype.ext (mul_inv_cancel₀ hr0)⟩
  rw [← Polynomial.separable_map (ResidueField.map φ), Polynomial.map_map,
    show (ResidueField.map φ).comp (residue (O.comap f)) = (residue O).comp φ from
      RingHom.ext fun r => ResidueField.map_residue φ r, ← Polynomial.map_map, hμ]
  exact hsep

end Lift

section GeneratorBis

variable {K X : Type u} [Field K] [Field X] [Algebra K X] {O : ValuationSubring X}

/-- `isInertiallyGenerated_of_gen` with the polynomial given over `O`. -/
theorem isInertiallyGenerated_of_gen' (hX : IsGaussCompletion K X O) {x : X}
    (hx : IsGaussElement K O x) (N₀ : IntermediateField K X) (hxN₀ : x ∈ N₀)
    (hKxN₀ : IntermediateField.adjoin K {x} ≤ N₀)
    (hdense : ∀ z ∈ N₀, ∀ ε : X, ε ≠ 0 → ∃ w ∈ IntermediateField.adjoin K {x}, (z - w) / ε ∈ O)
    (hc : IsRankOneComplete (O.comap (algebraMap N₀ X))) {y : X}
    (hgen : IntermediateField.adjoin N₀ {y} = ⊤) (μ : O[X]) (hμm : μ.Monic)
    (hμc : ∀ i, ((μ.coeff i : O) : X) ∈ IntermediateField.adjoin K {x}) (hμy : aeval y μ = 0)
    (hsep : (μ.map (residue O)).Separable) : IsInertiallyGenerated K X O := by
  classical
  set f := algebraMap N₀ X
  set φ : O.comap f →+* O := f.restrict (O.comap f) O.toSubring fun _ h => h
  obtain ⟨μR, hμR, -, hμRm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts (f := φ) μ).2 fun n =>
      ⟨⟨⟨(μ.coeff n : X), hKxN₀ (hμc n)⟩, (μ.coeff n).property⟩, rfl⟩) hμm
  refine isInertiallyGenerated_of_gen hX hx N₀ hxN₀ hdense hc hgen μR hμRm ?_
    (separable_map_residue_comap f hμR hsep)
  rw [← hμy, aeval_map_algebraMap, ← hμR]
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

end GeneratorBis

section Subfield

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- Pulling back `K(x)` to an intermediate field containing `x`. -/
theorem mem_adjoin_comap (M : IntermediateField K N) {x : N} (hxM : x ∈ M) {w : N}
    (hw : w ∈ IntermediateField.adjoin K {x}) (hwM : w ∈ M) :
    (⟨w, hwM⟩ : M) ∈ IntermediateField.adjoin K {(⟨x, hxM⟩ : M)} := by
  have h : w ∈ (IntermediateField.adjoin K {(⟨x, hxM⟩ : M)}).map M.val := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; exact hw
  obtain ⟨w', hw', hww'⟩ := h
  have : w' = ⟨w, hwM⟩ := Subtype.ext hww'
  rwa [← this]

/-- Gauss elements restrict to intermediate fields. -/
theorem IsGaussElement.restrict {x : N} (hx : IsGaussElement K O x) (M : IntermediateField K N)
    (hxM : x ∈ M) : IsGaussElement K (O.comap (algebraMap M N)) ⟨x, hxM⟩ := by
  have hev : ∀ f : K[X], ((aeval (⟨x, hxM⟩ : M) f : M) : N) = aeval x f := fun f =>
    (aeval_algHom_apply M.val _ f).symm
  refine ⟨hx.1, fun f hf => ?_⟩
  obtain ⟨h0, i, hi, hj, h1, h2⟩ := hx.2 f hf
  refine ⟨fun h => h0 (by rw [← hev, h]; rfl), i, hi, fun j => hj j, ?_, ?_⟩
  · change ((aeval (⟨x, hxM⟩ : M) f / algebraMap K M (f.coeff i) : M) : N) ∈ O
    push_cast
    rw [hev]; exact h1
  · change ((algebraMap K M (f.coeff i) / aeval (⟨x, hxM⟩ : M) f : M) : N) ∈ O
    push_cast
    rw [hev]; exact h2

end Subfield

section SubfieldIG

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- **Inertially generated subfields.**  Inside `N ∈ 𝒞`: if `N₀ ⊆ M` with `N₀` complete and
`K(x)` dense in `N₀`, and `M = N₀[y]` with `y` a root of a monic polynomial over `O ∩ K(x)` with
separable reduction, then `M` is inertially generated. -/
theorem isInertiallyGenerated_subfield (hN : IsGaussCompletion K N O) {x : N}
    (hx : IsGaussElement K O x) (N₀ : IntermediateField K N) (hxN₀ : x ∈ N₀)
    (hKxN₀ : IntermediateField.adjoin K {x} ≤ N₀)
    (hdense : ∀ z ∈ N₀, ∀ ε : N, ε ≠ 0 → ∃ w ∈ IntermediateField.adjoin K {x}, (z - w) / ε ∈ O)
    (hc : IsRankOneComplete (O.comap (algebraMap N₀ N))) {y : N} (hyO : y ∈ O) (μ : O[X])
    (hμm : μ.Monic) (hμc : ∀ i, ((μ.coeff i : O) : N) ∈ IntermediateField.adjoin K {x})
    (hμy : aeval y μ = 0) (hsep : (μ.map (residue O)).Separable)
    (M : IntermediateField K N) (hN₀M : N₀ ≤ M) (hyM : y ∈ M) (d : ℕ)
    (hspan : ∀ z ∈ M, ∃ n : ℕ → N, (∀ i, n i ∈ N₀) ∧ z = ∑ i ∈ Finset.range d, n i * y ^ i) :
    IsInertiallyGenerated K M (O.comap (algebraMap M N)) := by
  classical
  set OM := O.comap (algebraMap M N)
  have hmemM : ∀ z : M, z ∈ OM ↔ (z : N) ∈ O := fun z => Iff.rfl
  have hxM : x ∈ M := hN₀M hxN₀
  set xM : M := ⟨x, hxM⟩
  set yM : M := ⟨y, hyM⟩
  have hKxM : ∀ w ∈ IntermediateField.adjoin K {x}, w ∈ M := fun w hw => hN₀M (hKxN₀ hw)
  -- `N₀` inside `M`
  set N₀M := N₀.comap M.val
  have hN₀Mmem : ∀ z : M, z ∈ N₀M ↔ (z : N) ∈ N₀ := fun z => Iff.rfl
  have hxN₀M : xM ∈ N₀M := hxN₀
  have hKxN₀M : IntermediateField.adjoin K {xM} ≤ N₀M := by
    rw [IntermediateField.adjoin_simple_le_iff]; exact hxN₀M
  have hdenseM : ∀ z ∈ N₀M, ∀ ε : M, ε ≠ 0 →
      ∃ w ∈ IntermediateField.adjoin K {xM}, (z - w) / ε ∈ OM := by
    intro z hz ε hε
    obtain ⟨w, hw, hzw⟩ := hdense (z : N) hz (ε : N) (fun h => hε (Subtype.ext h))
    refine ⟨⟨w, hKxM w hw⟩, mem_adjoin_comap M hxM hw _, ?_⟩
    change (((z - ⟨w, hKxM w hw⟩) / ε : M) : N) ∈ O
    push_cast
    exact hzw
  let e : N₀ ≃+* N₀M :=
    { toFun := fun z => ⟨⟨z, hN₀M z.property⟩, z.property⟩
      invFun := fun z => ⟨(z : M), z.property⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hcM : IsRankOneComplete (OM.comap (algebraMap N₀M M)) :=
    hc.of_ringEquiv e fun z => Iff.rfl
  have hgenM : IntermediateField.adjoin N₀M {yM} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨n, hn, hz⟩ := hspan z z.property
    have hz' : z = ∑ i ∈ Finset.range d, (⟨n i, hN₀M (hn i)⟩ : M) * yM ^ i :=
      Subtype.ext (by rw [hz]; push_cast; rfl)
    rw [hz']
    refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_
      (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
    exact IntermediateField.algebraMap_mem _ (⟨⟨n i, hN₀M (hn i)⟩, hn i⟩ : N₀M)
  -- the polynomial over `OM`
  set ψ : OM →+* O := (algebraMap M N).restrict OM O.toSubring fun _ h => h
  obtain ⟨μM, hμM, -, hμMm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts (f := ψ) μ).2 fun n =>
      ⟨⟨⟨(μ.coeff n : N), hKxM _ (hμc n)⟩, (μ.coeff n).property⟩, rfl⟩) hμm
  have hμMcoe : ∀ i, (((μM.coeff i : OM) : M) : N) = μ.coeff i := fun i => by
    rw [← hμM, coeff_map]; rfl
  have hμMc : ∀ i, ((μM.coeff i : OM) : M) ∈ IntermediateField.adjoin K {xM} := by
    intro i
    have := mem_adjoin_comap M hxM (hμc i) (hKxM _ (hμc i))
    convert this using 1
    exact Subtype.ext (hμMcoe i)
  have hμMy : aeval yM μM = 0 := by
    apply Subtype.val_injective
    have : ((aeval yM μM : M) : N) = aeval y μ := by
      rw [← hμM, aeval_def, aeval_def, eval₂_map]
      change (M.val : M →+* N) (eval₂ _ _ _) = _
      rw [hom_eval₂]
      rfl
    rw [this, hμy]; rfl
  have hsepM : (μM.map (residue OM)).Separable :=
    separable_map_residue_comap (algebraMap M N) hμM hsep
  -- `M ∈ 𝒞`
  obtain ⟨π₀, D₀⟩ := exists_rankOneData hc
  let : Algebra N₀ M := (IntermediateField.inclusion hN₀M).toAlgebra
  have hsmul : ∀ (a : N₀) (z : M), ((a • z : M) : N) = (a : N) * (z : N) := fun _ _ => rfl
  have hfin : FiniteDimensional N₀ M := by
    refine Module.finite_def.2 ⟨Finset.univ.image fun i : Fin d => yM ^ (i : ℕ), ?_⟩
    rw [eq_top_iff, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    intro z _
    obtain ⟨n, hn, hz⟩ := hspan z z.property
    have hz' : z = ∑ i : Fin d, (⟨n i, hn i⟩ : N₀) • yM ^ (i : ℕ) := by
      apply Subtype.ext
      rw [hz, Finset.sum_range (fun i => n i * y ^ i)]
      push_cast
      rfl
    rw [hz']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcompl : IsRankOneComplete OM :=
    D₀.isRankOneComplete_of_comap (E := M) OM (by ext; rfl)
  have hM𝒞 : IsGaussCompletion K M OM := by
    refine ⟨hcompl, fun z hz => ?_, ?_⟩
    · obtain ⟨c, hc0, h1, h2⟩ := hN.value_eq (z : N) (fun h => hz (Subtype.ext h))
      refine ⟨c, hc0, ?_, ?_⟩
      · change ((z / algebraMap K M c : M) : N) ∈ O
        push_cast; exact h1
      · change ((algebraMap K M c / z : M) : N) ∈ O
        push_cast; exact h2
    refine ⟨{xM, yM}, xM, IntermediateField.subset_adjoin K _ (by simp), hx.restrict M hxM,
      fun z hz => ?_, fun z ε hε => ?_⟩
    · refine isAlgebraic_of_isAlgebraic_adjoin_of_forall (fun w hw => ?_) hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact isAlgebraic_algebraMap
          (⟨xM, IntermediateField.mem_adjoin_simple_self K xM⟩ : IntermediateField.adjoin K {xM})
      · refine isAlgebraic_of_aeval_eq_zero (hμMm.map (algebraMap OM M)) ?_ fun i => ?_
        · rw [aeval_map_algebraMap]; exact hμMy
        · rw [coeff_map]
          exact isAlgebraic_algebraMap
            (⟨((μM.coeff i : OM) : M), hμMc i⟩ : IntermediateField.adjoin K {xM})
    · have hε' : (ε : N) ≠ 0 := fun h => hε (Subtype.ext h)
      obtain ⟨c, hc0, -, h2⟩ := hN.value_eq (ε : N) hε'
      have hc0' : algebraMap K N c ≠ 0 := (_root_.map_ne_zero _).2 hc0
      obtain ⟨n, hn, hz⟩ := hspan z z.property
      have happ : ∀ i, ∃ w ∈ IntermediateField.adjoin K {x}, (n i - w) / algebraMap K N c ∈ O :=
        fun i => hdense (n i) (hn i) _ hc0'
      choose w hw hwc using happ
      refine ⟨∑ i ∈ Finset.range d, (⟨w i, hKxM _ (hw i)⟩ : M) * yM ^ i, ?_, ?_⟩
      · refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_
          (pow_mem (IntermediateField.subset_adjoin K _ (by simp)) _)
        refine IntermediateField.adjoin.mono K {xM} _ (by simp) ?_
        exact mem_adjoin_comap M hxM (hw i) _
      · change (((z - ∑ i ∈ Finset.range d, (⟨w i, hKxM _ (hw i)⟩ : M) * yM ^ i) / ε : M) : N) ∈ O
        push_cast
        have : ((z : N) - ∑ i ∈ Finset.range d, w i * y ^ i) / (ε : N) =
            (∑ i ∈ Finset.range d, (n i - w i) / algebraMap K N c * y ^ i) *
              (algebraMap K N c / ε) := by
          rw [hz, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp
        rw [this]
        refine O.mul_mem _ _ (Subring.sum_mem O.toSubring fun i _ =>
          O.mul_mem _ _ (hwc i) (O.pow_mem hyO _)) h2
  exact isInertiallyGenerated_of_gen' hM𝒞 (hx.restrict M hxM) N₀M hxN₀M hKxN₀M hdenseM hcM
    hgenM μM hμMm hμMc hμMy hsepM

end SubfieldIG

section Main

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- **Kuhlmann 2010, Lemma 5.5, residue-transcendental case.**  Every member of `𝒞` over
an algebraically closed `K` is inertially generated.  (Lift a separating transcendental `ξ` of
`κ(N)/k̄` to a Gauss element `x`, let `N₀` be the closure of `K(x)` (complete, `N/N₀` finite since
`K(s)` is dense and finite over `K(x)`), lift a primitive element of `κ(N)/k̄(ξ)` by Hensel to
`y`; `M = N₀(y)` is inertially generated and `N/M` is immediate, so `N = M` by
`IsInertiallyGenerated.finrank_eq_one_of_immediate`.) -/
theorem IsGaussCompletion.isInertiallyGenerated [IsAlgClosed K] (hN : IsGaussCompletion K N O) :
    IsInertiallyGenerated K N O := by
  classical
  obtain ⟨s, t, hts, ht, halg, hdense⟩ := hN.dense_gauss
  obtain ⟨ϖ, D⟩ := exists_rankOneData hN.complete
  have hϖv : O.valuation ϖ < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 D.mem) fun h => D.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  set kb := resSubfield K O
  have : IsAlgClosed kb := isAlgClosed_resSubfield
  set F := IntermediateField.adjoin K (s : Set N)
  -- a separating transcendental `ξ` and a primitive element `η`
  have hκ := hN.isFunctionField_residueField
  obtain ⟨ξ, hξtr, hξsep⟩ := hκ.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have hξfin := hκ.finiteDimensional_adjoin hξtr
  set Lξ := IntermediateField.adjoin kb {ξ}
  obtain ⟨η, hη⟩ := Field.exists_primitive_element Lξ (ResidueField O)
  -- the Gauss element `x`
  obtain ⟨x, hxF, hxO, hxξ⟩ := exists_residue_eq_of_dense hdense D ξ
  have hx : IsGaussElement K O x := isGaussElement_of_transcendental hxO (by rw [hxξ]; exact hξtr)
  -- `N₀`, the closure of `K(x)`
  set T := (IntermediateField.adjoin K {x}).toSubalgebra.toSubring
  have hπ : ∃ π : N, π ≠ 0 ∧ O.valuation π < 1 := ⟨ϖ, D.ne_zero, hϖv⟩
  have hinv : ∀ r ∈ T, r ≠ 0 → IsDenseIn O T r⁻¹ := fun r hr _ =>
    isDenseIn_of_mem (IntermediateField.inv_mem _ hr)
  set N₀ := (denseSubfield O T hπ hinv).toIntermediateField (K := K) (fun c =>
    isDenseIn_of_mem ((IntermediateField.adjoin K {x}).algebraMap_mem c))
  have hKxN₀ : IntermediateField.adjoin K {x} ≤ N₀ := fun w hw => isDenseIn_of_mem hw
  have hxN₀ : x ∈ N₀ := hKxN₀ (IntermediateField.mem_adjoin_simple_self K x)
  have hdense₀ : ∀ z ∈ N₀, ∀ ε : N, ε ≠ 0 →
      ∃ w ∈ IntermediateField.adjoin K {x}, (z - w) / ε ∈ O := by
    intro z hz ε hε
    obtain ⟨r, hr, hzr⟩ := hz ε hε
    refine ⟨r, hr, ?_⟩
    rw [← O.valuation_le_one_iff, map_div₀,
      div_le_one₀ (pos_iff_ne_zero.2 ((_root_.map_ne_zero _).2 hε))]
    exact hzr
  -- completeness of `N₀`
  obtain ⟨c₀, hc₀, h1, h2⟩ := hN.value_eq ϖ D.ne_zero
  set ϖ₀ := algebraMap K N c₀
  have hϖ₀0 : ϖ₀ ≠ 0 := (_root_.map_ne_zero _).2 hc₀
  have D₀ : RankOneData O ϖ₀ := by
    have := D.mul_unit (u := ϖ₀ / ϖ) (div_ne_zero hϖ₀0 D.ne_zero) h2 (by rw [inv_div]; exact h1)
    rwa [mul_div_cancel₀ _ D.ne_zero] at this
  have hϖ₀N₀ : ϖ₀ ∈ N₀ := hKxN₀ (IntermediateField.algebraMap_mem _ c₀)
  have hϖ₀v : O.valuation ϖ₀ < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 D₀.mem) fun h => D₀.inv_notMem ?_
    rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
  have hclosed : ∀ z : N, z ∈ O → (∀ n : ℕ, ∃ w ∈ N₀, ∃ y ∈ O, z - w = ϖ₀ ^ n * y) →
      z ∈ N₀ := by
    intro z _ hz ε hε
    obtain ⟨m, hm⟩ := D₀.exists_pow_le hϖ₀v hε
    obtain ⟨w, hw, y, hy, hzw⟩ := hz m
    obtain ⟨r, hr, hwr⟩ := hw ε hε
    refine ⟨r, hr, ?_⟩
    have : z - r = (z - w) + (w - r) := by ring
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hwr)
    rw [hzw, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hm
  have DN₀ := D₀.comap_of_closed N₀ hϖ₀N₀ hclosed
  have hc₀ : IsRankOneComplete (O.comap (algebraMap N₀ N)) := DN₀.isRankOneComplete
  -- `N/N₀` is finite
  have htr : Transcendental K t := fun ⟨f, hf0, hf⟩ => (ht.2 f hf0).1 hf
  have hFfun := (isFunctionFieldOneVar_adjoin s hts htr halg).isFunctionField
  set x' : F := ⟨x, hxF⟩
  have hx'tr : Transcendental K x' := by
    rw [← transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective F N)]
    exact fun ⟨f, hf0, hf⟩ => (hx.2 f hf0).1 hf
  have hFx := hFfun.finiteDimensional_adjoin hx'tr
  have hsint : ∀ z ∈ (s : Set N), IsIntegral N₀ z := by
    intro z hz
    set z' : F := ⟨z, IntermediateField.subset_adjoin K _ hz⟩
    have hz'int : IsIntegral (IntermediateField.adjoin K {x'}) z' :=
      Algebra.IsIntegral.isIntegral z'
    have hmem : ∀ r : IntermediateField.adjoin K {x'}, ((r : F) : N) ∈ N₀ := by
      intro r
      apply hKxN₀
      have : ((r : F) : N) ∈ (IntermediateField.adjoin K {x'}).map F.val := ⟨r, r.property, rfl⟩
      rwa [IntermediateField.adjoin_map, Set.image_singleton] at this
    let φ : IntermediateField.adjoin K {x'} →+* N₀ :=
      ((F.val : F →+* N).comp (algebraMap (IntermediateField.adjoin K {x'}) F)).codRestrict
        N₀.toSubalgebra.toSubring hmem
    exact IsIntegral.map_of_comp_eq φ (F.val : F →+* N) (RingHom.ext fun r => rfl) hz'int
  set Z := IntermediateField.adjoin N₀ (s : Set N)
  have hZfin : FiniteDimensional N₀ Z := IntermediateField.finiteDimensional_adjoin hsint
  have hZc := DN₀.isRankOneComplete_of_comap (E := Z) (O.comap (algebraMap Z N)) rfl
  obtain ⟨πZ, DZ⟩ := exists_rankOneData hZc
  have hFZ : ∀ w ∈ F, w ∈ Z := by
    intro w hw
    have hle : F ≤ Z.restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin N₀ _ hz
    exact hle hw
  have hZtop : Z = ⊤ := eq_top_of_dense D Z DZ fun z ε hε => by
    obtain ⟨w, hw, h⟩ := hdense z ε hε
    exact ⟨w, hFZ w hw, h⟩
  have hfinN : FiniteDimensional N₀ N := by
    rw [hZtop] at hZfin
    exact (IntermediateField.topEquiv (F := N₀) (E := N)).toLinearEquiv.finiteDimensional
  -- the polynomial `μ` lifting the minimal polynomial of `η`
  have hηint : IsIntegral Lξ η := Algebra.IsIntegral.isIntegral η
  set μb := minpoly Lξ η
  have hμbm : μb.Monic := minpoly.monic hηint
  have hμbsep : μb.Separable := Algebra.IsSeparable.isSeparable Lξ η
  set d := μb.natDegree
  have hcoef : ∀ j, ∃ a ∈ IntermediateField.adjoin K {x}, ∃ ha : a ∈ O,
      residue O ⟨a, ha⟩ = (μb.coeff j : ResidueField O) := by
    intro j
    apply exists_residue_eq_of_mem_adjoin hxO
    rw [hxξ]; exact (μb.coeff j).property
  choose a haKx haO hares using hcoef
  set R : O[X] := ∑ j ∈ Finset.range d, Polynomial.C (⟨a j, haO j⟩ : O) * X ^ j with hRdef
  set μ : O[X] := X ^ d + R with hμdef
  have hRcoeff : ∀ j, R.coeff j = if j < d then (⟨a j, haO j⟩ : O) else 0 := by
    intro j
    rw [hRdef, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hRdeg : R.degree < (X ^ d : O[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2
      fun i hi => lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_)
    exact_mod_cast Finset.mem_range.1 hi
  have hμm : μ.Monic := (monic_X_pow d).add_of_left hRdeg
  have hμcoeff : ∀ j, μ.coeff j = if j = d then 1 else if j < d then (⟨a j, haO j⟩ : O) else 0 := by
    intro j
    rw [hμdef, coeff_add, coeff_X_pow, hRcoeff]
    by_cases hj : j = d
    · subst hj; simp
    · simp [hj]
  have hμres : μ.map (residue O) = μb.map (algebraMap Lξ (ResidueField O)) := by
    ext j
    rw [coeff_map, coeff_map, hμcoeff]
    by_cases hj : j = d
    · subst hj
      simp only [↓reduceIte, map_one]
      rw [show μb.coeff μb.natDegree = 1 from hμbm, map_one]
    · simp only [hj, ↓reduceIte]
      by_cases hjd : j < d
      · simp only [hjd, ↓reduceIte]; rw [hares]; rfl
      · simp only [hjd, ↓reduceIte, map_zero]
        rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hμsep : (μ.map (residue O)).Separable := by rw [hμres]; exact hμbsep.map
  have hμc : ∀ i, ((μ.coeff i : O) : N) ∈ IntermediateField.adjoin K {x} := by
    intro i
    rw [hμcoeff]
    split_ifs
    · exact one_mem _
    · exact haKx i
    · exact zero_mem _
  -- Hensel: the root `y`
  have := henselianLocalRing_of_isRankOneComplete O hN.complete
  obtain ⟨y₀, hy₀⟩ := residue_surjective η
  have hres_eval : ∀ (f : O[X]) (w : O), residue O (f.eval w) =
      (f.map (residue O)).eval (residue O w) := fun f w => by rw [eval_map, eval₂_hom]
  have hη0 : aeval η μb = 0 := minpoly.aeval Lξ η
  obtain ⟨yO, hroot, hyy₀⟩ := HenselianLocalRing.is_henselian μ hμm y₀
    (by
      rw [← residue_eq_zero_iff, hres_eval, hμres, hy₀, eval_map_algebraMap]
      exact hη0)
    (by
      rw [← residue_ne_zero_iff_isUnit, hres_eval, ← derivative_map, hμres, hy₀,
        derivative_map, eval_map_algebraMap]
      exact hμbsep.aeval_derivative_ne_zero hη0)
  set y : N := (yO : N)
  have hyη : residue O yO = η := by
    rw [← hy₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hyy₀
  have hμy : aeval y μ = 0 := by
    have h := aeval_algHom_apply (Algebra.ofId O N) yO μ
    rw [coe_aeval_eq_eval, hroot.eq_zero, map_zero] at h
    exact h
  -- `M = N₀(y)`
  have hyint : IsIntegral N₀ y := by
    obtain ⟨μ₀, hμ₀, -, hμ₀m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap N₀ N) (μ.map (algebraMap O N))).2
        fun n => ⟨⟨(μ.coeff n : N), hKxN₀ (hμc n)⟩, by rw [coeff_map]; rfl⟩) (hμm.map _)
    refine ⟨μ₀, hμ₀m, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap N, hμ₀, aeval_map_algebraMap]
    exact hμy
  set A := IntermediateField.adjoin N₀ {y}
  set pb := IntermediateField.adjoin.powerBasis hyint with hpbdef
  set M := A.restrictScalars K
  have hN₀M : N₀ ≤ M := fun z hz => A.algebraMap_mem ⟨z, hz⟩
  have hyM : y ∈ M := IntermediateField.mem_adjoin_simple_self N₀ y
  have hspan : ∀ z ∈ M, ∃ n : ℕ → N, (∀ i, n i ∈ N₀) ∧
      z = ∑ i ∈ Finset.range pb.dim, n i * y ^ i := by
    intro z hz
    set zA : A := ⟨z, hz⟩
    have hrepr := congrArg (fun w : A => (w : N)) (pb.basis.sum_repr zA)
    simp only [AddSubmonoidClass.coe_finsetSum] at hrepr
    refine ⟨fun i => if h : i < pb.dim then ((pb.basis.repr zA ⟨i, h⟩ : N₀) : N) else 0,
      fun i => by dsimp only; split_ifs; exacts [(pb.basis.repr zA _).property, zero_mem _], ?_⟩
    rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < pb.dim then
      ((pb.basis.repr zA ⟨i, h⟩ : N₀) : N) else 0) * y ^ i)]
    change (zA : N) = _
    rw [← hrepr]
    have hgen : ((pb.gen : A) : N) = y := by
      rw [hpbdef, IntermediateField.adjoin.powerBasis_gen]
      rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, PowerBasis.coe_basis]
    rw [IntermediateField.coe_smul, IntermediateField.coe_pow, hgen, Algebra.smul_def]
    rfl
  have hMig := isInertiallyGenerated_subfield hN hx N₀ hxN₀ hKxN₀ hdense₀ hc₀ yO.property μ hμm hμc hμy
    hμsep M hN₀M hyM pb.dim hspan
  -- `N/M` is finite and immediate
  let : Algebra N₀ M := (IntermediateField.inclusion hN₀M).toAlgebra
  have : IsScalarTower N₀ M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfinM : FiniteDimensional M N := Module.Finite.of_restrictScalars_finite N₀ M N
  have himm : ∀ w ∈ O, ∃ a ∈ O.comap (algebraMap M N),
      O.valuation (w - algebraMap M N a) < 1 := by
    intro w hw
    have hρ : residue O ⟨w, hw⟩ ∈ IntermediateField.adjoin Lξ {η} := by rw [hη]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hηint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hρ
    obtain ⟨P, hP⟩ := hρ
    have hb : ∀ i, ∃ b ∈ IntermediateField.adjoin K {x}, ∃ hb : b ∈ O,
        residue O ⟨b, hb⟩ = (P.coeff i : ResidueField O) := fun i =>
      exists_residue_eq_of_mem_adjoin hxO (by rw [hxξ]; exact (P.coeff i).property)
    choose b hbKx hbO hbres using hb
    set a := ∑ i ∈ Finset.range (P.natDegree + 1), b i * y ^ i
    have haM : a ∈ M :=
      M.sum_mem fun i _ => M.mul_mem (hN₀M (hKxN₀ (hbKx i))) (pow_mem hyM _)
    have haO : a ∈ O :=
      Subring.sum_mem O.toSubring fun i _ => O.mul_mem _ _ (hbO i) (O.pow_mem yO.property _)
    refine ⟨⟨a, haM⟩, haO, ?_⟩
    change O.valuation (w - a) < 1
    have hres : residue O ⟨a, haO⟩ = residue O ⟨w, hw⟩ := by
      rw [← hP]
      change _ = aeval η P
      rw [aeval_eq_sum_range]
      have : (⟨a, haO⟩ : O) = ∑ i ∈ Finset.range (P.natDegree + 1),
          (⟨b i, hbO i⟩ : O) * yO ^ i := by
        apply Subtype.ext; push_cast; rfl
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hyη, hbres, Algebra.smul_def]
      rfl
    have h0 : residue O (⟨w, hw⟩ - ⟨a, haO⟩) = 0 := by rw [map_sub, hres, sub_self]
    rw [residue_eq_zero_iff, O.valuation_lt_one_iff] at h0
    exact h0
  have h1 := hMig.finrank_eq_one_of_immediate N O rfl himm
  have hMtop : M = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.1 h1
  have hgenN : IntermediateField.adjoin N₀ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have : z ∈ M := by rw [hMtop]; trivial
    exact this
  exact isInertiallyGenerated_of_gen' hN hx N₀ hxN₀ hKxN₀ hdense₀ hc₀ hgenN μ hμm hμc hμy hμsep

end Main

end DartLean
