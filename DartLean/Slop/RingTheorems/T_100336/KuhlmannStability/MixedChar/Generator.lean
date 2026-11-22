module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.Representatives

@[expose] public section

/-!
# The residue generator over `K₀(x)` (Kuhlmann 2010, Lemma 4.11)

Mixed-characteristic version of `exists_residue_generator` (equal characteristic): for `N`
inertially generated
over `K` (`N/N₀` unramified, `K(x)` dense in `N₀`) and a subfield `K₀ ⊆ K` with the residues of
`K`, there is `y ∈ O`, a root of a monic `μ` over `F = K₀(x)` with integral coefficients, whose
degree is the degree of the residue of `y` over `κ(N₀)` (so the powers `yⁱ`, `i < deg μ`, are
residually independent over `F`), every residue class of `O` contains some `Σ_{i<deg μ} aᵢ yⁱ`
with `aᵢ ∈ F ∩ O`, and `O` is spanned by the powers of `y` over `N₀` (Nakayama).

Unlike in equal characteristic, `F` is not inside `O` (so not isomorphic to `κ(N₀)`); the
coefficients of `μ` are
lifted residue by residue.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

variable {K N : Type u} [Field K] [Field N] [Algebra K N] {O : ValuationSubring N}

/-- **Lifting a residue generator over `K₀(x)`** (Kuhlmann 2010, proof of Lemma 4.11). -/
theorem exists_residue_generator' (hN : IsInertiallyGenerated K N O) {K₀ : Subfield N}
    (hK₀R : K₀ ≤ (algebraMap K N).fieldRange)
    (hK₀lift : ∀ c : K, O.valuation (algebraMap K N c) ≤ 1 →
      ∃ d ∈ K₀, O.valuation (algebraMap K N c - d) < 1) :
    ∃ (x : N) (N₀ : IntermediateField K N), IsGaussElement K O x ∧ x ∈ N₀ ∧
      (∀ z ∈ N₀, ∀ ε : N, ε ≠ 0 →
        ∃ w ∈ IntermediateField.adjoin K {x}, O.valuation (z - w) ≤ O.valuation ε) ∧
      ∃ (y : N) (μ : (IntermediateField.adjoin K₀ {x}).toSubfield[X]), y ∈ O ∧ μ.Monic ∧
        (∀ i, ((μ.coeff i : (IntermediateField.adjoin K₀ {x}).toSubfield) : N) ∈ O) ∧
        aeval y μ = 0 ∧
        (∀ a : ℕ → N, (∀ i ∈ Finset.range μ.natDegree,
            a i ∈ IntermediateField.adjoin K₀ {x} ∧ O.valuation (a i) ≤ 1) →
          O.valuation (∑ i ∈ Finset.range μ.natDegree, a i * y ^ i) < 1 →
            ∀ i ∈ Finset.range μ.natDegree, O.valuation (a i) < 1) ∧
        (∀ z ∈ O, ∃ a : ℕ → N, (∀ i, a i ∈ IntermediateField.adjoin K₀ {x} ∧ a i ∈ O) ∧
          O.valuation (z - ∑ i ∈ Finset.range μ.natDegree, a i * y ^ i) < 1) ∧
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
  -- the field `F = K₀(x)` inside `N₀`
  set F := (IntermediateField.adjoin K₀ {x}).toSubfield with hF
  have hFN₀ : ∀ z ∈ F, z ∈ N₀ := by
    intro z hz
    have hle : IntermediateField.adjoin K₀ {x} ≤ (N₀.toSubfield).toIntermediateField
        (K := K₀) (fun c => by
      obtain ⟨a, ha⟩ := hK₀R c.property
      change (c : N) ∈ N₀
      rw [← ha]; exact N₀.algebraMap_mem a) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hxN₀
    exact hle hz
  have hval₀ : ∀ t : O₀, O₀.valuation (t : N₀) < 1 ↔ O.valuation ((t : N₀) : N) < 1 :=
    fun t => (valuation_algebraMap_lt_one_iff (O := O₀) (W := O) rfl).symm
  -- residues of `O₀` come from `F ∩ O`
  have hresF : ∀ a : O₀, ∃ w ∈ F, ∃ hw : w ∈ O,
      residue O ⟨w, hw⟩ = algebraMap (ResidueField O₀) (ResidueField O) (residue O₀ a) := by
    intro a
    set z₀ : N := ((a : N₀) : N)
    have hz₀ : O.valuation z₀ ≤ 1 := (O.valuation_le_one_iff _).2 a.property
    obtain ⟨w₀, hw₀, hzw₀⟩ := hdense' z₀ (a : N₀).property ϖ D.ne_zero
    have hw₀v : O.valuation w₀ ≤ 1 := by
      have : w₀ = z₀ - (z₀ - w₀) := by ring
      rw [this]
      exact O.valuation.map_sub_le hz₀ (hzw₀.trans hϖv.le)
    obtain ⟨w, hwF, hww⟩ := exists_mem_adjoin_sub_lt hx hK₀lift hw₀ hw₀v
    have hzw : O.valuation (z₀ - w) < 1 := by
      have : z₀ - w = (z₀ - w₀) + (w₀ - w) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hzw₀ hϖv) hww)
    have hwO : w ∈ O := by
      have : w = z₀ - (z₀ - w) := by ring
      rw [this]
      exact O.sub_mem ((O.valuation_le_one_iff _).1 hz₀) ((O.valuation_le_one_iff _).1 hzw.le)
    refine ⟨w, hwF, hwO, ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    refine (Ideal.Quotient.eq).2 ?_
    rw [O.valuation_lt_one_iff]
    change O.valuation (w - z₀) < 1
    rw [← neg_sub, Valuation.map_neg]
    exact hzw
  have hresF' : ∀ c : ResidueField O₀, ∃ w ∈ F, ∃ hw : w ∈ O,
      residue O ⟨w, hw⟩ = algebraMap (ResidueField O₀) (ResidueField O) c := by
    intro c
    obtain ⟨a, rfl⟩ := residue_surjective c
    exact hresF a
  choose wl hwlF hwlO hwl using hresF'
  -- primitive element of the separable residue extension and its Hensel lift
  obtain ⟨yb, hyb⟩ := Field.exists_primitive_element (ResidueField O₀) (ResidueField O)
  have hybint : IsIntegral (ResidueField O₀) yb := Algebra.IsIntegral.isIntegral yb
  set μ₀ := minpoly (ResidueField O₀) yb with hμ₀
  have hμ₀m : μ₀.Monic := minpoly.monic hybint
  have hsep : μ₀.Separable := Algebra.IsSeparable.isSeparable (ResidueField O₀) yb
  set m := μ₀.natDegree with hm
  set cF : ℕ → F := fun i => ⟨wl (μ₀.coeff i), hwlF _⟩
  set cO : ℕ → O := fun i => ⟨wl (μ₀.coeff i), hwlO _⟩
  set μ : F[X] := X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (cF i) * X ^ i with hμ
  set μO : O[X] := X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (cO i) * X ^ i with hμO
  have hdeglt : ∀ {R : Type u} [CommRing R] [Nontrivial R] (c : ℕ → R),
      (∑ i ∈ Finset.range m, Polynomial.C (c i) * X ^ i).degree < (X ^ m : R[X]).degree := by
    intro R _ _ c
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.1 hi
  have hμm : μ.Monic := (monic_X_pow m).add_of_left (hdeglt _)
  have hμOm : μO.Monic := (monic_X_pow m).add_of_left (hdeglt _)
  have hμdeg : μ.natDegree = m := by
    rw [hμ, natDegree_add_eq_left_of_degree_lt (hdeglt _), natDegree_X_pow]
  have hμcoef : ∀ i, ((μ.coeff i : F) : N) ∈ O := by
    intro i
    rw [hμ, coeff_add, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow, coeff_X_pow]
    rw [Finset.sum_ite_eq]
    push_cast
    refine O.add_mem _ _ ?_ ?_
    · split_ifs <;> simp [O.one_mem, O.zero_mem]
    · split_ifs
      · exact hwlO _
      · simp [O.zero_mem]
  have hμOres : μO.map (residue O) = μ₀.map (algebraMap (ResidueField O₀) (ResidueField O)) := by
    conv_rhs => rw [hμ₀m.as_sum]
    simp only [hμO, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwl]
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
  have hyroot : aeval y μ = 0 := by
    have := congrArg Subtype.val hy₁root.eq_zero
    simp only [hμO, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
    push_cast at this
    rw [hμ, map_add, map_pow, aeval_X, map_sum]
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]
    rfl
  have hlift : ∀ z ∈ O, ∃ a : ℕ → N, (∀ i, a i ∈ IntermediateField.adjoin K₀ {x} ∧ a i ∈ O) ∧
      O.valuation (z - ∑ i ∈ Finset.range μ.natDegree, a i * y ^ i) < 1 := by
    intro z hz
    have htop : residue O ⟨z, hz⟩ ∈ (IntermediateField.adjoin (ResidueField O₀) {yb}) := by
      rw [hyb]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hybint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at htop
    obtain ⟨q₀, hq₀⟩ := htop
    set q₁ := q₀ %ₘ μ₀
    have hq₁ : aeval yb q₁ = aeval yb q₀ :=
      aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _)
    have hq₁deg : q₁.natDegree < m := natDegree_modByMonic_lt _ hμ₀m (minpoly.ne_one _ _)
    refine ⟨fun i => wl (q₁.coeff i), fun i => ⟨hwlF _, hwlO _⟩, ?_⟩
    rw [hμdeg]
    have hO' : (∑ i ∈ Finset.range m, wl (q₁.coeff i) * y ^ i) ∈ O :=
      Subring.sum_mem O.toSubring fun i _ => O.mul_mem _ _ (hwlO _) (O.pow_mem y₁.property _)
    have hres : residue O ⟨_, hO'⟩ = residue O ⟨z, hz⟩ := by
      have : (⟨_, hO'⟩ : O) = ∑ i ∈ Finset.range m, (⟨wl (q₁.coeff i), hwlO _⟩ : O) * y₁ ^ i := by
        apply Subtype.ext; push_cast; rfl
      rw [this, map_sum]
      simp_rw [map_mul, map_pow, hwl, hy₁res]
      rw [← hq₀]
      change _ = aeval yb q₀
      rw [← hq₁, aeval_eq_sum_range' hq₁deg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
    have := (Ideal.Quotient.eq).1 hres
    rw [O.valuation_lt_one_iff] at this
    rw [← Valuation.map_neg, neg_sub]
    exact this
  refine ⟨y, μ, y₁.property, hμm, hμcoef, hyroot, ?_, hlift, ?_⟩
  · -- residual independence
    intro a ha hlt i hi
    rw [hμdeg] at ha hlt hi
    have hdeg : m ≤ (minpoly (ResidueField O₀) (residue O ⟨y, y₁.property⟩)).natDegree := by
      rw [show (⟨y, y₁.property⟩ : O) = y₁ from rfl, hy₁res]
    let c : Fin m → N₀ := fun j => ⟨a j, hFN₀ _ (ha j (Finset.mem_range.2 j.isLt)).1⟩
    have := residually_independent_of_minpoly (O := O₀) (W := O) hOW y₁.property hdeg c
      (fun j => by
        rw [← valuation_algebraMap_le_one_iff (O := O₀) (W := O) rfl]
        exact (ha j (Finset.mem_range.2 j.isLt)).2)
      (by
        convert hlt using 2
        exact Fin.sum_univ_eq_sum_range (fun j => a j * y ^ j) m)
      ⟨i, Finset.mem_range.1 hi⟩
    rw [← valuation_algebraMap_lt_one_iff (O := O₀) (W := O) rfl] at this
    exact this
  -- Nakayama: `O` is spanned by the powers of `y` over `O₀`
  have hspan : (⊤ : Submodule O₀ O) ≤ Submodule.span O₀ (Set.range fun i : ℕ => y₁ ^ i) := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal O₀)
      (Module.finite_def.1 inferInstance) (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge ?_
    intro z _
    obtain ⟨a, ha, hq⟩ := hlift z z.property
    have hqO : (∑ i ∈ Finset.range μ.natDegree, a i * y ^ i) ∈ O :=
      Subring.sum_mem O.toSubring fun i _ => O.mul_mem _ _ (ha i).2 (O.pow_mem y₁.property _)
    have hmem1 : (⟨_, hqO⟩ : O) ∈ Submodule.span O₀ (Set.range fun i : ℕ => y₁ ^ i) := by
      let aO₀ : ℕ → O₀ := fun i => ⟨⟨a i, hFN₀ _ (ha i).1⟩, (ha i).2⟩
      have : (⟨_, hqO⟩ : O) = ∑ i ∈ Finset.range μ.natDegree, aO₀ i • y₁ ^ i := by
        apply Subtype.ext
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def]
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

end DartLean
