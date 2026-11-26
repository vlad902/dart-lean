module

public import DartLean.Slop.Dimension.TwoStepFlatChain

@[expose] public section

/-!
# The Small–Stafford flat-dimension lemma (any ring)

Small–Stafford, *Homological properties of generic matrix rings*, Israel J. Math. **51** (1985),
Lemmas 3.2–3.3 and Theorem 3.4, prove infinite global dimension from the following configuration
of left ideals `I ≤ L` of a ring `S`:

* `0 → L → F → I → 0` with `F` flat (a syzygy of `I` is `L`), and `L` is not flat;
* `L / I ≅ ⊕_J S / L`, witnessed elementwise by a family `m : J → L`: `L · m_j ⊆ I`, the `m_j`
  span `L` modulo `I`, and `∑ r_j m_j ∈ I` forces every `r_j ∈ L`.

If `n + 1` were the least flat dimension bound of `L` (`n + 1 ≥ 1` as `L` is not flat), then
`fd (S/L) < n + 2`, hence `fd (⊕ S/L) < n + 2`, and `0 → I → L → ⊕ S/L → 0` gives `fd I < n + 1`,
whereas `0 → L → F → I → 0` gives `fd L < n` from that: a contradiction.  So
`weakGlobalDim S = ⊤` (`weakGlobalDim_eq_top_of_smallStafford`).

The direct-sum bound `hasFlatDimensionLT_finsupp` is the noncommutative version of
`FlatDimVNR.hasFlatDimensionLT_finsupp`, using `isFlat_finsupp_of_isFlat` (a direct sum of flat
modules is flat, by the equational criterion coordinatewise).
-/

universe u

open CategoryTheory

namespace DartLean

namespace SmallStafford

variable {S : Type u} [Ring S]

/-- **Direct sums of flat modules are flat** (any ring): a relation in `ι →₀ F` is trivial in each
of the finitely many coordinates it involves, and these trivial relations assemble. -/
theorem isFlat_finsupp_of_isFlat (ι : Type*) {F : Type*} [AddCommGroup F] [Module S F]
    (hF : IsFlat S F) : IsFlat S (ι →₀ F) := by
  classical
  intro l f x hx
  set T : Finset ι := Finset.univ.biUnion fun i ↦ (x i).support
  have hrel : ∀ t : T, ∑ i, f i • x i (t : ι) = 0 := fun t ↦ by
    simpa using congrArg (fun g : ι →₀ F ↦ g (t : ι)) hx
  choose k a y hxa ha using fun t : T ↦ hF (hrel t)
  refine isTrivialRelation_of_fintype (κ := Σ t : T, Fin (k t))
    (fun i tj ↦ a tj.1 i tj.2) (fun tj ↦ Finsupp.single (tj.1 : ι) (y tj.1 tj.2))
    (fun i ↦ ?_) (fun tj ↦ ha tj.1 tj.2)
  have hsupp : ∀ i, (x i).support ⊆ T := fun i t ht ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ht⟩
  rw [Fintype.sum_sigma]
  conv_lhs => rw [← Finsupp.sum_single (x i),
    Finsupp.sum_of_support_subset (x i) (hsupp i) _ fun t _ ↦ Finsupp.single_zero t,
    ← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show x i (t : ι) = ∑ j, a t i j • y t j from hxa t i, Finsupp.single_finsetSum]
  simp_rw [Finsupp.smul_single]

/-- **Direct sums** (any ring): `fd M < n` gives `fd (ι →₀ M) < n`. -/
theorem hasFlatDimensionLT_finsupp (ι : Type u) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module S M], HasFlatDimensionLT n (ModuleCat.of S M) →
      HasFlatDimensionLT n (ModuleCat.of S (ι →₀ M)) := by
  classical
  induction n with
  | zero =>
    intro M _ _ h
    have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp h
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  | succ n ih =>
    intro M _ _ h
    obtain ⟨F, f, hF, hf, hk⟩ := (hasFlatDimensionLT_succ_iff_ker n _).mp h
    have hk' := ih (LinearMap.ker f.hom) hk
    let g : (ι →₀ F) →ₗ[S] (ι →₀ M) := Finsupp.mapRange.linearMap f.hom
    let φ : (ι →₀ LinearMap.ker f.hom) →ₗ[S] (ι →₀ F) :=
      Finsupp.mapRange.linearMap (LinearMap.ker f.hom).subtype
    have hφ : Function.Injective φ :=
      Finsupp.mapRange_injective _ (map_zero _) Subtype.coe_injective
    have hrange : LinearMap.range φ = LinearMap.ker g := by
      rw [Finsupp.ker_mapRange, Finsupp.range_mapRange_linearMap _ (Submodule.ker_subtype _),
        Submodule.range_subtype]
    refine (hasFlatDimensionLT_succ_iff_ker n _).mpr ⟨ModuleCat.of S (ι →₀ F),
      ModuleCat.ofHom g, isFlat_finsupp_of_isFlat ι hF,
      Finsupp.mapRange_surjective _ (map_zero _) hf, ?_⟩
    exact hasFlatDimensionLT_of_iso n
      ((LinearEquiv.ofInjective φ hφ).trans (LinearEquiv.ofEq _ _ hrange)).toModuleIso hk'

/-- `id M⁺ < n + 1` gives `fd M < n + 1`. -/
theorem hasFlatDimensionLT_of_rightDual {M : Type u} [AddCommGroup M] [Module S M] (n : ℕ)
    (h : HasInjectiveDimensionLT (ModuleCat.of Sᵐᵒᵖ (RightDual S M)) (n + 1)) :
    HasFlatDimensionLT (n + 1) (ModuleCat.of S M) :=
  WeakGlobalDimFG.hasFlatDimensionLT_of_ext n _ fun _ _ e ↦
    e.eq_zero_of_hasInjectiveDimensionLT (n + 1) le_rfl

/-- The quotient by the kernel of `ψ : (J →₀ S/L) → L/I`. -/
noncomputable def sumMap (I L : Submodule S S) {J : Type*} (m : J → S) (hmL : ∀ j, m j ∈ L)
    (hK : ∀ ℓ ∈ L, ∀ j, ℓ * m j ∈ I) :
    (J →₀ S ⧸ L) →ₗ[S] L ⧸ I.comap L.subtype :=
  Finsupp.lsum ℕ fun j ↦ L.liftQ
    (LinearMap.toSpanSingleton S _ ((I.comap L.subtype).mkQ ⟨m j, hmL j⟩)) (by
      intro r hr
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact hK r hr j)

theorem sumMap_single (I L : Submodule S S) {J : Type*} (m : J → S) (hmL : ∀ j, m j ∈ L)
    (hK : ∀ ℓ ∈ L, ∀ j, ℓ * m j ∈ I) (j : J) (r : S) :
    sumMap I L m hmL hK (Finsupp.single j (Submodule.Quotient.mk r)) =
      (I.comap L.subtype).mkQ (r • ⟨m j, hmL j⟩) := by
  simp [sumMap]
  rfl

/-- `ψ ∘ (J →₀ S ↠ J →₀ S/L) = (L ↠ L/I) ∘ μ` with `μ c = ∑ c_j m_j`. -/
theorem sumMap_comp (I L : Submodule S S) {J : Type*} (m : J → S) (hmL : ∀ j, m j ∈ L)
    (hK : ∀ ℓ ∈ L, ∀ j, ℓ * m j ∈ I) :
    sumMap I L m hmL hK ∘ₗ Finsupp.mapRange.linearMap L.mkQ =
      (I.comap L.subtype).mkQ ∘ₗ Finsupp.linearCombination S (fun j ↦ (⟨m j, hmL j⟩ : L)) := by
  ext j
  simp [sumMap]

/-- `L / I ≅ ⊕_J S / L` under the three elementwise conditions. -/
theorem sumMap_bijective (I L : Submodule S S) {J : Type*} (m : J → S) (hmL : ∀ j, m j ∈ L)
    (hK : ∀ ℓ ∈ L, ∀ j, ℓ * m j ∈ I) (hS : L ≤ I ⊔ Submodule.span S (Set.range m))
    (hI : ∀ r : J →₀ S, (r.sum fun j a ↦ a * m j) ∈ I → ∀ j, r j ∈ L) :
    Function.Bijective (sumMap I L m hmL hK) := by
  classical
  set μ := Finsupp.linearCombination S (fun j ↦ (⟨m j, hmL j⟩ : L)) with hμ
  have hcomp := sumMap_comp I L m hmL hK
  have hμc : ∀ c : J →₀ S, ((μ c : L) : S) = c.sum fun j a ↦ a * m j := by
    intro c
    rw [hμ, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
    rfl
  have hev : ∀ c : J →₀ S, sumMap I L m hmL hK (Finsupp.mapRange.linearMap L.mkQ c) =
      (I.comap L.subtype).mkQ (μ c) := fun c ↦ LinearMap.congr_fun hcomp c
  have hmr : Function.Surjective (Finsupp.mapRange.linearMap (R := S) (M := S) (α := J) L.mkQ) :=
    Finsupp.mapRange_surjective _ (map_zero _) L.mkQ_surjective
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨c, rfl⟩ := hmr x
    rw [hev, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, hμc] at hx
    ext j
    simp [(Submodule.Quotient.mk_eq_zero L).mpr (hI c hx j)]
  · rintro x
    induction x using Submodule.Quotient.induction_on with
    | H ℓ =>
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hS ℓ.property)
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hz
    refine ⟨Finsupp.mapRange.linearMap L.mkQ c, ?_⟩
    rw [hev, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_sub, hμc]
    have : (c.sum fun j a ↦ a * m j) = z := by rw [← hc]; rfl
    rw [this, ← hyz]
    simpa using I.neg_mem hy

/-- **The Small–Stafford lemma.** -/
theorem weakGlobalDim_eq_top_of_smallStafford (I L : Submodule S S) (hIL : I ≤ L)
    {F : Type u} [AddCommGroup F] [Module S F] (hF : IsFlat S F) (p : F →ₗ[S] I)
    (hp : Function.Surjective p) (e : LinearMap.ker p ≃ₗ[S] L) (hLflat : ¬ IsFlat S L)
    {J : Type u} (m : J → S) (hmL : ∀ j, m j ∈ L) (hK : ∀ ℓ ∈ L, ∀ j, ℓ * m j ∈ I)
    (hS : L ≤ I ⊔ Submodule.span S (Set.range m))
    (hI : ∀ r : J →₀ S, (r.sum fun j a ↦ a * m j) ∈ I → ∀ j, r j ∈ L) :
    weakGlobalDim S = ⊤ := by
  classical
  set I' : Submodule S L := I.comap L.subtype with hI'
  let ψ : (J →₀ S ⧸ L) ≃ₗ[S] L ⧸ I' :=
    LinearEquiv.ofBijective _ (sumMap_bijective I L m hmL hK hS hI)
  by_contra htop
  -- a uniform finite bound
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ M : ModuleCat.{u} S, HasFlatDimensionLT (N + 1) M := by
    rcases hw : weakGlobalDim S with _ | w
    · refine ⟨0, (weakGlobalDim_le_natCast_iff S 0).mp ?_⟩
      rw [hw]; exact bot_le
    · induction w with
      | top => exact absurd hw htop
      | coe w => exact ⟨w, (weakGlobalDim_le_natCast_iff S w).mp (by rw [hw]; rfl)⟩
  have hex : ∃ n, HasFlatDimensionLT (n + 1) (ModuleCat.of S L) := ⟨N, hN _⟩
  set n := Nat.find hex with hn
  have hLn : HasFlatDimensionLT (n + 1) (ModuleCat.of S L) := Nat.find_spec hex
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := by
    rcases hn0 : n with _ | k
    · exfalso
      rw [hn0] at hLn
      exact hLflat ((hasFlatDimensionLT_one_iff' _).mp hLn)
    · exact ⟨k, rfl⟩
  have hLk : ¬ HasFlatDimensionLT (k + 1) (ModuleCat.of S L) := Nat.find_min hex (by omega)
  rw [hk] at hLn
  -- `fd I ≥ k + 2`
  have hInot : ¬ HasFlatDimensionLT (k + 2) (ModuleCat.of S I) := by
    intro hI2
    have h1 := TwoStepFlatChain.shift hF (LinearMap.ker p).subtype p
      (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map p) hp k
      (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (k + 2) _ hI2)
    exact hLk (hasFlatDimensionLT_of_iso (k + 1) e.toModuleIso (hasFlatDimensionLT_of_rightDual k h1))
  -- `fd (S/L) < k + 3`
  have hQ : HasFlatDimensionLT (k + 3) (ModuleCat.of S (S ⧸ L)) := by
    refine (hasFlatDimensionLT_succ_iff_ker (k + 2) _).mpr ⟨ModuleCat.of S S,
      ModuleCat.ofHom L.mkQ, ?_, L.mkQ_surjective, ?_⟩
    · exact IsFlat.of_linearEquiv (M := Unit →₀ S) (isFlat_finsupp Unit)
        (Finsupp.uniqueLinearEquiv S S ())
    · exact hasFlatDimensionLT_of_iso (k + 2)
        (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ L).symm).toModuleIso hLn
  have hsum : HasFlatDimensionLT (k + 3) (ModuleCat.of S (L ⧸ I')) :=
    hasFlatDimensionLT_of_iso (k + 3) ψ.toModuleIso (hasFlatDimensionLT_finsupp J (k + 3) _ hQ)
  -- `0 → I → L → L/I → 0`
  let i : I →ₗ[S] L := Submodule.inclusion hIL
  have hi : Function.Injective i := Submodule.inclusion_injective hIL
  have hexi : Function.Exact i I'.mkQ := by
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range]
    refine ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.property
  have hS' := dualShortComplex_shortExact i I'.mkQ (fun x ↦ hexi.apply_apply_eq_zero x) hi hexi
    I'.mkQ_surjective
  have hd := hS'.hasInjectiveDimensionLT_X₃ (k + 2)
    (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (k + 2) _ hLn)
    (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (k + 3) _ hsum)
  exact hInot (hasFlatDimensionLT_of_rightDual (k + 1) hd)

end SmallStafford

end DartLean
