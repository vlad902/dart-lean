module

public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import MathlibPRs.PR35561.RingTheory.RegularLocalRing.PowerSeries
public import MathlibPRs.PR44551.RingTheory.CohenStructureTheorem
public import TauCeti.RingTheory.KrullDimension.Integral

@[expose] public section

universe u v

namespace DartLean

open IsLocalRing

/-! ## Complete Nakayama: finiteness from finiteness modulo an ideal -/

section Precomplete

variable {B : Type*} [CommRing B] (I : Ideal B)

lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → B) :
    x = ∑ i : ι, x i • (Pi.single i 1 : ι → B) := by
  rw [← Finset.univ_sum_single x]
  exact Finset.sum_congr rfl fun i _ ↦ by
    ext j; by_cases h : j = i <;> simp [h, Pi.single_apply]

lemma ideal_smul_top_eq : (I • ⊤ : Submodule B B) = I := by simp

lemma smul_top_pi_eq (ι : Type*) [Finite ι] :
    (I • ⊤ : Submodule B (ι → B)) = Submodule.pi Set.univ (fun _ ↦ (I : Submodule B B)) := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (Submodule.smul_le.2 fun a ha x _ ↦ ?_) fun x hx ↦ ?_
  · intro i _
    exact I.mul_mem_right _ ha
  · simp only [Submodule.mem_pi, Set.mem_univ, forall_const] at hx
    rw [pi_eq_sum_single x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hx i) trivial

instance isPrecomplete_pi [IsPrecomplete I B] (ι : Type*) [Finite ι] :
    IsPrecomplete I (ι → B) := by
  refine ⟨fun f hf ↦ ?_⟩
  have key : ∀ i : ι, ∃ L : B, ∀ n, (f n) i ≡ L [SMOD (I ^ n • ⊤ : Submodule B B)] := by
    intro i
    refine IsPrecomplete.prec ‹_› (f := fun n ↦ (f n) i) ?_
    intro m n hmn
    have h2 := hf hmn
    rw [SModEq.sub_mem, smul_top_pi_eq] at h2
    rw [SModEq.sub_mem, ideal_smul_top_eq]
    simpa using h2 i (Set.mem_univ i)
  choose L hL using key
  refine ⟨L, fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_top_pi_eq]
  intro i _
  have h3 := hL i n
  rw [SModEq.sub_mem, ideal_smul_top_eq] at h3
  simpa using h3

end Precomplete

/-- **Complete Nakayama / Stacks [031D](https://stacks.math.columbia.edu/tag/031D)**: if `B` is
`I`-adically precomplete, `M` is `I`-adically Hausdorff, and `M / I M` is a finite `B`-module,
then `M` is a finite `B`-module. -/
@[stacks 031D]
theorem finite_of_isPrecomplete_of_isHausdorff {B : Type u} [CommRing B] (I : Ideal B)
    [IsPrecomplete I B] {M : Type u} [AddCommGroup M] [Module B M] [IsHausdorff I M]
    (h : Module.Finite B (M ⧸ (I • ⊤ : Submodule B M))) : Module.Finite B M := by
  classical
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' B (M ⧸ (I • ⊤ : Submodule B M))
  choose m hm using fun i : Fin r ↦ Submodule.Quotient.mk_surjective _ (g (Pi.single i 1))
  set f := Fintype.linearCombination B m with hf
  have hcomp : ∀ x, (Submodule.mkQ (I • ⊤ : Submodule B M)) (f x) = g x := by
    intro x
    rw [hf, Fintype.linearCombination_apply, map_sum]
    conv_rhs => rw [pi_eq_sum_single x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, Submodule.mkQ_apply, hm i]
  refine Module.Finite.of_surjective f
    (surjective_of_mkQ_comp_surjective (I := I) (f := f) fun y ↦ ?_)
  obtain ⟨x, hx⟩ := hg y
  exact ⟨x, by simpa [hcomp x] using hx⟩

/-! ## Artinian quotients are finite over the coefficient ring -/

/-- If `R` is a local `Λ`-algebra whose residue field is a finite `Λ`-module and `J ≤ 𝔪_R` is an
ideal with `R ⧸ J` Artinian, then `R ⧸ J` is a finite `Λ`-module.

This is the Hopkins–Levitzki step: an Artinian ring is semiprimary, and its semisimple quotient
`(R⧸J) / J((R⧸J))` is the residue field of `R`, which is finite over `Λ`. -/
theorem finite_quotient_of_isArtinianRing_of_finite {Λ R : Type u} [CommRing Λ] [CommRing R]
    [IsLocalRing R] [Algebra Λ R] (hres : Module.Finite Λ (ResidueField R))
    (J : Ideal R) (hJ : J ≤ maximalIdeal R) (hart : IsArtinianRing (R ⧸ J)) :
    Module.Finite Λ (R ⧸ J) := by
  have hJne : J ≠ ⊤ := fun h ↦ (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ))
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJne
  have hloc : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hart' := hart
  set N := (R ⧸ J) ⧸ Ring.jacobson (R ⧸ J) with hN
  set π : R →+* N := (Ideal.Quotient.mk (Ring.jacobson (R ⧸ J))).comp (Ideal.Quotient.mk J) with hπ
  have hπsurj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : ∀ x ∈ maximalIdeal R, π x = 0 := by
    intro x hx
    have hnu : (Ideal.Quotient.mk J) x ∈ maximalIdeal (R ⧸ J) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ J)
      have hxy1 : (Ideal.Quotient.mk J) (x * y) = 1 := by
        rw [map_mul, hy, ← hu]; simp
      have hxy : x * y - 1 ∈ J := by
        refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
        rw [map_sub, hxy1, map_one, sub_self]
      have h1 : (1 : R) ∈ maximalIdeal R := by
        have := Ideal.sub_mem _ (Ideal.mul_mem_right y _ hx) (hJ hxy)
        simp at this
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    rw [hπ]
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hnu
  set πₐ : R →ₐ[Λ] N :=
    (Ideal.Quotient.mkₐ Λ (Ring.jacobson (R ⧸ J))).comp (Ideal.Quotient.mkₐ Λ J) with hπₐ
  have hπₐ' : ∀ x, πₐ x = π x := fun _ ↦ rfl
  set φ : (R ⧸ maximalIdeal R) →ₐ[Λ] N :=
    Ideal.Quotient.liftₐ (maximalIdeal R) πₐ fun x hx ↦ by rw [hπₐ']; exact hker x hx
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨r, rfl⟩ := hπsurj y
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  have : Module.Finite Λ (R ⧸ maximalIdeal R) := hres
  have hfin : Module.Finite Λ N := Module.Finite.of_surjective φ.toLinearMap hφ
  exact IsSemiprimaryRing.finite_of_isArtinian Λ (R ⧸ J) (R ⧸ J)

/-- If `Λ → R` is a local homomorphism of local rings which is surjective on residue fields and
`J ≤ 𝔪_R` is an ideal with `R ⧸ J` Artinian, then `R ⧸ J` is a finite `Λ`-module. -/
theorem finite_quotient_of_isArtinianRing {Λ R : Type u} [CommRing Λ] [CommRing R]
    [IsLocalRing Λ] [IsLocalRing R] [Algebra Λ R] [IsLocalHom (algebraMap Λ R)]
    (hres : Function.Surjective (ResidueField.map (algebraMap Λ R)))
    (J : Ideal R) (hJ : J ≤ maximalIdeal R) (hart : IsArtinianRing (R ⧸ J)) :
    Module.Finite Λ (R ⧸ J) := by
  refine finite_quotient_of_isArtinianRing_of_finite ?_ J hJ hart
  refine Module.Finite.of_surjective (Algebra.linearMap Λ (ResidueField R)) fun z ↦ ?_
  obtain ⟨y, rfl⟩ := hres z
  obtain ⟨l, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨l, by rw [IsLocalRing.ResidueField.map_residue]; rfl⟩

/-! ## The evaluation map from a power series ring into a complete local ring -/

open MvPowerSeries in
/-- For `R` a complete local ring, `c : Λ →+* R` a local homomorphism and `t : Fin e → 𝔪_R`,
there is a ring homomorphism `Λ⟦X₁,…,X_e⟧ →+* R` extending `c` and sending `Xᵢ ↦ tᵢ`. -/
theorem exists_mvPowerSeries_eval {Λ R : Type u} [CommRing Λ] [CommRing R] [IsLocalRing Λ]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (c : Λ →+* R) [IsLocalHom c]
    {e : ℕ} (t : Fin e → R) (ht : ∀ i, t i ∈ maximalIdeal R) :
    ∃ F : MvPowerSeries (Fin e) Λ →+* R,
      (∀ x, F (MvPowerSeries.C x) = c x) ∧ ∀ i, F (MvPowerSeries.X i) = t i := by
  let _ : WithIdeal R := { i := maximalIdeal R }
  let _ : WithIdeal Λ := { i := maximalIdeal Λ }
  have c_cont : Continuous c := (WithIdeal.uniformContinuous_of_map_le
    (((IsLocalRing.local_hom_tfae c).out 1 3).mp ‹_›)).continuous
  have : CompleteSpace R := (IsAdic.isPrecomplete_iff (by rfl)).mp inferInstance
  have : T2Space R := (IsAdic.isHausdorff_iff (by rfl)).mp inferInstance
  have hasEval : HasEval t :=
    ⟨fun j ↦ WithIdeal.isTopologicallyNilpotent_of_mem (ht j), by simp [Filter.cofinite_eq_bot]⟩
  refine ⟨eval₂Hom c_cont hasEval, fun x ↦ ?_, fun i ↦ ?_⟩
  · simp only [coe_eval₂Hom, eval₂_C]
  · simp only [coe_eval₂Hom, eval₂_X]

/-! ## Generation modulo an ideal, and the finiteness criterion in span form -/

/-- Version of `finite_of_isPrecomplete_of_isHausdorff` phrased with an explicit finite family
generating `M` modulo `I • M`. -/
theorem finite_of_span_sup_smul_eq_top {B : Type u} [CommRing B] (I : Ideal B)
    [IsPrecomplete I B] {M : Type u} [AddCommGroup M] [Module B M] [IsHausdorff I M]
    {r : ℕ} (m : Fin r → M)
    (h : Submodule.span B (Set.range m) ⊔ (I • ⊤ : Submodule B M) = ⊤) : Module.Finite B M := by
  classical
  set f := Fintype.linearCombination B m with hf
  refine Module.Finite.of_surjective f (surjective_of_mkQ_comp_surjective (I := I) (f := f) ?_)
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (I • ⊤ : Submodule B M) y
  have hx : x ∈ Submodule.span B (Set.range m) ⊔ (I • ⊤ : Submodule B M) := by rw [h]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨cs, hcs⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp ha
  refine ⟨cs, ?_⟩
  have hfa : f cs = a := by rw [hf, Fintype.linearCombination_apply, hcs]
  simp only [LinearMap.comp_apply, hfa, Submodule.mkQ_apply]
  exact (Submodule.Quotient.eq _).mpr (by simpa using Submodule.neg_mem _ hb)

/-- If `M ↠ Q` with `Q` a finite `B`-module and the kernel lands in `N`, then `M` is generated
by a finite family together with `N`. -/
theorem exists_span_sup_eq_top {B M Q : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup Q] [Module B Q] [Module.Finite B Q] (φ : M →ₗ[B] Q)
    (hφ : Function.Surjective φ) (N : Submodule B M) (hker : ∀ x, φ x = 0 → x ∈ N) :
    ∃ (r : ℕ) (m : Fin r → M), Submodule.span B (Set.range m) ⊔ N = ⊤ := by
  classical
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' B Q
  choose m hm using fun i : Fin r ↦ hφ (g (Pi.single i 1))
  refine ⟨r, m, eq_top_iff.2 fun x _ ↦ ?_⟩
  obtain ⟨cs, hc⟩ := hg (φ x)
  have hgc : g cs = ∑ i, cs i • g (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_single cs]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hmem : φ (x - ∑ i, cs i • m i) = 0 := by
    simp only [map_sub, map_sum, map_smul, hm, ← hgc, hc, sub_self]
  have h1 : (∑ i, cs i • m i) ∈ Submodule.span B (Set.range m) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := Submodule.add_mem_sup h1 (hker _ hmem)
  simpa using this

/-- Hausdorff-ness transfers down a ring map: if `I` maps into `J` and `M` is `J`-adically
Hausdorff over `R`, then it is `I`-adically Hausdorff over `Λ`. -/
theorem isHausdorff_of_map_le {Λ R : Type u} [CommRing Λ] [CommRing R] [Algebra Λ R]
    {M : Type u} [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower Λ R M]
    (I : Ideal Λ) (J : Ideal R) (h : I.map (algebraMap Λ R) ≤ J) [IsHausdorff J M] :
    IsHausdorff I M := by
  have key : ∀ n : ℕ, (I ^ n • ⊤ : Submodule Λ M) ≤
      Submodule.restrictScalars Λ (J ^ n • ⊤ : Submodule R M) := by
    intro n
    refine Submodule.smul_le.2 fun a ha x _ ↦ ?_
    have hmap : Ideal.map (algebraMap Λ R) (I ^ n) ≤ J ^ n := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' h n
    have hmem : algebraMap Λ R a ∈ J ^ n := hmap (Ideal.mem_map_of_mem _ ha)
    have hsm : a • x = (algebraMap Λ R a) • x := (algebraMap_smul R a x).symm
    rw [Submodule.restrictScalars_mem, hsm]
    exact Submodule.smul_mem_smul hmem trivial
  refine ⟨fun x hx ↦ IsHausdorff.haus' (I := J) x fun n ↦ ?_⟩
  have := hx n
  rw [SModEq.zero] at this ⊢
  exact key n this

/-! ## `R` is finite over the power series subring -/

open MvPowerSeries in
/-- **The finiteness half of Stacks [032D](https://stacks.math.columbia.edu/tag/032D).**
Let `R` be a complete Noetherian local ring, `c : Λ →+* R` a local homomorphism from a complete
local ring such that the residue field of `R` is finite over `Λ`, and `t₁,…,t_e ∈ 𝔪_R` elements
such that `R/((t) + 𝔪_Λ R)` is Artinian.  Then `R` is finite over `Λ⟦X₁,…,X_e⟧` via any evaluation
map `Xᵢ ↦ tᵢ`. -/
@[stacks 032D]
theorem finite_of_mvPowerSeries_eval_of_finite {Λ R : Type u} [CommRing Λ] [CommRing R]
    [IsLocalRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (c : Λ →+* R) [IsLocalHom c]
    (hres : ((IsLocalRing.residue R).comp c).Finite)
    {e : ℕ} (t : Fin e → R) (ht : ∀ i, t i ∈ maximalIdeal R)
    (hart : IsArtinianRing (R ⧸ (Ideal.span (Set.range t) ⊔ (maximalIdeal Λ).map c)))
    (F : MvPowerSeries (Fin e) Λ →+* R) (hC : ∀ x, F (MvPowerSeries.C x) = c x)
    (hX : ∀ i, F (MvPowerSeries.X i) = t i) : F.Finite := by
  classical
  let : Algebra Λ R := c.toAlgebra
  have : IsLocalHom (algebraMap Λ R) := ‹IsLocalHom c›
  let : Algebra (MvPowerSeries (Fin e) Λ) R := F.toAlgebra
  have htower : IsScalarTower Λ (MvPowerSeries (Fin e) Λ) R :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (hC x).symm)
  have hmle : (maximalIdeal Λ).map c ≤ maximalIdeal R :=
    ((IsLocalRing.local_hom_tfae c).out 1 3).mp ‹_›
  set Jt : Ideal R := Ideal.span (Set.range t) with hJt
  have hJtle : Jt ≤ maximalIdeal R := by
    rw [hJt, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact ht i
  have hK : Jt ⊔ (maximalIdeal Λ).map c ≤ maximalIdeal R := sup_le hJtle hmle
  have hfinK : Module.Finite Λ (R ⧸ (Jt ⊔ (maximalIdeal Λ).map c)) :=
    finite_quotient_of_isArtinianRing_of_finite (RingHom.finite_algebraMap.mp hres) _ hK hart
  -- Step 1: `R ⧸ (t)` is a finite `Λ`-module.
  have hfinJt : Module.Finite Λ (R ⧸ Jt) := by
    have hle : Jt ≤ Jt ⊔ (maximalIdeal Λ).map c := le_sup_left
    set φ : (R ⧸ Jt) →ₗ[Λ] (R ⧸ (Jt ⊔ (maximalIdeal Λ).map c)) :=
      (Ideal.Quotient.factorₐ Λ hle).toLinearMap with hφdef
    have hφ : Function.Surjective φ := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk Jt x, rfl⟩
    have hker : ∀ z, φ z = 0 → z ∈ ((maximalIdeal Λ) • ⊤ : Submodule Λ (R ⧸ Jt)) := by
      intro z hz
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy : y ∈ Jt ⊔ (maximalIdeal Λ).map c := Ideal.Quotient.eq_zero_iff_mem.mp hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      have hab : (Ideal.Quotient.mk Jt) (a + b) = (Ideal.Quotient.mk Jt) b := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
      rw [hab, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      have h1 : (Ideal.Quotient.mk Jt) b ∈
          Ideal.map (Ideal.Quotient.mk Jt) ((maximalIdeal Λ).map c) :=
        Ideal.mem_map_of_mem _ hb
      rwa [Ideal.map_map] at h1
    obtain ⟨r, m, hm⟩ := exists_span_sup_eq_top φ hφ _ hker
    have : IsHausdorff (maximalIdeal Λ) (R ⧸ Jt) :=
      isHausdorff_of_map_le (maximalIdeal Λ) (maximalIdeal R) hmle
    exact finite_of_span_sup_smul_eq_top _ m hm
  -- Step 2: `R` is finite over the power series ring.
  have := hfinJt
  have htower2 : IsScalarTower Λ (MvPowerSeries (Fin e) Λ) (R ⧸ Jt) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change (Ideal.Quotient.mk Jt) (c x) = (Ideal.Quotient.mk Jt) (F (MvPowerSeries.C x))
      rw [hC]
  have : Module.Finite (MvPowerSeries (Fin e) Λ) (R ⧸ Jt) :=
    Module.Finite.of_restrictScalars_finite Λ (MvPowerSeries (Fin e) Λ) (R ⧸ Jt)
  set I : Ideal (MvPowerSeries (Fin e) Λ) :=
    Ideal.span (Set.range (MvPowerSeries.X : Fin e → MvPowerSeries (Fin e) Λ)) with hI
  have hmapI : Ideal.map F I = Jt := by
    rw [hI, Ideal.map_span, hJt]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hX i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨MvPowerSeries.X i, ⟨i, rfl⟩, hX i⟩
  have : IsHausdorff I R :=
    isHausdorff_of_map_le I (maximalIdeal R) (le_of_eq_of_le hmapI hJtle)
  set ψ : R →ₗ[MvPowerSeries (Fin e) Λ] (R ⧸ Jt) :=
    (Ideal.Quotient.mkₐ (MvPowerSeries (Fin e) Λ) Jt).toLinearMap with hψdef
  have hψ : Function.Surjective ψ := Ideal.Quotient.mk_surjective
  have hkerψ : ∀ x, ψ x = 0 → x ∈ (I • ⊤ : Submodule (MvPowerSeries (Fin e) Λ) R) := by
    intro x hx
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    have hmem : x ∈ Ideal.map F I := by
      rw [hmapI]; exact Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact hmem
  obtain ⟨r, m, hm⟩ := exists_span_sup_eq_top ψ hψ _ hkerψ
  exact finite_of_span_sup_smul_eq_top I m hm

open MvPowerSeries in
/-- `finite_of_mvPowerSeries_eval_of_finite` when `c` is surjective on residue fields. -/
@[stacks 032D]
theorem finite_of_mvPowerSeries_eval {Λ R : Type u} [CommRing Λ] [CommRing R] [IsLocalRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (c : Λ →+* R) [IsLocalHom c]
    (hres : Function.Surjective (ResidueField.map c))
    {e : ℕ} (t : Fin e → R) (ht : ∀ i, t i ∈ maximalIdeal R)
    (hart : IsArtinianRing (R ⧸ (Ideal.span (Set.range t) ⊔ (maximalIdeal Λ).map c)))
    (F : MvPowerSeries (Fin e) Λ →+* R) (hC : ∀ x, F (MvPowerSeries.C x) = c x)
    (hX : ∀ i, F (MvPowerSeries.X i) = t i) : F.Finite := by
  refine finite_of_mvPowerSeries_eval_of_finite c (RingHom.Finite.of_surjective _ ?_) t ht hart
    F hC hX
  rw [← IsLocalRing.ResidueField.map_comp_residue]
  exact hres.comp IsLocalRing.residue_surjective

/-! ## Krull dimension of a power series ring over a regular local ring -/

open PowerSeries in
lemma ringKrullDim_powerSeries_le (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ringKrullDim (PowerSeries A) ≤ ringKrullDim A + 1 := by
  have key : (maximalIdeal (PowerSeries A)).spanFinrank ≤ (maximalIdeal A).spanFinrank + 1 := by
    have maxeq : maximalIdeal A⟦X⟧ =
        Ideal.span ((C '' (maximalIdeal A).generators) ∪ {X}) := by
      rw [Ideal.span_union, ← Ideal.map_span, ← Ideal.submodule_span_eq,
        (maximalIdeal A).span_generators, PowerSeries.maximalIdeal_eq_sup]
    rw [maxeq]
    have fin' := Submodule.FG.finite_generators (maximalIdeal A).fg_of_isNoetherianRing
    have fin : ((C : A → A⟦X⟧) '' (maximalIdeal A).generators).Finite := fin'.image _
    refine (Submodule.spanFinrank_span_le_ncard_of_finite
      (fin.union (Set.finite_singleton X))).trans ((Set.ncard_union_le _ _).trans ?_)
    simp only [Set.ncard_singleton, add_le_add_iff_right]
    exact le_of_le_of_eq (Set.ncard_image_le fin')
      (Submodule.FG.generators_ncard (maximalIdeal A).fg_of_isNoetherianRing)
  have h1 : ringKrullDim (PowerSeries A) =
      ((maximalIdeal (PowerSeries A)).spanFinrank : WithBot ℕ∞) :=
    ((isRegularLocalRing_iff _).mp inferInstance).symm
  have h2 : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A :=
    (isRegularLocalRing_iff A).mp inferInstance
  rw [h1, ← h2]
  exact_mod_cast key

lemma ringKrullDim_mvPowerSeries_le (Λ : Type u) [CommRing Λ] [IsRegularLocalRing Λ] (e : ℕ) :
    ringKrullDim (MvPowerSeries (Fin e) Λ) ≤ ringKrullDim Λ + e := by
  induction e with
  | zero =>
    have := ringKrullDim_eq_of_ringEquiv
      (MvPowerSeries.isEmptyEquiv (σ := Fin 0) (R := Λ)).toRingEquiv
    simpa using this.le
  | succ n ih =>
    have e1 : MvPowerSeries (Fin (n + 1)) Λ ≃+* PowerSeries (MvPowerSeries (Fin n) Λ) :=
      ((MvPowerSeries.renameEquiv Λ (finSuccEquiv n)).trans
        (MvPowerSeries.optionEquivLeft (Fin n) Λ)).toRingEquiv
    have hstep := ringKrullDim_powerSeries_le (MvPowerSeries (Fin n) Λ)
    calc ringKrullDim (MvPowerSeries (Fin (n + 1)) Λ)
        = ringKrullDim (PowerSeries (MvPowerSeries (Fin n) Λ)) :=
          ringKrullDim_eq_of_ringEquiv e1
      _ ≤ ringKrullDim (MvPowerSeries (Fin n) Λ) + 1 := hstep
      _ ≤ (ringKrullDim Λ + n) + 1 := add_le_add ih (le_refl 1)
      _ = ringKrullDim Λ + (n + 1 : ℕ) := by push_cast; rw [add_assoc]

/-! ## Injectivity -/

/-- If `F : B →+* R` is a finite local homomorphism from a Noetherian local **domain** `B` to a
Noetherian local ring `R` and `dim B ≤ dim R`, then `F` is injective. -/
theorem injective_of_finite_of_ringKrullDim_le {B R : Type u} [CommRing B] [CommRing R]
    [IsNoetherianRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing R] [IsLocalRing R]
    (F : B →+* R) [IsLocalHom F] (hfin : F.Finite)
    (hdim : ringKrullDim B ≤ ringKrullDim R) : Function.Injective F := by
  classical
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hK
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff _).mp hK
  have hKle : RingHom.ker F ≤ maximalIdeal B := by
    intro b hb
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (hu.map F).ne_zero (RingHom.mem_ker.mp hb)
  have hxm : x ∈ maximalIdeal B := hKle hxK
  have hspanle : Ideal.span {x} ≤ RingHom.ker F := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hxK
  have hspanm : Ideal.span {x} ≤ maximalIdeal B := hspanle.trans hKle
  have hspanne : Ideal.span {x} ≠ ⊤ := fun h ↦
    (maximalIdeal.isMaximal B).ne_top (top_le_iff.1 (h ▸ hspanm))
  have hKne : RingHom.ker F ≠ ⊤ := fun h ↦
    (maximalIdeal.isMaximal B).ne_top (top_le_iff.1 (h ▸ hKle))
  have : Nontrivial (B ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hspanne
  have : Nontrivial (B ⧸ RingHom.ker F) := Ideal.Quotient.nontrivial_iff.mpr hKne
  have : IsLocalRing (B ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsLocalRing (B ⧸ RingHom.ker F) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let : Algebra B R := F.toAlgebra
  have : Module.Finite B R := hfin
  let : Algebra (B ⧸ RingHom.ker F) R :=
    (Ideal.Quotient.lift (RingHom.ker F) F fun _ ha ↦ ha).toAlgebra
  have : IsScalarTower B (B ⧸ RingHom.ker F) R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (B ⧸ RingHom.ker F) R :=
    Module.Finite.of_restrictScalars_finite B (B ⧸ RingHom.ker F) R
  have : IsLocalHom (algebraMap (B ⧸ RingHom.ker F) R) := by
    constructor
    intro y hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : IsUnit (F b) := hy
    exact (IsUnit.map (Ideal.Quotient.mk (RingHom.ker F)) (isUnit_of_map_unit F b this))
  have h1 : ringKrullDim R ≤ ringKrullDim (B ⧸ RingHom.ker F) :=
    TauCeti.ringKrullDim_le_of_isIntegral
  have h2 : ringKrullDim (B ⧸ RingHom.ker F) ≤ ringKrullDim (B ⧸ Ideal.span {x}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hspanle) fun y ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ b, rfl⟩
  have h3 : ringKrullDim (B ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim B :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0)
  obtain ⟨n, hn⟩ := FiniteRingKrullDim.ringKrullDim_eq_nat (R := B ⧸ Ideal.span {x})
  have hcontra : ringKrullDim (B ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim (B ⧸ Ideal.span {x}) :=
    h3.trans (hdim.trans (h1.trans h2))
  rw [hn] at hcontra
  have hnat : n + 1 ≤ n := by exact_mod_cast hcontra
  omega

/-! ## Auxiliary transfers -/

lemma isArtinianRing_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    [IsArtinianRing A] : IsArtinianRing B := by
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_iff, ← ringKrullDim_eq_of_ringEquiv e,
    ← Ring.krullDimLE_iff, ← isArtinianRing_iff_krullDimLE_zero]
  infer_instance

/-- A finite ring map out of a local ring into a nontrivial ring is a local homomorphism
(Nakayama). -/
lemma isLocalHom_of_finite {B R : Type u} [CommRing B] [CommRing R] [IsLocalRing B]
    [Nontrivial R] (F : B →+* R) (hfin : F.Finite) : IsLocalHom F := by
  let : Algebra B R := F.toAlgebra
  have : Module.Finite B R := hfin
  constructor
  intro a ha
  by_contra hna
  have ham : a ∈ maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hna
  have htop : (⊤ : Submodule B R) ≤ (maximalIdeal B) • (⊤ : Submodule B R) := by
    intro r _
    obtain ⟨u, hu⟩ := ha
    have key : a • ((↑u⁻¹ : R) * r) = r := by
      rw [Algebra.smul_def]
      change F a * ((↑u⁻¹ : R) * r) = r
      rw [← hu, ← mul_assoc, u.mul_inv, one_mul]
    rw [← key]
    exact Submodule.smul_mem_smul ham trivial
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal B)
    (⊤ : Submodule B R) Module.Finite.fg_top htop (IsLocalRing.ringJacobson_eq_maximalIdeal B).ge
  have h0 : (1 : R) ∈ (⊥ : Submodule B R) := hbot ▸ Submodule.mem_top
  simp only [Submodule.mem_bot] at h0
  exact one_ne_zero h0

/-! ## The construction, given a coefficient ring -/

open MvPowerSeries in
/-- Given a complete regular local coefficient ring `Λ ⊆ R` inducing a surjection on residue
fields and satisfying the dimension inequality `dim Λ + dim (R/𝔪_Λ R) ≤ dim R`, the ring `R`
is a finite module over a power series ring `Λ⟦X₁,…,X_e⟧` embedded in it. -/
theorem exists_finite_injective_of_coefficientRing {Λ R : Type u} [CommRing Λ] [CommRing R]
    [IsRegularLocalRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
    [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (c : Λ →+* R) [IsLocalHom c] (hres : Function.Surjective (ResidueField.map c))
    (hdim : ringKrullDim Λ + ringKrullDim (R ⧸ (maximalIdeal Λ).map c) ≤ ringKrullDim R) :
    ∃ (e : ℕ) (F : MvPowerSeries (Fin e) Λ →+* R), Function.Injective F ∧ F.Finite := by
  classical
  set J0 : Ideal R := (maximalIdeal Λ).map c with hJ0
  have hJ0le : J0 ≤ maximalIdeal R := ((IsLocalRing.local_hom_tfae c).out 1 3).mp ‹_›
  have hJ0ne : J0 ≠ ⊤ := fun h ↦ (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ0le))
  have : Nontrivial (R ⧸ J0) := Ideal.Quotient.nontrivial_iff.mpr hJ0ne
  have : IsLocalRing (R ⧸ J0) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J0) Ideal.Quotient.mk_surjective
  obtain ⟨s, hs, hscard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (R ⧸ J0))
  set e := s.card with he
  choose t ht using fun i : Fin e ↦
    Ideal.Quotient.mk_surjective ((s.equivFin.symm i : R ⧸ J0))
  have hsle : Ideal.span (↑s : Set (R ⧸ J0)) ≤ maximalIdeal (R ⧸ J0) := hs.1.2
  have htm : ∀ i, t i ∈ maximalIdeal R := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have : IsUnit ((s.equivFin.symm i : R ⧸ J0)) := ht i ▸ hu.map _
    refine (IsLocalRing.maximalIdeal.isMaximal (R ⧸ J0)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ ?_ this)
    exact hsle (Ideal.subset_span (by simp))
  have hrange : Set.range (fun i : Fin e ↦ (s.equivFin.symm i : R ⧸ J0)) = (↑s : Set (R ⧸ J0)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).property
    · intro hy; exact ⟨s.equivFin ⟨y, hy⟩, by simp⟩
  have hcomp : (fun i : Fin e ↦ Ideal.Quotient.mk J0 (t i)) =
      (fun i : Fin e ↦ ((s.equivFin.symm i : R ⧸ J0))) := funext ht
  have hmapJt : Ideal.map (Ideal.Quotient.mk J0) (Ideal.span (Set.range t)) =
      Ideal.span (↑s : Set (R ⧸ J0)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    change Ideal.span (Set.range (fun i ↦ Ideal.Quotient.mk J0 (t i))) = _
    rw [hcomp, hrange]
  have hart : IsArtinianRing (R ⧸ (Ideal.span (Set.range t) ⊔ J0)) := by
    have : IsArtinianRing ((R ⧸ J0) ⧸ Ideal.map (Ideal.Quotient.mk J0)
        (Ideal.span (Set.range t))) := by
      rw [hmapJt]
      exact IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hs
    have := isArtinianRing_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotSup J0 (Ideal.span (Set.range t)))
    rwa [sup_comm] at this
  have hdimR : ringKrullDim (R ⧸ J0) = ((e : ℕ) : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hscard]
    norm_cast
  obtain ⟨F, hC, hX⟩ := exists_mvPowerSeries_eval c t htm
  have hfin : F.Finite := finite_of_mvPowerSeries_eval c hres t htm hart F hC hX
  have : IsLocalHom F := isLocalHom_of_finite F hfin
  refine ⟨e, F, ?_, hfin⟩
  refine injective_of_finite_of_ringKrullDim_le F hfin ?_
  calc ringKrullDim (MvPowerSeries (Fin e) Λ) ≤ ringKrullDim Λ + (e : ℕ) :=
        ringKrullDim_mvPowerSeries_le Λ e
    _ = ringKrullDim Λ + ringKrullDim (R ⧸ J0) := by rw [hdimR]
    _ ≤ ringKrullDim R := hdim

/-! ## Coefficient field case -/

lemma isLocalHom_of_field {k R : Type u} [Field k] [CommRing R] [Nontrivial R] (c : k →+* R) :
    IsLocalHom c := ⟨fun a ha ↦ by
  rcases eq_or_ne a 0 with rfl | h
  · rw [map_zero, isUnit_zero_iff] at ha
    exact absurd ha zero_ne_one
  · exact isUnit_iff_ne_zero.mpr h⟩

open MvPowerSeries in
theorem exists_finite_injective_of_coefficientField {k R : Type u} [Field k] [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (c : k →+* R)
    (hres : ∀ y : ResidueField R, ∃ x : k, IsLocalRing.residue R (c x) = y) :
    ∃ (e : ℕ) (F : MvPowerSeries (Fin e) k →+* R), Function.Injective F ∧ F.Finite := by
  have : IsLocalHom c := isLocalHom_of_field c
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have hsurj : Function.Surjective (ResidueField.map c) := fun y ↦ by
    obtain ⟨x, hx⟩ := hres y
    exact ⟨IsLocalRing.residue k x, by rw [IsLocalRing.ResidueField.map_residue]; exact hx⟩
  refine exists_finite_injective_of_coefficientRing c hsurj ?_
  have h0 : (maximalIdeal k).map c = ⊥ := by
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot]
  rw [h0, ringKrullDim_eq_zero_of_field k, zero_add,
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]

/-! ## Stacks 032D -/

open MvPowerSeries in
/-- **Stacks [032D](https://stacks.math.columbia.edu/tag/032D)** (Algebra, Lemma 10.160.11;
Cohen's structure theorem in *finite-subring* form; Matsumura, *Commutative Ring Theory*,
Theorem 29.4(iii)).

A Noetherian complete local **domain** `R` contains a regular complete local subring `Λ⟦X₁,…,X_e⟧`
— with `Λ` either a field (equal characteristic) or a Cohen ring (mixed characteristic) — over
which it is a finite module.

The final disjunct records which of the two cases occurred, in the form actually needed by the
`G`-ring argument (Stacks 07PS): either `Λ` is a **field** — so `Λ⟦X⟧` is a power series ring over
a field, the shape Stacks 07PR consumes — or `Λ` has **characteristic zero**, in which case so do
`Λ⟦X⟧` and its fraction field, and every finite extension of the latter is separable. -/
@[stacks 032D]
theorem exists_mvPowerSeries_injective_finite_dim_le_one (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R] :
    ∃ (e : ℕ) (Λ : Type u) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsRegularLocalRing Λ)
      (_ : IsAdicComplete (maximalIdeal Λ) Λ) (F : MvPowerSeries (Fin e) Λ →+* R),
      Function.Injective F ∧ F.Finite ∧ (IsField Λ ∨ CharZero Λ) ∧ ringKrullDim Λ ≤ 1 := by
  by_cases hchar : CharZero (ResidueField R)
  · obtain ⟨f, hf⟩ := exists_section_of_charZero (R := R) hchar
    have : IsAdicComplete (maximalIdeal (ResidueField R)) (ResidueField R) := by
      rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
    obtain ⟨e, F, hinj, hfin⟩ := exists_finite_injective_of_coefficientField f
      (fun y ↦ ⟨y, by simpa using RingHom.congr_fun hf y⟩)
    exact ⟨e, ResidueField R, inferInstance, inferInstance, inferInstance, inferInstance,
      F, hinj, hfin, Or.inl (Field.toIsField _),
      by rw [ringKrullDim_eq_zero_of_field]; norm_num⟩
  · obtain ⟨V, _, _, _, g, _, hgbij⟩ := exists_isCohenRing_residueField_map_bijective (R := R) hchar
    by_cases hz : (maximalIdeal V).map g = ⊥
    · have hker : ∀ a ∈ maximalIdeal V, g a = 0 := fun a ha ↦ by
        have hm : g a ∈ (maximalIdeal V).map g := Ideal.mem_map_of_mem _ ha
        rw [hz] at hm
        simpa using hm
      have : IsAdicComplete (maximalIdeal (ResidueField V)) (ResidueField V) := by
        rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
      set c : ResidueField V →+* R := Ideal.Quotient.lift (maximalIdeal V) g hker with hcdef
      have hcres : ∀ x : V, c (IsLocalRing.residue V x) = g x := fun _ ↦ rfl
      obtain ⟨e, F, hinj, hfin⟩ := exists_finite_injective_of_coefficientField c (fun y ↦ by
        obtain ⟨z, hzy⟩ := hgbij.surjective y
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
        exact ⟨IsLocalRing.residue V x, by
          rw [hcres, ← IsLocalRing.ResidueField.map_residue]; exact hzy⟩)
      exact ⟨e, ResidueField V, inferInstance, inferInstance, inferInstance, inferInstance,
        F, hinj, hfin, Or.inl (Field.toIsField _),
      by rw [ringKrullDim_eq_zero_of_field]; norm_num⟩
    · have hmV : maximalIdeal V = Ideal.span {((ringChar (ResidueField V) : ℕ) : V)} :=
        IsCohenRing.span
      set q : V := ((ringChar (ResidueField V) : ℕ) : V) with hq
      have hJ0 : (maximalIdeal V).map g = Ideal.span {g q} := by
        rw [hmV, Ideal.map_span, Set.image_singleton]
      have hgq : g q ≠ 0 := by
        intro h
        apply hz
        rw [hJ0, h]
        simp
      have hdim : ringKrullDim V + ringKrullDim (R ⧸ (maximalIdeal V).map g) ≤ ringKrullDim R := by
        rw [hJ0, IsDiscreteValuationRing.ringKrullDim_eq_one, add_comm]
        exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
          (mem_nonZeroDivisors_of_ne_zero hgq)
      obtain ⟨e, F, hinj, hfin⟩ := exists_finite_injective_of_coefficientRing g
        hgbij.surjective hdim
      -- mixed characteristic: in a Cohen ring which is not a field the residue characteristic
      -- is a nonzero element, which forces the ring itself to have characteristic zero.
      have hne : ((ringChar (ResidueField V) : ℕ) : V) ≠ 0 := by
        intro eq0
        have hbot : maximalIdeal V = ⊥ := by rw [IsCohenRing.span, eq0]; simp
        exact IsDiscreteValuationRing.not_a_field V hbot
      have hV0 : CharZero V := by
        have hcp : CharP V (ringChar V) := ringChar.charP V
        rcases CharP.char_is_prime_or_zero V (ringChar V) with hpr | h0
        · exfalso
          have h1 : ((ringChar V : ℕ) : V) = 0 := CharP.cast_eq_zero V (ringChar V)
          have h2 : ((ringChar V : ℕ) : ResidueField V) = 0 := by
            rw [← map_natCast (IsLocalRing.residue V), h1, map_zero]
          have h3 : ringChar (ResidueField V) ∣ ringChar V := ringChar.dvd h2
          have h4 : ringChar (ResidueField V) ≠ 1 := by
            intro h
            have : CharP (ResidueField V) 1 := h ▸ ringChar.charP (ResidueField V)
            have hz : ((1 : ℕ) : ResidueField V) = 0 := CharP.cast_eq_zero _ 1
            rw [Nat.cast_one] at hz
            exact one_ne_zero hz
          have h5 : ringChar (ResidueField V) = ringChar V :=
            (hpr.eq_one_or_self_of_dvd _ h3).resolve_left h4
          exact hne (by rw [h5, h1])
        · have : CharP V 0 := h0 ▸ hcp
          exact CharP.charP_to_charZero V
      exact ⟨e, V, inferInstance, inferInstance, inferInstance, inferInstance, F, hinj, hfin,
        Or.inr hV0, (IsDiscreteValuationRing.ringKrullDim_eq_one (R := V)).le⟩

/-- Cohen's finite-subring theorem, retaining the field or characteristic-zero
alternative for the coefficient ring. -/
theorem exists_mvPowerSeries_injective_finite (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R] :
    ∃ (e : ℕ) (Λ : Type u) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsRegularLocalRing Λ)
      (_ : IsAdicComplete (maximalIdeal Λ) Λ) (F : MvPowerSeries (Fin e) Λ →+* R),
      Function.Injective F ∧ F.Finite ∧ (IsField Λ ∨ CharZero Λ) := by
  obtain ⟨e, Λ, _, _, _, _, F, hinj, hfin, hcase, -⟩ :=
    exists_mvPowerSeries_injective_finite_dim_le_one R
  exact ⟨e, Λ, inferInstance, inferInstance, inferInstance, inferInstance, F, hinj, hfin, hcase⟩

/-- **Stacks [032D](https://stacks.math.columbia.edu/tag/032D)**, abstract form: a Noetherian
complete local domain is a finite module over a regular local subring. -/
theorem exists_isRegularLocalRing_injective_finite (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsRegularLocalRing A) (F : A →+* R),
      Function.Injective F ∧ F.Finite := by
  obtain ⟨e, Λ, _, _, _, _, F, hinj, hfin, -⟩ := exists_mvPowerSeries_injective_finite R
  exact ⟨MvPowerSeries (Fin e) Λ, inferInstance, inferInstance, F, hinj, hfin⟩

end DartLean
