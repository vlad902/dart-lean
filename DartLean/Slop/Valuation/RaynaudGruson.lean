module

public import DartLean.Slop.Valuation.RaynaudGruson.UniformDegree
public import DartLean.Slop.Valuation.PruferIntegralClosure
public import DartLean.Slop.Modules.Semihereditary
public import DartLean.Slop.Valuation.RaynaudGruson.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# Raynaud–Gruson over Prüfer domains: finite presentation and coherence

Stacks 053E (valuation rings) and 053G (Prüfer base): a finite type, flat algebra over a Prüfer
domain is finitely presented; `D[x₁,…,xₙ]` is coherent for a Prüfer domain `D`.  Helpers are in
`RaynaudGruson/`.
-/

/-!
## Globalization to Prüfer domains

Let `D` be a Prüfer domain with fraction field `F` and `K ⊆ D[σ]^ι` a `D`-saturated
`D[σ]`-submodule. With `U = F[σ]·K`, `K = U ∩ D[σ]^ι`; `exists_forall_satKernel_le_span` gives one
`e` such that
`U ∩ D_𝔪[σ]^ι` is generated in degree `≤ e` for every maximal `𝔪` (`D_𝔪` is a valuation ring,
`valuationRing_localization_atPrime`). Clearing denominators, for `v ∈ K` the ideal
`{a | a • v ∈ D[σ]·K_{≤ e}}` is contained in no maximal ideal, so `K = D[σ]·K_{≤ e}`. Finally
`K_{≤ e} = K ∩ (D[σ]_{≤ e})^ι` is a finitely generated `D`-module: it is the kernel of a map from
a finite free `D`-module to an `F`-vector space, whose image (after clearing denominators) is a
finitely generated submodule of `Dᵐ`, projective by `fgProjective_pi`.

Exported: `exists_injective_pi_of_isTorsionFree` (f.g. torsion-free
over a domain embeds in `Dᵐ`), `projective_of_isTorsionFree_of_isPrufer`,
`fg_inf_degreeFiltration_of_isPrufer`, `exists_smul_mem_of_mem_span` (descent of spans along a
localization), `fg_of_saturated_of_isPrufer`.
-/

universe u

namespace DartLean

section

variable {D : Type u} [CommRing D] [IsDomain D] {σ ι : Type*}

/-- A finitely generated torsion-free module over a domain embeds in a finite free module. -/
theorem exists_injective_pi_of_isTorsionFree (N : Type*) [AddCommGroup N] [Module D N]
    [Module.Finite D N] [Module.IsTorsionFree D N] :
    ∃ (m : ℕ) (f : N →ₗ[D] (Fin m → D)), Function.Injective f := by
  classical
  let S := nonZeroDivisors D
  let F := FractionRing D
  let NF := LocalizedModule S N
  let ι₀ : N →ₗ[D] NF := LocalizedModule.mkLinearMap S N
  have hι₀ : Function.Injective ι₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨⟨a, ha⟩, hax⟩ := (IsLocalizedModule.eq_zero_iff S ι₀).mp hx
    exact (smul_eq_zero.mp hax).resolve_left (nonZeroDivisors.ne_zero ha)
  let b := Module.finBasis F NF
  set m := Module.finrank F NF
  let c : N →ₗ[D] (Fin m → F) := (b.equivFun.toLinearMap.restrictScalars D) ∘ₗ ι₀
  have hc : Function.Injective c := b.equivFun.injective.comp hι₀
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := D) (M := N)
  obtain ⟨⟨s, hs⟩, hint⟩ := IsLocalization.exist_integer_multiples S (T ×ˢ Finset.univ)
    (fun x : N × Fin m => c x.1 x.2)
  let φ₀ : (Fin m → D) →ₗ[D] (Fin m → F) := (Algebra.linearMap D F).compLeft (Fin m)
  have hφ₀ : Function.Injective φ₀ := fun x y h => funext fun i =>
    IsFractionRing.injective D F (congrFun h i)
  let g : N →ₗ[D] (Fin m → F) := s • c
  have hg : LinearMap.range g ≤ LinearMap.range φ₀ := by
    rw [LinearMap.range_eq_map, ← hT, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    choose a ha using fun i : Fin m => hint (t, i) (Finset.mem_product.mpr ⟨ht, Finset.mem_univ _⟩)
    refine ⟨a, funext fun i => ?_⟩
    change algebraMap D F (a i) = g t i
    rw [ha i]
    rfl
  have hs0 : algebraMap D F s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr (nonZeroDivisors.ne_zero hs)
  have hginj : Function.Injective g := by
    intro x y hxy
    apply hc
    have : algebraMap D F s • c x = algebraMap D F s • c y := by
      simpa [g, algebraMap_smul] using hxy
    exact smul_right_injective _ hs0 this
  refine ⟨m, (LinearEquiv.ofInjective φ₀ hφ₀).symm.toLinearMap ∘ₗ
    g.codRestrict (LinearMap.range φ₀) (fun x => hg ⟨x, rfl⟩), ?_⟩
  intro x y hxy
  apply hginj
  have := congrArg (fun z => ((LinearEquiv.ofInjective φ₀ hφ₀) z : Fin m → F)) hxy
  simpa using this

/-- Over a Prüfer domain, a finitely generated torsion-free module is projective. -/
theorem projective_of_isTorsionFree_of_isPrufer (hpr : IsPrufer D) (N : Type*) [AddCommGroup N]
    [Module D N] [Module.Finite D N] [Module.IsTorsionFree D N] : Module.Projective D N := by
  obtain ⟨m, f, hf⟩ := exists_injective_pi_of_isTorsionFree (D := D) N
  have hfg : (LinearMap.range f).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map f
  have := fgProjective_pi hpr m (LinearMap.range f) hfg
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective f hf).symm

/-- For a `D`-saturated submodule `K ⊆ D[σ]^ι` over a Prüfer domain, each degree
piece `K ∩ (D[σ]_{≤ e})^ι` is a finitely generated `D`-module. -/
theorem fg_inf_degreeFiltration_of_isPrufer (hpr : IsPrufer D) [Finite σ] [Finite ι]
    (K : Submodule (MvPolynomial σ D) (ι → MvPolynomial σ D))
    (hK : ∀ (a : D) (v : ι → MvPolynomial σ D), a ≠ 0 → a • v ∈ K → v ∈ K) (e : ℕ) :
    (K.restrictScalars D ⊓ degreeFiltration D σ ι e).FG := by
  set A := MvPolynomial σ D
  set Fd := degreeFiltration D σ ι e
  let q : (ι → A) →ₗ[D] (ι → A) ⧸ K := K.mkQ.restrictScalars D
  let Q := Fd.map q
  let p : Fd →ₗ[D] Q := q.submoduleMap Fd
  have hp : Function.Surjective p := q.submoduleMap_surjective _
  have hpK : ∀ y : Fd, p y = 0 ↔ (y : ι → A) ∈ K := fun y => by
    rw [← Submodule.Quotient.mk_eq_zero K, Subtype.ext_iff]
    rfl
  have : Module.Finite D Fd := Module.Finite.iff_fg.mpr (degreeFiltration_fg e)
  have : Module.Finite D Q := Module.Finite.iff_fg.mpr ((degreeFiltration_fg e).map q)
  have : Module.IsTorsionFree D Q := Module.IsTorsionFree.of_smul_eq_zero fun a x hax => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      obtain ⟨y, rfl⟩ := hp x
      rw [← map_smul, hpK] at hax
      rw [hpK]
      exact hK a y ha hax
  have := projective_of_isTorsionFree_of_isPrufer hpr Q
  obtain ⟨t, ht⟩ := Module.projective_lifting_property p LinearMap.id hp
  let π₀ : Fd →ₗ[D] Fd := LinearMap.id - t ∘ₗ p
  let τ : Fd →ₗ[D] (ι → A) := Fd.subtype ∘ₗ π₀
  have hτK : ∀ y, τ y ∈ K := fun y => by
    have : p (π₀ y) = 0 := by
      have h := LinearMap.congr_fun ht (p y)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
      simp [π₀, h]
    exact (hpK _).mp this
  have hτfix : ∀ y : Fd, (y : ι → A) ∈ K → τ y = y := fun y hy => by
    have : p y = 0 := (hpK y).mpr hy
    change ((π₀ y : Fd) : ι → A) = y
    simp [π₀, this]
  have hrange : K.restrictScalars D ⊓ Fd = (⊤ : Submodule D Fd).map τ := by
    ext v
    constructor
    · rintro ⟨hvK, hvF⟩
      exact ⟨⟨v, hvF⟩, trivial, hτfix _ hvK⟩
    · rintro ⟨y, -, rfl⟩
      exact ⟨hτK y, (π₀ y).property⟩
  rw [hrange]
  exact (Module.Finite.fg_top).map τ

/-- Descent of spans along a localization `R → S = M⁻¹R`: if each generator of a span over
`S[σ]` becomes, after multiplying by an element of `M`, the image of an element of `G`, so does
every element of the span. -/
lemma exists_smul_mem_of_mem_span {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]
    (G : Submodule (MvPolynomial σ R) (ι → MvPolynomial σ R)) (X : Set (ι → MvPolynomial σ S))
    (hX : ∀ w ∈ X, ∃ s ∈ M, ∃ g ∈ G, mapVec R S g = algebraMap R S s • w)
    {w : ι → MvPolynomial σ S} (hw : w ∈ Submodule.span (MvPolynomial σ S) X) :
    ∃ s ∈ M, ∃ g ∈ G, mapVec R S g = algebraMap R S s • w := by
  induction hw using Submodule.span_induction with
  | mem w hw => exact hX w hw
  | zero => exact ⟨1, M.one_mem, 0, G.zero_mem, by rw [mapVec_zero, smul_zero]⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨s, hs, g, hg, hgw⟩ := hw
    obtain ⟨s', hs', g', hg', hgw'⟩ := hw'
    refine ⟨s * s', M.mul_mem hs hs', s' • g + s • g',
      G.add_mem (G.smul_of_tower_mem s' hg) (G.smul_of_tower_mem s hg'), ?_⟩
    rw [mapVec_add, mapVec_smul_scalar, mapVec_smul_scalar, hgw, hgw', smul_add, smul_smul,
      smul_smul, map_mul, mul_comm (algebraMap R S s)]
  | smul f w _ hw =>
    obtain ⟨s, hs, g, hg, hgw⟩ := hw
    obtain ⟨t, ht, q, hq, -⟩ :=
      exists_mapVec_eq_smul_of_isLocalization (σ := σ) (ι := Unit) M (fun _ => f)
    have hq' : MvPolynomial.map (algebraMap R S) (q ()) =
        MvPolynomial.C (algebraMap R S t) * f := by
      have := congrFun hq ()
      simp only [mapVec, Pi.smul_apply] at this
      rw [this, MvPolynomial.smul_eq_C_mul]
    refine ⟨t * s, M.mul_mem ht hs, q () • g, G.smul_mem _ hg, ?_⟩
    rw [mapVec_smul, hq', hgw]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.smul_eq_C_mul]
    ring

/-- **Stacks 053C/053G core, Prüfer base.** Over a Prüfer domain `D`, a
`D`-saturated `D[σ]`-submodule of `D[σ]^ι` (`σ`, `ι` finite) is finitely generated. -/
theorem fg_of_saturated_of_isPrufer (hpr : IsPrufer D) [Finite σ] [Finite ι]
    (K : Submodule (MvPolynomial σ D) (ι → MvPolynomial σ D))
    (hK : ∀ (a : D) (v : ι → MvPolynomial σ D), a ≠ 0 → a • v ∈ K → v ∈ K) : K.FG := by
  classical
  let F := FractionRing D
  let U : Submodule (MvPolynomial σ F) (ι → MvPolynomial σ F) :=
    Submodule.span _ (mapVec D F '' K)
  have hKU : ∀ v, v ∈ K ↔ v ∈ satKernel D F U := by
    intro v
    constructor
    · intro hv; exact Submodule.subset_span ⟨v, hv, rfl⟩
    · intro hv
      obtain ⟨s, hs, g, hg, hgv⟩ := exists_smul_mem_of_mem_span (nonZeroDivisors D) K
        (mapVec D F '' K) (by rintro _ ⟨k, hk, rfl⟩; exact ⟨1, Submonoid.one_mem _, k, hk, by simp⟩)
        (mem_satKernel.mp hv)
      have : g = s • v := mapVec_injective (F := F) (by rw [hgv, mapVec_smul_scalar])
      exact hK s v (nonZeroDivisors.ne_zero hs) (this ▸ hg)
  obtain ⟨e, he⟩ := exists_forall_satKernel_le_span F U
  set G := Submodule.span (MvPolynomial σ D) ((K : Set (ι → MvPolynomial σ D)) ∩
    degreeFiltration D σ ι e)
  have hGfg : G.FG := by
    obtain ⟨T, hT⟩ := fg_inf_degreeFiltration_of_isPrufer hpr K hK e
    refine ⟨T, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
    · intro t ht
      have : t ∈ K.restrictScalars D ⊓ degreeFiltration D σ ι e := hT ▸ Submodule.subset_span ht
      exact Submodule.subset_span this
    · intro x hx
      have : x ∈ Submodule.span D (T : Set (ι → MvPolynomial σ D)) := by
        rw [hT]; exact hx
      exact Submodule.span_le_restrictScalars D _ _ this
  suffices hle : K ≤ G from
    (le_antisymm hle (Submodule.span_le.mpr Set.inter_subset_left)) ▸ hGfg
  intro v hv
  let J : Ideal D := Submodule.comap (LinearMap.toSpanSingleton D _ v) (G.restrictScalars D)
  have hJmem : ∀ a, a ∈ J ↔ a • v ∈ G := fun a => Iff.rfl
  by_contra hvG
  have hJ : J ≠ ⊤ := fun h => hvG (by simpa using (hJmem 1).mp (h ▸ Submodule.mem_top))
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hJ
  let V := Localization.AtPrime 𝔪
  have : ValuationRing V := valuationRing_localization_atPrime hpr 𝔪
  have hvV : mapVec D V v ∈ satKernel V F U := by
    rw [mem_satKernel, mapVec_mapVec]
    exact (hKU v).mp hv
  have hX : ∀ w ∈ (satKernel V F U : Set (ι → MvPolynomial σ V)) ∩ degreeFiltration V σ ι e,
      ∃ s ∈ 𝔪.primeCompl, ∃ g ∈ G, mapVec D V g = algebraMap D V s • w := by
    rintro w ⟨hwU, hwd⟩
    obtain ⟨s, hs, g, hg, hsupp⟩ := exists_mapVec_eq_smul_of_isLocalization 𝔪.primeCompl w
    refine ⟨s, hs, g, Submodule.subset_span ⟨?_, mem_degreeFiltration_of_support_subset hwd hsupp⟩, hg⟩
    change g ∈ K
    rw [hKU, mem_satKernel, ← mapVec_mapVec (S := V), hg, mapVec_smul_scalar,
      smul_vec_eq_C_smul]
    exact U.smul_mem _ hwU
  obtain ⟨s, hs, g, hg, hgv⟩ := exists_smul_mem_of_mem_span 𝔪.primeCompl G _ hX (he V hvV)
  have : g = s • v := mapVec_injective_of_injective
    (IsLocalization.injective V 𝔪.primeCompl_le_nonZeroDivisors)
    (by rw [hgv, mapVec_smul_scalar])
  exact hs (hJ𝔪 ((hJmem s).mpr (this ▸ hg)))

end

/-!
## "finite type + flat ⟹ finite presentation" over Prüfer domains

* Stacks 053E (More on Algebra Lemma 26.6; proof via Lemma 26.3 in filtered form, see
  `RaynaudGruson/Basic.lean`): `finitePresentation_of_flat_of_valuationRing`, via
  `fg_of_saturated_of_valuationRing`.
* Stacks 053G (More on Flatness Prop 13.10) restricted to Prüfer base:
  `finitePresentation_of_flat_of_isPrufer`, via `fg_of_saturated_of_isPrufer`
  (above). Instead of Stacks' openness of the flat locus we use a
  generation degree uniform over all localizations `D_𝔪`: the special fibres have the generic
  Hilbert function, and monomial filtrations with a fixed Hilbert function are generated in
  bounded degree (Kőnig + Dickson, `RaynaudGruson/MonomialFiltration.lean`; Gröbner
  degeneration in `LeadingTerms.lean`; Nakayama per degree in `UniformDegree.lean`).
* Coherence of `D[x₁,…,xₙ]` (Glaz LNM 1371 Thm 7.3.3/Cor 7.3.4):
  `finitePresentation_of_fg_ideal`.
-/

/-- **Stacks 053E(2).** Over a valuation ring `V`, a finite `V[x₁,…,xₙ]`-module which is
flat (= torsion-free) over `V` is finitely presented. Stacks More on Algebra Lemma 26.6(2),
p. 64 of the Stacks Project, *More on Algebra*. -/
@[stacks 053E]
theorem finitePresentation_of_flat_of_valuationRing {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] (n : ℕ) (M : Type u) [AddCommGroup M] [Module (MvPolynomial (Fin n) V) M]
    [Module V M] [IsScalarTower V (MvPolynomial (Fin n) V) M]
    [Module.Finite (MvPolynomial (Fin n) V) M] [Module.Flat V M] :
    Module.FinitePresentation (MvPolynomial (Fin n) V) M := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' (MvPolynomial (Fin n) V) M
  refine Module.finitePresentation_of_surjective π hπ
    (fg_of_saturated_of_valuationRing (LinearMap.ker π) fun a v ha hav => ?_)
  rw [LinearMap.mem_ker, LinearMap.map_smul_of_tower] at hav
  rw [LinearMap.mem_ker]
  exact (smul_eq_zero.mp hav).resolve_left ha

/-- **Stacks 053G(2), Prüfer base.** Over a Prüfer domain `D`, a finite
`D[x₁,…,xₙ]`-module which is flat over `D` is finitely presented. (Stacks More on Flatness
Prop 13.10(2), p. 44 of the Stacks Project, *More on Flatness*, for a Prüfer base; proof avoiding the
openness of the flat locus, see the module docstring.) -/
@[stacks 053G]
theorem finitePresentation_of_flat_of_isPrufer {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) (n : ℕ) (M : Type u) [AddCommGroup M] [Module (MvPolynomial (Fin n) D) M]
    [Module D M] [IsScalarTower D (MvPolynomial (Fin n) D) M]
    [Module.Finite (MvPolynomial (Fin n) D) M] [Module.Flat D M] :
    Module.FinitePresentation (MvPolynomial (Fin n) D) M := by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' (MvPolynomial (Fin n) D) M
  have : Module.IsTorsionFree D M := inferInstance
  refine Module.finitePresentation_of_surjective π hπ
    (fg_of_saturated_of_isPrufer hpr (LinearMap.ker π) fun a v ha hav => ?_)
  rw [LinearMap.mem_ker, LinearMap.map_smul_of_tower] at hav
  rw [LinearMap.mem_ker]
  exact (smul_eq_zero.mp hav).resolve_left ha

/-- **Glaz Cor 7.3.4.** `D[x₁,…,xₙ]` is coherent for a Prüfer domain `D`: finitely
generated ideals are finitely presented (they are `D`-torsion-free). -/
theorem finitePresentation_of_fg_ideal {D : Type u} [CommRing D] [IsDomain D] (hpr : IsPrufer D)
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) D)) (hI : I.FG) :
    Module.FinitePresentation (MvPolynomial (Fin n) D) I := by
  have : Module.Finite (MvPolynomial (Fin n) D) I := Module.Finite.iff_fg.mpr hI
  have : Module.Flat D I := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal
      fun P _ => valuationRing_localization_atPrime hpr P]
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).mp hx
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have : (MvPolynomial.C a : MvPolynomial (Fin n) D) * (x : MvPolynomial (Fin n) D) = 0 := by
      have := congrArg Subtype.val hax
      simpa [Submonoid.smul_def, MvPolynomial.smul_eq_C_mul] using this
    have hC : (MvPolynomial.C a : MvPolynomial (Fin n) D) ≠ 0 := by
      simpa using ha0
    exact (Submodule.mem_bot D).mpr (Subtype.ext ((mul_eq_zero.mp this).resolve_left hC))
  exact finitePresentation_of_flat_of_isPrufer hpr n I

/-!
## Coherence-type consequences of 053G over Prüfer domains

Used for Lyu's Corollary 24 (`DartLean/Slop/RingTheorems/T_100336/NaiveDualizing.lean`).  For a Prüfer domain `D` and
`P = D[x₁,…,xₙ]`:
a finitely generated `P`-module which is torsion-free over `D` (phrased as: no nonzero `x` is
killed by a nonzero constant `C d`) is finitely presented (`finitePresentation_of_forall_smul_eq_zero`);
the kernel of a map from a finite `P`-module to a `D`-torsion-free `P`-module is finitely generated
(`fg_ker_of_forall_smul_eq_zero`, coherence-type); finite intersections of finitely generated
submodules of a `D`-torsion-free `P`-module are finitely generated (`fg_inf_of_forall_smul_eq_zero`).
-/

section

open MvPolynomial

variable {D : Type u} [CommRing D] [IsDomain D]

/-- Over a Prüfer domain, a torsion-free module is flat. -/
theorem flat_of_isTorsionFree_of_isPrufer (hpr : IsPrufer D) (M : Type*) [AddCommGroup M]
    [Module D M] [Module.IsTorsionFree D M] : Module.Flat D M := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal
    fun P _ => valuationRing_localization_atPrime hpr P]
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).mp hx
  exact (Submodule.mem_bot D).mpr ((smul_eq_zero.mp hax).resolve_left (nonZeroDivisors.ne_zero ha))

/-- **Stacks 053G, Prüfer base, torsion-free form.**  A finite `D[x₁,…,xₙ]`-module on which no
nonzero constant `C d` has a nonzero kernel is finitely presented. -/
theorem finitePresentation_of_forall_smul_eq_zero (hpr : IsPrufer D) (n : ℕ) (M : Type u)
    [AddCommGroup M] [Module (MvPolynomial (Fin n) D) M] [Module.Finite (MvPolynomial (Fin n) D) M]
    (hM : ∀ d : D, d ≠ 0 → ∀ x : M, (C d : MvPolynomial (Fin n) D) • x = 0 → x = 0) :
    Module.FinitePresentation (MvPolynomial (Fin n) D) M := by
  let _ : Module D M := Module.compHom M (algebraMap D (MvPolynomial (Fin n) D))
  have : IsScalarTower D (MvPolynomial (Fin n) D) M := ⟨fun d p m => by
    change (d • p) • m = (algebraMap D (MvPolynomial (Fin n) D) d) • (p • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.IsTorsionFree D M := Module.isTorsionFree_iff_smul_eq_zero.mpr fun d x hx => by
    by_cases hd : d = 0
    · exact Or.inl hd
    · exact Or.inr (hM d hd x hx)
  have := flat_of_isTorsionFree_of_isPrufer hpr M
  exact finitePresentation_of_flat_of_isPrufer hpr n M

/-- **Coherence-type kernel lemma.**  The kernel of a map from a finite `D[x]`-module to a
`D`-torsion-free `D[x]`-module is finitely generated. -/
theorem fg_ker_of_forall_smul_eq_zero (hpr : IsPrufer D) (n : ℕ) {M N : Type u}
    [AddCommGroup M] [Module (MvPolynomial (Fin n) D) M] [Module.Finite (MvPolynomial (Fin n) D) M]
    [AddCommGroup N] [Module (MvPolynomial (Fin n) D) N]
    (hN : ∀ d : D, d ≠ 0 → ∀ x : N, (C d : MvPolynomial (Fin n) D) • x = 0 → x = 0)
    (l : M →ₗ[MvPolynomial (Fin n) D] N) : (LinearMap.ker l).FG := by
  have : Module.FinitePresentation (MvPolynomial (Fin n) D) (LinearMap.range l) :=
    finitePresentation_of_forall_smul_eq_zero hpr n _ fun d hd x hx =>
      Subtype.ext (hN d hd x (congrArg Subtype.val hx))
  have := Module.FinitePresentation.fg_ker l.rangeRestrict l.surjective_rangeRestrict
  simpa [LinearMap.ker_rangeRestrict] using this

/-- Intersection of two finitely generated submodules of a `D`-torsion-free `D[x]`-module. -/
theorem fg_inf_of_forall_smul_eq_zero (hpr : IsPrufer D) (n : ℕ) {N : Type u}
    [AddCommGroup N] [Module (MvPolynomial (Fin n) D) N]
    (hN : ∀ d : D, d ≠ 0 → ∀ x : N, (C d : MvPolynomial (Fin n) D) • x = 0 → x = 0)
    {M₁ M₂ : Submodule (MvPolynomial (Fin n) D) N} (h₁ : M₁.FG) (h₂ : M₂.FG) :
    (M₁ ⊓ M₂).FG := by
  have : Module.Finite (MvPolynomial (Fin n) D) M₁ := Module.Finite.iff_fg.mpr h₁
  have : Module.Finite (MvPolynomial (Fin n) D) M₂ := Module.Finite.iff_fg.mpr h₂
  let l : (M₁ × M₂) →ₗ[MvPolynomial (Fin n) D] N :=
    M₁.subtype ∘ₗ LinearMap.fst _ _ _ - M₂.subtype ∘ₗ LinearMap.snd _ _ _
  have hk := fg_ker_of_forall_smul_eq_zero hpr n hN l
  have : M₁ ⊓ M₂ = (LinearMap.ker l).map (M₁.subtype ∘ₗ LinearMap.fst _ _ _) := by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, l, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, Submodule.subtype_apply,
      Prod.exists, sub_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z, h1⟩, ⟨z, h2⟩, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨a.property, hab ▸ b.property⟩
  rw [this]
  exact hk.map _

/-- Finite intersections (nonempty family). -/
theorem fg_iInf_of_forall_smul_eq_zero (hpr : IsPrufer D) (n : ℕ) {N : Type u}
    [AddCommGroup N] [Module (MvPolynomial (Fin n) D) N]
    (hN : ∀ d : D, d ≠ 0 → ∀ x : N, (C d : MvPolynomial (Fin n) D) • x = 0 → x = 0)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (M : ι → Submodule (MvPolynomial (Fin n) D) N)
    (hM : ∀ i ∈ s, (M i).FG) : (⨅ i ∈ s, M i).FG := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hM a (by simp)
  | cons a s ha hs ih =>
    rw [Finset.cons_eq_insert, Finset.iInf_insert]
    exact fg_inf_of_forall_smul_eq_zero hpr n hN (hM a (by simp)) (ih fun i hi => hM i (by simp [hi]))

end

end DartLean
