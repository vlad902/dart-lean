module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Artinian.Module
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import MathlibPRs.PR35561.RingTheory.RegularLocalRing.PowerSeries
public import MathlibPRs.PR44551.RingTheory.CohenStructureTheorem
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.Artinian.Finite
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.PowerSeries
public import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic

@[expose] public section

universe u v

namespace DartLean

open IsLocalRing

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
  have : Module.Finite Λ (ResidueField R) := RingHom.finite_algebraMap.mp hres
  have hfinK : Module.Finite Λ (R ⧸ (Jt ⊔ (maximalIdeal Λ).map c)) :=
    Module.Finite.of_isArtinianRing_of_surjective
      (Ideal.Quotient.mkₐ Λ (Jt ⊔ (maximalIdeal Λ).map c))
      Ideal.Quotient.mk_surjective
  -- Step 1: `R ⧸ (t)` is a finite `Λ`-module.
  have hfinJt : Module.Finite Λ (R ⧸ Jt) := by
    have hle : Jt ≤ Jt ⊔ (maximalIdeal Λ).map c := le_sup_left
    set M := R ⧸ Jt
    set N : Submodule Λ M := (maximalIdeal Λ) • ⊤
    set Q := R ⧸ (Jt ⊔ (maximalIdeal Λ).map c)
    set φ : M →ₗ[Λ] Q := (Ideal.Quotient.factorₐ Λ hle).toLinearMap with hφdef
    have hφ : Function.Surjective φ := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk Jt x, rfl⟩
    have hker : ∀ z, φ z = 0 → z ∈ N := by
      intro z hz
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy : y ∈ Jt ⊔ (maximalIdeal Λ).map c := Ideal.Quotient.eq_zero_iff_mem.mp hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      have hab : (Ideal.Quotient.mk Jt) (a + b) = (Ideal.Quotient.mk Jt) b := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
      rw [hab]
      change (Ideal.Quotient.mk Jt) b ∈
        ((maximalIdeal Λ) • ⊤ : Submodule Λ (R ⧸ Jt))
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      have h1 : (Ideal.Quotient.mk Jt) b ∈
          Ideal.map (Ideal.Quotient.mk Jt) ((maximalIdeal Λ).map c) :=
        Ideal.mem_map_of_mem _ hb
      rwa [Ideal.map_map] at h1
    have hker_le : (LinearMap.ker φ : Submodule Λ M) ≤ N := fun z hz => hker z hz
    have : IsHausdorff (maximalIdeal Λ) M :=
      IsHausdorff.of_map (I := maximalIdeal Λ) (J := maximalIdeal R) hmle
    have hfinQ : Module.Finite Λ Q := hfinK
    have hfinquot : Module.Finite Λ (M ⧸ N) := by
      let eQ : Q ≃ₗ[Λ] M ⧸ LinearMap.ker φ := (φ.quotKerEquivOfSurjective hφ).symm
      let ψ : M ⧸ LinearMap.ker φ →ₗ[Λ] M ⧸ N :=
        Submodule.mapQ (LinearMap.ker φ) N LinearMap.id hker_le
      have hψ : Function.Surjective ψ := fun y => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
        exact ⟨Submodule.Quotient.mk x, rfl⟩
      exact Module.Finite.of_surjective (ψ.comp eQ.toLinearMap) (hψ.comp eQ.surjective)
    exact Module.Finite.of_finite_quotient_smul_top (maximalIdeal Λ) M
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
    IsHausdorff.of_map (I := I) (J := maximalIdeal R) (le_of_eq_of_le hmapI hJtle)
  have heq : (I • ⊤ : Submodule (MvPowerSeries (Fin e) Λ) R) =
      Jt.restrictScalars (MvPowerSeries (Fin e) Λ) := by
    have halg : (algebraMap (MvPowerSeries (Fin e) Λ) R :
        MvPowerSeries (Fin e) Λ →+* R) = F := by
      ext x; rfl
    rw [Ideal.smul_top_eq_map, halg, hmapI]
  have hfinBquot : Module.Finite (MvPowerSeries (Fin e) Λ)
      (R ⧸ (I • ⊤ : Submodule (MvPowerSeries (Fin e) Λ) R)) := by
    rw [heq]
    exact Module.Finite.equiv
      (Submodule.Quotient.restrictScalarsEquiv (MvPowerSeries (Fin e) Λ) Jt).symm
  exact Module.Finite.of_finite_quotient_smul_top I R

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

/-! ## Local homomorphisms -/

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
    have := RingEquiv.isArtinianRing
      (DoubleQuot.quotQuotEquivQuotSup J0 (Ideal.span (Set.range t)))
    rwa [sup_comm] at this
  have hdimR : ringKrullDim (R ⧸ J0) = ((e : ℕ) : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hscard]
    norm_cast
  obtain ⟨F, hFC, hX⟩ := MvPowerSeries.exists_ringHom_of_isAdicComplete
    (I := maximalIdeal R) c htm
  have hC : ∀ x, F (MvPowerSeries.C x) = c x := fun x => RingHom.congr_fun hFC x
  have hfin : F.Finite := finite_of_mvPowerSeries_eval c hres t htm hart F hC hX
  have : IsLocalHom F := isLocalHom_of_finite F hfin
  refine ⟨e, F, ?_, hfin⟩
  refine RingHom.injective_of_isIntegral_of_ringKrullDim_le F hfin.to_isIntegral ?_
  calc ringKrullDim (MvPowerSeries (Fin e) Λ)
      = ringKrullDim Λ + Nat.card (Fin e) :=
        TauCeti.MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite
    _ = ringKrullDim Λ + (e : ℕ) := by simp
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
