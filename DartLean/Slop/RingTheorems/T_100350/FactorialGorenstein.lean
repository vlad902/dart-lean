module

public import DartLean.Slop.Completion.CohenFiniteSubring
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
public import MathlibPRs.PR29533.RingTheory.CohenMacaulay.Maximal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import MathlibPRs.PR33380.RingTheory.Gorenstein.CohenMacaulay

/-! # A complete Cohen–Macaulay local UFD is Gorenstein

Main result: `DartLean.FactorialGorenstein.isGorensteinLocalRing_of_ufd`.  A Cohen–Macaulay
local factorial domain `R` that is `𝔪`-adically complete is Gorenstein (Murthy's theorem; Bruns
and Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Univ. Press 1998, Cor. 3.3.19, with
Cor. 3.3.8 for the canonical module of a complete CM ring).  The formalization assumes
`IsNoetherianRing R`, `IsDomain R`, `UniqueFactorizationMonoid R` and `IsAdicComplete`; it uses
no canonical-module theory, working directly with `ω = Hom_A(R, A)`.

Proof route:
* Cohen's structure theorem (`exists_isRegularLocalRing_injective_finite`) makes `R` finite over
  a regular local ring `A`, which is a UFD (`TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`).
* `R` is maximal Cohen–Macaulay over `A`, hence free
  (`free_of_isMaximalCohenMacaulay_of_isRegularLocalRing`); a regular system of parameters of
  `A` is `R`-regular.
* `exists_generator`: `Hom_A(R, A)` is cyclic over `R` (action `twist`).  A maximal ideal
  `twistIdeal φ₀ c ≅ Hom_A(R, A)` lies in no principal prime, and `exists_det_of_injective`
  with `eq_top_of_linearEquiv` (determinant over the UFD `A` plus incomparability) forces it to
  be `R`.
* `mem_map_of_forall` (nondegenerate pairing `(r, s) ↦ ψ(rs)`), `exists_sub_mem_of_socle` and
  `isPrincipal_top_hom`: `R/𝔪_A R` has one-dimensional socle.
* `isGorensteinLocalRing_of_ufd` concludes via `ext_isPrincipal_iff` and
  `isGroensteinLocalRing_tfae` (type-one criterion, mathlib PR #33380).

Used by the rule `T_100350` (`DartLean/Slop/RingTheorems/T_100350.lean`), whose hypothesis
"complete local" is `P_143`.
-/

@[expose] public section

namespace DartLean

namespace FactorialGorenstein

open IsLocalRing

section Det

variable {A M N : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- An injective linear map `f : M → N` between free modules with bases indexed by the same finite
type has a nonzero "determinant" `δ` with `δ N ⊆ f M`, and `δ ∣ sⁿ` whenever `s N ⊆ f M`. -/
theorem exists_det_of_injective {ι : Type*} [Fintype ι] (bM : Module.Basis ι A M)
    (bN : Module.Basis ι A N) (f : M →ₗ[A] N) (hf : Function.Injective f) :
    ∃ δ : A, δ ≠ 0 ∧ (∀ y, ∃ x, f x = δ • y) ∧
      ∀ s : A, (∀ y, ∃ x, f x = s • y) → δ ∣ s ^ Fintype.card ι := by
  classical
  set Mat := LinearMap.toMatrix bM bN f with hMat
  have key : ∀ x, Mat.mulVec (bM.equivFun x) = bN.equivFun (f x) := fun x ↦ by
    simpa [hMat] using LinearMap.toMatrix_mulVec_repr bM bN f x
  have key' : ∀ v, Mat.mulVec v = bN.equivFun (f (bM.equivFun.symm v)) := fun v ↦ by
    rw [← key, LinearEquiv.apply_symm_apply]
  refine ⟨Mat.det, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv0
    have h1 : f (bM.equivFun.symm v) = 0 := by
      apply bN.equivFun.injective
      rw [← key', hv, map_zero]
    have h2 := hf (h1.trans (map_zero f).symm)
    have h3 := congrArg bM.equivFun h2
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  · intro y
    refine ⟨bM.equivFun.symm (Mat.cramer (bN.equivFun y)), ?_⟩
    apply bN.equivFun.injective
    rw [← key', Matrix.mulVec_cramer, map_smul]
  · intro s hs
    choose g hg using fun j ↦ hs (bN j)
    let V : Matrix ι ι A := Matrix.of fun i j ↦ bM.equivFun (g j) i
    have hMV : Mat * V = s • (1 : Matrix ι ι A) := by
      ext i j
      have := congrFun (key (g j)) i
      rw [hg j] at this
      simp only [Matrix.mulVec, dotProduct] at this
      simp only [Matrix.mul_apply, V, Matrix.of_apply]
      rw [this]
      simp [Matrix.one_apply, Finsupp.single_apply]
    have hdet := congrArg Matrix.det hMV
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    exact ⟨V.det, hdet.symm⟩

end Det

section Final

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [IsDomain A] [IsDomain R]
  [UniqueFactorizationMonoid A] [UniqueFactorizationMonoid R] [Algebra.IsIntegral A R]

/-- **Divisorial step.**  Let `R` be a factorial domain, finite free over a factorial domain `A`.
A nonzero ideal `J` of `R` that is free over `A` of the same rank as `R` and lies in no principal
prime ideal is all of `R`.  (If `J ≠ R`, the determinant of `J ↪ R` has a prime factor `π`;
then `J ∩ A ⊆ πA`, so some prime `P ⊇ J` lies over a prime inside `πA`; but `P` contains a
principal prime `ρR ⊊ P`, and incomparability squeezes a nonzero prime of `A` strictly
below `πA`.) -/
theorem eq_top_of_linearEquiv {ι : Type*} [Finite ι] (b : Module.Basis ι A R)
    (J : Ideal R) (hJ0 : J ≠ ⊥) (e : (J.restrictScalars A) ≃ₗ[A] R)
    (hJ : ∀ ρ : R, Prime ρ → ¬ J ≤ Ideal.span {ρ}) : J = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  let f : R →ₗ[A] R := (J.restrictScalars A).subtype ∘ₗ e.symm.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hrange : ∀ x, f x ∈ J := fun x ↦ (e.symm x).property
  have hrange' : ∀ y ∈ J, ∃ x, f x = y := fun y hy ↦ ⟨e ⟨y, hy⟩, by simp [f]⟩
  obtain ⟨δ, hδ0, hδ, hdvd⟩ := exists_det_of_injective b b f hf
  by_cases hu : IsUnit δ
  · obtain ⟨x, hx⟩ := hδ 1
    have hmem : algebraMap A R δ ∈ J := by
      rw [Algebra.algebraMap_eq_smul_one, ← hx]; exact hrange x
    exact Ideal.eq_top_of_isUnit_mem _ hmem (hu.map _)
  exfalso
  obtain ⟨π, hπirr, hπδ⟩ := WfDvdMonoid.exists_irreducible_factor hu hδ0
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπirr
  have hcomap : ∀ a : A, algebraMap A R a ∈ J → π ∣ a := by
    intro a ha
    have h1 : δ ∣ a ^ Fintype.card ι := hdvd a fun y ↦ hrange' _ (by
      rw [Algebra.smul_def]; exact J.mul_mem_right y ha)
    exact hπ.dvd_of_dvd_pow (hπδ.trans h1)
  have hπprime : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  let S : Submonoid R := (Ideal.span {π}).primeCompl.map (algebraMap A R)
  have hS : ∀ a : A, a ∉ Ideal.span {π} → algebraMap A R a ∈ S := fun a ha ↦
    Submonoid.mem_map_of_mem _ (show a ∈ (Ideal.span {π}).primeCompl from ha)
  have hdisj : Disjoint (J : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    intro y hyJ hyS
    obtain ⟨a, ha, rfl⟩ := Submonoid.mem_map.mp hyS
    exact ha (Ideal.mem_span_singleton.mpr (hcomap a hyJ))
  obtain ⟨P, hP, hJP, hPS⟩ := Ideal.exists_le_prime_disjoint J S hdisj
  have hPcomap : P.under A ≤ Ideal.span {π} := by
    intro a ha
    by_contra hna
    exact Set.disjoint_left.mp hPS ha (hS a hna)
  have hP0 : P ≠ ⊥ := fun h ↦ hJ0 (le_bot_iff.mp (h ▸ hJP))
  obtain ⟨ρ, hρP, hρ⟩ := hP.exists_mem_prime_of_ne_bot hP0
  have hρprime : (Ideal.span {ρ}).IsPrime := (Ideal.span_singleton_prime hρ.ne_zero).mpr hρ
  have hlt : Ideal.span {ρ} < P := lt_of_le_of_ne
    ((Ideal.span_singleton_le_iff_mem P).mpr hρP) (fun h ↦ hJ ρ hρ (h ▸ hJP))
  have hlt' := Ideal.IsIntegral.under_lt_under (R := A) hlt
  have hne : (Ideal.span {ρ}).under A ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (R := A)
    (by simpa using hρ.ne_zero)
  obtain ⟨π', hπ'mem, hπ'⟩ :=
    (Ideal.IsPrime.under A (Ideal.span {ρ})).exists_mem_prime_of_ne_bot hne
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hPcomap (hlt'.le hπ'mem))
  have hcu : IsUnit c := (hπ'.irreducible.isUnit_or_isUnit hc).resolve_left hπ.not_isUnit
  have hπmem : π ∈ (Ideal.span {ρ}).under A := by
    have : π = π' * ↑(hcu.unit⁻¹) := by
      rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ hπ'mem
  have hle : Ideal.span {π} ≤ (Ideal.span {ρ}).under A :=
    (Ideal.span_singleton_le_iff_mem _).mpr hπmem
  exact lt_irrefl _ ((hle.trans_lt hlt').trans_le hPcomap)

end Final

section Dual

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]

/-- The functional `s ↦ φ (r * s)`: the `R`-module structure of `Hom_A(R, A)`. -/
def twist (φ : R →ₗ[A] A) : R →ₗ[A] (R →ₗ[A] A) where
  toFun r := φ ∘ₗ LinearMap.mulLeft A r
  map_add' a b := by ext; simp [add_mul]
  map_smul' c a := by ext; simp

@[simp] theorem twist_apply (φ : R →ₗ[A] A) (r s : R) : twist φ r s = φ (r * s) := rfl

theorem twist_twist (φ : R →ₗ[A] A) (a b : R) : twist (twist φ a) b = twist φ (a * b) := by
  ext s; simp [mul_assoc]

theorem twist_smul (φ : R →ₗ[A] A) (c : A) (r : R) : twist (c • φ) r = c • twist φ r := by
  ext s; simp

theorem twist_one (φ : R →ₗ[A] A) : twist φ 1 = φ := by ext s; simp

theorem smul_cancel [IsDomain A] {c : A} (hc : c ≠ 0) {φ φ' : R →ₗ[A] A}
    (h : c • φ = c • φ') : φ = φ' := by
  ext s
  have := LinearMap.congr_fun h s
  simp only [LinearMap.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hc this

variable [IsDomain A] [IsDomain R] [Algebra.IsIntegral A R]

/-- In an integral extension of domains every nonzero `r` divides a nonzero element of `A`. -/
theorem exists_algebraMap_eq_mul {r : R} (hr : r ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∃ t : R, algebraMap A R a = r * t := by
  have hne := Ideal.IsIntegral.under_ne_bot (R := A) (I := Ideal.span {r}) (by simpa using hr)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (show algebraMap A R a ∈ Ideal.span {r} from ha)
  exact ⟨a, ha0, t, by rw [← ht, mul_comm]⟩

/-- `Hom_A(R, A)` is a faithful (torsion-free) `R`-module. -/
theorem twist_ne_zero {φ : R →ₗ[A] A} (hφ : φ ≠ 0) {r : R} (hr : r ≠ 0) : twist φ r ≠ 0 := by
  obtain ⟨a, ha, t, ht⟩ := exists_algebraMap_eq_mul (A := A) hr
  intro h
  apply hφ
  ext s
  have h1 : twist φ r (t * s) = 0 := by rw [h]; rfl
  rw [twist_apply, ← mul_assoc, ← ht, ← Algebra.smul_def, map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left ha

theorem twist_injective {φ : R →ₗ[A] A} (hφ : φ ≠ 0) : Function.Injective (twist φ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  by_contra h
  exact twist_ne_zero hφ h hr

/-- The ideal of `t` with `φ₀ (t · -) ∈ c • Hom_A(R, A)`. -/
def twistIdeal (φ₀ : R →ₗ[A] A) (c : A) : Ideal R where
  carrier := {t | ∃ φ, twist φ₀ t = c • φ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨φ, hφ⟩ ⟨φ', hφ'⟩
    exact ⟨φ + φ', by rw [map_add, hφ, hφ', smul_add]⟩
  smul_mem' := by
    rintro r t ⟨φ, hφ⟩
    refine ⟨twist φ r, ?_⟩
    rw [smul_eq_mul, mul_comm, ← twist_twist, hφ, twist_smul]

omit [IsDomain A] [IsDomain R] [Algebra.IsIntegral A R] in
theorem mem_twistIdeal {φ₀ : R →ₗ[A] A} {c : A} {t : R} :
    t ∈ twistIdeal φ₀ c ↔ ∃ φ, twist φ₀ t = c • φ := Iff.rfl

variable [UniqueFactorizationMonoid A] [UniqueFactorizationMonoid R]

/-- **The canonical module is free of rank one.**  If `R` is a local factorial domain, finite and
free over a factorial domain `A`, then `ω = Hom_A(R, A)` is a cyclic `R`-module: there is
`ψ ∈ ω` with every `φ ∈ ω` of the form `φ = ψ (r · -)`. -/
theorem exists_generator [IsNoetherianRing R] [IsLocalRing R] [Module.Free A R]
    [Module.Finite A R] :
    ∃ ψ : R →ₗ[A] A, ∀ φ : R →ₗ[A] A, ∃ r : R, twist ψ r = φ := by
  classical
  let ι := Module.Free.ChooseBasisIndex A R
  let b : Module.Basis ι A R := Module.Free.chooseBasis A R
  let bD : Module.Basis ι A (R →ₗ[A] A) := b.dualBasis
  obtain ⟨i₀⟩ : Nonempty ι := b.index_nonempty
  -- the family of candidate ideals
  let 𝒮 : Set (Ideal R) := {J | ∃ (φ₀ : R →ₗ[A] A) (c : A), φ₀ ≠ 0 ∧ c ≠ 0 ∧ J = twistIdeal φ₀ c ∧
    ∀ φ, ∃ t, twist φ₀ t = c • φ}
  have hne : 𝒮.Nonempty := by
    have hφ₀ : bD i₀ ≠ 0 := bD.ne_zero i₀
    obtain ⟨δ, hδ0, hδ, -⟩ := exists_det_of_injective b bD (twist (bD i₀)) (twist_injective hφ₀)
    exact ⟨_, bD i₀, δ, hφ₀, hδ0, rfl, hδ⟩
  obtain ⟨J, ⟨φ₀, c, hφ₀, hc, rfl, hS⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) 𝒮 hne
  -- `J ≠ ⊥`
  have hJ0 : twistIdeal φ₀ c ≠ ⊥ := by
    obtain ⟨t, ht⟩ := hS φ₀
    intro hbot
    have ht0 : t = 0 := by
      have : t ∈ twistIdeal φ₀ c := ⟨φ₀, ht⟩
      rw [hbot] at this
      exact this
    rw [ht0, map_zero] at ht
    exact hφ₀ (smul_cancel hc (by rw [← ht, smul_zero]))
  -- `J` lies in no principal prime
  have hJρ : ∀ ρ : R, Prime ρ → ¬ twistIdeal φ₀ c ≤ Ideal.span {ρ} := by
    intro ρ hρ hle
    have hS' : ∀ φ, ∃ t, twist (twist φ₀ ρ) t = c • φ := by
      intro φ
      obtain ⟨t, ht⟩ := hS φ
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hle ⟨φ, ht⟩)
      exact ⟨a, by rw [twist_twist, mul_comm, ht]⟩
    have hmem' : twistIdeal (twist φ₀ ρ) c ∈ 𝒮 :=
      ⟨_, c, twist_ne_zero hφ₀ hρ.ne_zero, hc, rfl, hS'⟩
    have hle' : twistIdeal φ₀ c ≤ twistIdeal (twist φ₀ ρ) c := by
      intro t ht
      obtain ⟨φ, hφ⟩ := (twistIdeal φ₀ c).mul_mem_left ρ ht
      exact ⟨φ, by rw [twist_twist, hφ]⟩
    have heq : twistIdeal φ₀ c = twistIdeal (twist φ₀ ρ) c := by
      by_contra hne'
      exact hmax _ hmem' (lt_of_le_of_ne hle' hne')
    have hsmul : twistIdeal φ₀ c ≤ Ideal.span {ρ} • twistIdeal φ₀ c := by
      intro t ht
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hle ht)
      have ha : a ∈ twistIdeal (twist φ₀ ρ) c := by
        obtain ⟨φ, hφ⟩ := ht
        exact ⟨φ, by rw [twist_twist, mul_comm, hφ]⟩
      rw [← heq] at ha
      rw [smul_eq_mul, mul_comm a ρ]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self ρ) ha
    refine hJ0 (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _
      (IsNoetherian.noetherian _) hsmul ?_)
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_le,
      Set.singleton_subset_iff]
    exact (IsLocalRing.mem_maximalIdeal ρ).mpr hρ.not_isUnit
  -- `J ≅ R` as `A`-modules
  have hT := twist_injective hφ₀
  let eT := LinearEquiv.ofInjective (twist φ₀) hT
  let h : (R →ₗ[A] A) →ₗ[A] LinearMap.range (twist φ₀) :=
    { toFun := fun φ ↦ ⟨c • φ, by obtain ⟨t, ht⟩ := hS φ; exact ⟨t, ht⟩⟩
      map_add' := fun φ φ' ↦ by ext; simp [smul_add]
      map_smul' := fun a φ ↦ by ext; simp [smul_comm a c] }
  let g : (R →ₗ[A] A) →ₗ[A] R := eT.symm.toLinearMap ∘ₗ h
  have hg_spec : ∀ φ, twist φ₀ (g φ) = c • φ := fun φ ↦ by
    simp [eT, g, h]
  have hg : Function.Injective g := by
    intro φ φ' hφφ'
    apply smul_cancel hc
    rw [← hg_spec, ← hg_spec, hφφ']
  have hrange : LinearMap.range g = (twistIdeal φ₀ c).restrictScalars A := by
    ext t
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ, hg_spec φ⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨φ, hT ((hg_spec φ).trans hφ.symm)⟩
  let e : (twistIdeal φ₀ c).restrictScalars A ≃ₗ[A] R :=
    (LinearEquiv.ofEq _ _ hrange).symm ≪≫ₗ (LinearEquiv.ofInjective g hg).symm ≪≫ₗ
      bD.equiv b (Equiv.refl ι)
  have htop := eq_top_of_linearEquiv b _ hJ0 e hJρ
  obtain ⟨ψ, hψ⟩ : (1 : R) ∈ twistIdeal φ₀ c := htop ▸ Submodule.mem_top
  rw [twist_one] at hψ
  refine ⟨ψ, fun φ ↦ ?_⟩
  obtain ⟨t, ht⟩ := hS φ
  refine ⟨t, smul_cancel hc ?_⟩
  rw [← twist_smul, ← hψ, ht]

end Dual

section Socle

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [IsLocalRing A] [IsLocalRing R]
  [IsLocalHom (algebraMap A R)]

/-- An `A`-linear map `R → M` vanishing on `𝔪_R`, as an `A`-linear map on `k_R`. -/
noncomputable def descendA (f : R →ₗ[A] ResidueField A) (hf : ∀ t ∈ maximalIdeal R, f t = 0) :
    ResidueField R →ₗ[A] ResidueField A :=
  ((maximalIdeal R).restrictScalars A).liftQ f (fun t ht ↦ hf t ht) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv A (maximalIdeal R)).symm.toLinearMap

/-- An `A`-linear functional `R → k_A` vanishing on `𝔪_R`, as a `k_A`-linear functional on
`k_R`. -/
noncomputable def descend (f : R →ₗ[A] ResidueField A) (hf : ∀ t ∈ maximalIdeal R, f t = 0) :
    ResidueField R →ₗ[ResidueField A] ResidueField A :=
  LinearMap.extendScalarsOfSurjective (residue_surjective (R := A)) (descendA f hf)

theorem descend_residue (f : R →ₗ[A] ResidueField A) (hf : ∀ t ∈ maximalIdeal R, f t = 0)
    (t : R) : descend f hf (residue R t) = f t := rfl

omit [IsLocalRing R] [IsLocalHom (algebraMap A R)] in
/-- An `A`-linear map `R → A` sends `𝔪_A R` into `𝔪_A`. -/
theorem map_mem_of_mem_map (ψ : R →ₗ[A] A) {x : R}
    (hx : x ∈ (maximalIdeal A).map (algebraMap A R)) : ψ x ∈ maximalIdeal A := by
  have hx' : x ∈ (maximalIdeal A • (⊤ : Submodule A R)) := by
    rw [Ideal.smul_top_eq_map]; exact hx
  refine Submodule.smul_induction_on hx' (fun a ha s _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha
  · rw [map_add]; exact Ideal.add_mem _ hx hy

variable [IsDomain A] [IsDomain R] [Algebra.IsIntegral A R] [Module.Free A R] [Module.Finite A R]

omit [IsLocalHom (algebraMap A R)] in
/-- **Nondegeneracy** of the trace-like pairing `R/𝔪_A R × R/𝔪_A R → k_A`, `(r, s) ↦ ψ(rs)`,
for a generator `ψ` of `Hom_A(R, A)`. -/
theorem mem_map_of_forall {ψ : R →ₗ[A] A} (hψ : ∀ φ : R →ₗ[A] A, ∃ r : R, twist ψ r = φ)
    (r : R) (hr : ∀ s, ψ (r * s) ∈ maximalIdeal A) :
    r ∈ (maximalIdeal A).map (algebraMap A R) := by
  classical
  let ι := Module.Free.ChooseBasisIndex A R
  let b : Module.Basis ι A R := Module.Free.chooseBasis A R
  choose rr hrr using fun i ↦ hψ (b.coord i)
  have hψ0 : ψ ≠ 0 := by
    obtain ⟨i₀⟩ : Nonempty ι := b.index_nonempty
    intro h0
    have := LinearMap.congr_fun (hrr i₀) (b i₀)
    simp [h0] at this
  have heq : twist ψ r = twist ψ (∑ i, ψ (r * b i) • rr i) := by
    rw [map_sum]
    simp_rw [map_smul, hrr]
    exact (b.sum_dual_apply_smul_coord (twist ψ r)).symm
  rw [twist_injective hψ0 heq]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hr _))

/-- **The socle of `R/𝔪_A R` is one-dimensional**: two socle elements `y ∉ 𝔪_A R` and `z` satisfy
`z ≡ a y` for some `a ∈ R`.  Via the generator `ψ`, a socle element `y` gives the `k_A`-linear
functional `ȳ ↦ ψ(y ·)` on `k_R`; these are all multiples of one, because `k_R → Hom_{k_A}(k_R, k_A)`,
`a ↦ g(a ·)` is injective for `g ≠ 0`, hence bijective by dimension count. -/
theorem exists_sub_mem_of_socle {ψ : R →ₗ[A] A} (hψ : ∀ φ : R →ₗ[A] A, ∃ r : R, twist ψ r = φ)
    {y z : R} (hy : ∀ t ∈ maximalIdeal R, t * y ∈ (maximalIdeal A).map (algebraMap A R))
    (hz : ∀ t ∈ maximalIdeal R, t * z ∈ (maximalIdeal A).map (algebraMap A R))
    (hy0 : y ∉ (maximalIdeal A).map (algebraMap A R)) :
    ∃ a : R, z - a * y ∈ (maximalIdeal A).map (algebraMap A R) := by
  classical
  set I0 := (maximalIdeal A).map (algebraMap A R)
  let K' := ResidueField A
  let K := ResidueField R
  let fy : R →ₗ[A] K' := Algebra.linearMap A K' ∘ₗ twist ψ y
  let fz : R →ₗ[A] K' := Algebra.linearMap A K' ∘ₗ twist ψ z
  have hfy : ∀ t ∈ maximalIdeal R, fy t = 0 := fun t ht ↦ by
    simp only [fy, LinearMap.comp_apply, twist_apply, Algebra.linearMap_apply]
    rw [IsLocalRing.ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact map_mem_of_mem_map ψ (by rw [mul_comm]; exact hy t ht)
  have hfz : ∀ t ∈ maximalIdeal R, fz t = 0 := fun t ht ↦ by
    simp only [fz, LinearMap.comp_apply, twist_apply, Algebra.linearMap_apply]
    rw [IsLocalRing.ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact map_mem_of_mem_map ψ (by rw [mul_comm]; exact hz t ht)
  let gy := descend fy hfy
  let gz := descend fz hfz
  have hgy : ∀ t, gy (residue R t) = residue A (ψ (y * t)) := fun t ↦ descend_residue fy hfy t
  have hgz : ∀ t, gz (residue R t) = residue A (ψ (z * t)) := fun t ↦ descend_residue fz hfz t
  have hgy0 : gy ≠ 0 := by
    intro h0
    apply hy0
    refine mem_map_of_forall hψ y fun s ↦ ?_
    rw [← residue_eq_zero_iff, ← hgy, h0, LinearMap.zero_apply]
  let T : K →ₗ[K'] Module.Dual K' K :=
    { toFun := fun a ↦ gy ∘ₗ LinearMap.mulLeft K' a
      map_add' := fun a b ↦ by ext x; simp [add_mul]
      map_smul' := fun c a ↦ by ext x; simp }
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra hne
    apply hgy0
    ext x
    have := LinearMap.congr_fun ha (a⁻¹ * x)
    simpa [T, ← mul_assoc, mul_inv_cancel₀ hne] using this
  have hTs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hT
  obtain ⟨a, ha⟩ := hTs gz
  obtain ⟨a', rfl⟩ := residue_surjective a
  refine ⟨a', mem_map_of_forall hψ _ fun s ↦ ?_⟩
  have h1 := LinearMap.congr_fun ha (residue R s)
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ← map_mul, hgy, hgz] at h1
  rw [← residue_eq_zero_iff, sub_mul, map_sub, map_sub, ← h1, sub_eq_zero]
  congr 2
  ring

/-- `Hom_R(k_R, R/𝔪_A R)` is a cyclic `R`-module (`R/𝔪_A R` has one-dimensional socle). -/
theorem isPrincipal_top_hom {ψ : R →ₗ[A] A} (hψ : ∀ φ : R →ₗ[A] A, ∃ r : R, twist ψ r = φ) :
    (⊤ : Submodule R
      (R ⧸ maximalIdeal R →ₗ[R] R ⧸ (maximalIdeal A).map (algebraMap A R))).IsPrincipal := by
  classical
  set I0 := (maximalIdeal A).map (algebraMap A R)
  have hmk : ∀ s : R, Ideal.Quotient.mk (maximalIdeal R) s = s • (1 : R ⧸ maximalIdeal R) :=
    fun s ↦ by rw [Algebra.smul_def, mul_one]; rfl
  have hmk' : ∀ s z : R, s • Ideal.Quotient.mk I0 z = Ideal.Quotient.mk I0 (s * z) :=
    fun s z ↦ by rw [Algebra.smul_def, map_mul]; rfl
  have hext : ∀ f g : R ⧸ maximalIdeal R →ₗ[R] R ⧸ I0, f 1 = g 1 → f = g := by
    intro f g h
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hmk, map_smul, map_smul, h]
  have hsoc : ∀ (f : R ⧸ maximalIdeal R →ₗ[R] R ⧸ I0) (y : R), Ideal.Quotient.mk I0 y = f 1 →
      ∀ t ∈ maximalIdeal R, t * y ∈ I0 := by
    intro f y hy t ht
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hmk', hy, ← map_smul, ← hmk,
      Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  by_cases h : ∀ f : R ⧸ maximalIdeal R →ₗ[R] R ⧸ I0, f = 0
  · refine ⟨⟨0, ?_⟩⟩
    rw [Submodule.span_zero_singleton, eq_bot_iff]
    intro f _
    simp [h f]
  push Not at h
  obtain ⟨f₀, hf₀⟩ := h
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f₀ 1)
  have hy0 : y ∉ I0 := by
    intro hyI
    apply hf₀
    refine hext _ _ ?_
    rw [← hy, Ideal.Quotient.eq_zero_iff_mem.mpr hyI, LinearMap.zero_apply]
  refine ⟨⟨f₀, (eq_top_iff.mpr fun f _ ↦ Submodule.mem_span_singleton.mpr ?_).symm⟩⟩
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (f 1)
  obtain ⟨a, ha⟩ := exists_sub_mem_of_socle hψ (hsoc f₀ y hy) (hsoc f z hz) hy0
  refine ⟨a, hext _ _ ?_⟩
  rw [LinearMap.smul_apply, ← hy, ← hz, hmk', Ideal.Quotient.eq]
  rw [← neg_mem_iff, neg_sub]
  exact ha

end Socle

section Main

universe u

open RingTheory.Sequence

/-- **Murthy's theorem, complete case** (Bruns–Herzog, *Cohen–Macaulay Rings*, Cor. 3.3.19 with
Cor. 3.3.8): a complete Cohen–Macaulay local factorial domain is Gorenstein.

Write `R` as a finite extension of a regular local ring `A` (Cohen, Stacks 032D); `R` is CM so it
is free over `A`, and `ω = Hom_A(R, A)` is a free `R`-module of rank one
(`exists_generator`).  Reducing modulo a regular system of parameters of `A` (which is an
`R`-regular sequence of length `dim R`), `R/𝔪_A R` has one-dimensional socle
(`isPrincipal_top_hom`), i.e. `R` has type one. -/
theorem isGorensteinLocalRing_of_ufd (R : Type u) [CommRing R] [IsCohenMacaulayLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsAdicComplete (maximalIdeal R) R] :
    IsGorensteinLocalRing R := by
  classical
  obtain ⟨A, _, _, F, hinj, hfin⟩ := exists_isRegularLocalRing_injective_finite R
  let : Algebra A R := F.toAlgebra
  have : Module.Finite A R := hfin
  have : IsLocalHom (algebraMap A R) := isLocalHom_of_finite F hfin
  have : Algebra.IsIntegral A R := inferInstance
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hinj
  have : UniqueFactorizationMonoid A := inferInstance
  have : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  -- `dim R = dim A`
  have hdimle : ringKrullDim R ≤ ringKrullDim A := TauCeti.ringKrullDim_le_of_isIntegral
  have hdimge : ringKrullDim A ≤ ringKrullDim R := by
    have := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
      (maximalIdeal R)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, this]
    exact_mod_cast le_self_add
  obtain ⟨d, hd⟩ := FiniteRingKrullDim.ringKrullDim_eq_nat (R := A)
  have hdR : ringKrullDim R = d := (le_antisymm hdimle hdimge).trans hd
  -- a regular system of parameters of `A`
  have fg' : (maximalIdeal A).FG := (maximalIdeal A).fg_of_isNoetherianRing
  have : Fintype (maximalIdeal A).generators := (Submodule.FG.finite_generators fg').fintype
  set rs : List A := (maximalIdeal A).generators.toFinset.toList with hrs
  have hlen : rs.length = d := by
    have h1 : ringKrullDim A = ((maximalIdeal A).generators.toFinset.card : ℕ∞) := by
      rw [← (isRegularLocalRing_iff A).mp ‹_›, ← Set.ncard_eq_toFinset_card',
        Submodule.FG.generators_ncard fg']
      rfl
    rw [hd] at h1
    rw [hrs, Finset.length_toList]
    exact_mod_cast h1.symm
  have hspan : Ideal.ofList rs = maximalIdeal A := by
    simpa [Ideal.ofList, hrs] using (maximalIdeal A).span_generators
  set rs' : List R := rs.map (algebraMap A R) with hrs'
  set I0 : Ideal R := (maximalIdeal A).map (algebraMap A R) with hI0
  have hofList : Ideal.ofList rs' = I0 := by
    rw [hI0, ← hspan, Ideal.ofList, Ideal.ofList, Ideal.map_span, hrs']
    congr 1
    ext x
    simp
  have hI0le : I0 ≤ maximalIdeal R := by
    rw [hI0, Ideal.map_le_iff_le_comap]
    exact ((IsLocalRing.local_hom_tfae (algebraMap A R)).out 1 4).mp ‹_›
  have hmin : maximalIdeal R ∈ (Ideal.ofList rs').minimalPrimes := by
    rw [hofList]
    refine ⟨⟨inferInstance, hI0le⟩, fun q ⟨hq, hIq⟩ _ ↦ ?_⟩
    have hle : maximalIdeal A ≤ q.comap (algebraMap A R) := Ideal.map_le_iff_le_comap.mp hIq
    have hcomap : q.comap (algebraMap A R) = maximalIdeal A :=
      ((maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.comap (algebraMap A R)).ne_top hle).symm
    have hqmax : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
      (algebraMap A R) (Algebra.IsIntegral.isIntegral) q (hcomap ▸ maximalIdeal.isMaximal A)
    exact (IsLocalRing.eq_maximalIdeal hqmax).ge
  have hreg : IsRegular R rs' := isRegular_of_maximalIdeal_mem_ofList_minimalPrimes rs' hmin
    (by rw [hrs', List.length_map, hlen, hdR])
  have hmem' : ∀ r ∈ rs', r ∈ maximalIdeal R := fun r hr ↦
    hI0le (hofList ▸ Ideal.subset_span hr)
  -- `R` is free over `A`
  have : (ModuleCat.of A R).IsMaximalCohenMacaulay := by
    rw [isMaximalCohenMacaulay_def]
    apply le_antisymm
    · exact (depth_le_supportDim (ModuleCat.of A R)).trans (Module.supportDim_le_ringKrullDim A R)
    · rw [hd, IsLocalRing.depth_eq_sSup_length_isRegular]
      have hregA : IsRegular (ModuleCat.of A R) rs := by
        refine ⟨(isWeaklyRegular_map_algebraMap_iff R R rs).mp hreg.toIsWeaklyRegular, ?_⟩
        intro htop
        have h1 : (1 : R) ∈ (Ideal.ofList rs • ⊤ : Submodule A (ModuleCat.of A R)) :=
          htop ▸ Submodule.mem_top
        rw [hspan, Ideal.smul_top_eq_map] at h1
        exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr (hI0le h1))
      have : (d : ℕ∞) ≤ sSup {(List.length rs : ℕ∞) | (rs : List A)
          (_ : RingTheory.Sequence.IsRegular (ModuleCat.of A R) rs)
          (_ : ∀ r ∈ rs, r ∈ maximalIdeal A)} :=
        le_sSup (show ((d : ℕ) : ℕ∞) ∈ _ from
          ⟨rs, hregA, fun r hr ↦ hspan ▸ Ideal.subset_span hr, by rw [hlen]⟩)
      exact_mod_cast this
  have : Module.Free A R := free_of_isMaximalCohenMacaulay_of_isRegularLocalRing (ModuleCat.of A R)
  obtain ⟨ψ, hψ⟩ := exists_generator (A := A) (R := R)
  have hprin := isPrincipal_top_hom hψ
  rw [← hI0, ← hofList] at hprin
  have hExt := (ext_isPrincipal_iff rs' hreg hmem').mpr hprin
  rw [hrs', List.length_map, hlen] at hExt
  have htfae := isGroensteinLocalRing_tfae d hdR
  have hCM : IsCohenMacaulayLocalRing R := inferInstance
  have h16 := htfae.out 1 6
  exact h16.mpr ⟨hCM, hExt⟩

end Main

end FactorialGorenstein

end DartLean
