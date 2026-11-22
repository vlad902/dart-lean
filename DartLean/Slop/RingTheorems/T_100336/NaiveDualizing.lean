module

public import DartLean.Slop.Valuation.RaynaudGruson
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.Valuation.Gauss

@[expose] public section

/-!
# Naive dualizing modules and Lyu's Corollary 24

Source: S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, §2.3–2.4 (Lemma 21, Theorem 22, Lemma 23, Corollary
24) and Lemma 26.
The field-level core comes first; the exported statements are at the end of the file.
-/

/-!
## The "primitive polynomial" divisibility lemma (Lyu Thm 22(i), Lemma 21)

Gauss's lemma over a valuation ring `V`: if `s ∉ 𝔪V[x]` and `C t ∣ s * q` then `C t ∣ q`
(`C_dvd_of_mul_eq_valuationRing`); globalized over a Prüfer domain `D`
(`C_dvd_of_forall_maximal`): if for every maximal `𝔪` there is a polynomial `p ∉ 𝔪D[x]` with
`C t ∣ p * α`, then `C t ∣ α`.  This is the content of "`P/fP` is `D`-torsion-free for `f`
primitive", the only input from the primitive polynomials in Lyu's Theorem 22(i).
-/

universe u

namespace DartLean

namespace T100336

open MvPolynomial IsLocalRing

/-- **Gauss's lemma over a valuation ring.** -/
theorem C_dvd_of_mul_eq_valuationRing {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    {σ : Type*} (s q r : MvPolynomial σ V) (t : V)
    (hs : s ∉ gaussIdeal σ (maximalIdeal V)) (h : s * q = C t * r) : C t ∣ q := by
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨a, g, ha, rfl, hg⟩ := exists_C_mul_notMem_gaussIdeal V q hq
  have hsg : s * g ∉ gaussIdeal σ (maximalIdeal V) := fun hmem =>
    ((isPrime_gaussIdeal σ (maximalIdeal V)).mem_or_mem hmem).elim hs hg
  rw [mem_gaussIdeal_iff] at hsg
  push Not at hsg
  obtain ⟨d, hd⟩ := hsg
  have hunit : IsUnit ((s * g).coeff d) := by
    by_contra hu
    exact hd ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hu))
  have h1 : (s * (C a * g)).coeff d = (C t * r).coeff d := by rw [h]
  have h2 : s * (C a * g) = C a * (s * g) := by ring
  rw [h2, coeff_C_mul, coeff_C_mul] at h1
  have : t ∣ a := by
    have : t ∣ a * (s * g).coeff d := ⟨_, h1⟩
    exact (IsUnit.dvd_mul_right hunit).mp this
  obtain ⟨b, rfl⟩ := this
  exact ⟨C b * g, by rw [C_mul]; ring⟩

variable {D : Type u} [CommRing D] [IsDomain D]

/-- **Globalization over a Prüfer domain.** -/
theorem C_dvd_of_forall_maximal (hpr : IsPrufer D) {n : ℕ} (α : MvPolynomial (Fin n) D) (t : D)
    (h : ∀ m : Ideal D, m.IsMaximal → ∃ p : MvPolynomial (Fin n) D, p ∉ gaussIdeal (Fin n) m ∧
      ∃ β : MvPolynomial (Fin n) D, p * α = C t * β) : C t ∣ α := by
  rw [C_dvd_iff_dvd_coeff]
  intro d
  set c := α.coeff d
  let I : Ideal D :=
    { carrier := {x | t ∣ x * c}
      add_mem' := fun {x y} hx hy => by simpa [add_mul] using dvd_add hx hy
      zero_mem' := by simp
      smul_mem' := fun a x hx => by
        simpa [smul_eq_mul, mul_assoc] using Dvd.dvd.mul_left hx a }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨p, hp, β, hpβ⟩ := h m hm
    have := hm.isPrime
    have := valuationRing_localization_atPrime hpr m
    let φ : MvPolynomial (Fin n) D →+* MvPolynomial (Fin n) (Localization.AtPrime m) :=
      MvPolynomial.map (algebraMap D (Localization.AtPrime m))
    have hφp : φ p ∉ gaussIdeal (Fin n) (maximalIdeal (Localization.AtPrime m)) := by
      rw [mem_gaussIdeal_iff] at hp ⊢
      push Not at hp ⊢
      obtain ⟨e, he⟩ := hp
      refine ⟨e, ?_⟩
      simp only [φ, coeff_map]
      rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m]
    have hmul : φ p * φ α = C (algebraMap D (Localization.AtPrime m) t) * φ β := by
      rw [← map_mul, hpβ, map_mul]; simp [φ]
    have hdvd := C_dvd_of_mul_eq_valuationRing _ _ _ _ hφp hmul
    rw [C_dvd_iff_dvd_coeff] at hdvd
    obtain ⟨z, hz⟩ := hdvd d
    simp only [φ, coeff_map] at hz
    obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    have h3 : algebraMap D (Localization.AtPrime m) (c * u) =
        algebraMap D (Localization.AtPrime m) (t * a) := by
      rw [map_mul, map_mul, hz, mul_assoc, IsLocalization.mk'_spec]
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists m.primeCompl _).mp h3
    have hsu : (s : D) * u ∈ I := by
      change t ∣ (s : D) * u * c
      exact ⟨s * a, by linear_combination hs⟩
    exact (m.primeCompl.mul_mem s.property u.property) (hle hsu)
  have : (1 : D) ∈ I := hI ▸ Submodule.mem_top
  simpa [I] using this

end T100336

/-!
## The naive dual `ω = Hom_P(B, P)` realised inside `F`

Setting: `P = D[x₁,…,xₙ]`, `K = Frac P`, `F ⊇ K` a field, `B ⊆ F` a `P`-subalgebra which is a
finitely generated `P`-module and spans `F` over `K`, and `τ : F →ₗ[K] K` a nonzero functional.
Lyu's `ω = Hom_P(B,P)` is identified (via `y ↦ τ(y ·)|_B`) with
`dualMod B τ = {y ∈ F | τ(y B) ⊆ P}`.  Exported: `dualMod`, `dualMod_fg` (Lyu Thm 22(ii): `ω` is
finitely generated, from 053G/coherence), `dualMod_ne_bot`, `mul_mem_dualMod` (`B·ω ⊆ ω`).
-/

namespace T100336

open MvPolynomial

variable {D : Type u} [CommRing D] [IsDomain D] {n : ℕ}
variable {K F : Type u} [Field K] [Field F]
  [Algebra (MvPolynomial (Fin n) D) K] [IsFractionRing (MvPolynomial (Fin n) D) K]
  [Algebra (MvPolynomial (Fin n) D) F] [Algebra K F]
  [IsScalarTower (MvPolynomial (Fin n) D) K F]

/-- `{y ∈ F | τ(y B) ⊆ P}`, the realisation of `Hom_P(B,P)` inside `F`. -/
def dualMod (B : Subalgebra (MvPolynomial (Fin n) D) F) (τ : F →ₗ[K] K) :
    Submodule (MvPolynomial (Fin n) D) F where
  carrier := {y | ∀ b ∈ B, τ (y * b) ∈ Set.range (algebraMap (MvPolynomial (Fin n) D) K)}
  add_mem' := fun {x y} hx hy b hb => by
    rw [add_mul, map_add]
    obtain ⟨p, hp⟩ := hx b hb
    obtain ⟨q, hq⟩ := hy b hb
    exact ⟨p + q, by rw [map_add, hp, hq]⟩
  zero_mem' := fun b hb => ⟨0, by simp⟩
  smul_mem' := fun p y hy b hb => by
    obtain ⟨q, hq⟩ := hy b hb
    refine ⟨p * q, ?_⟩
    rw [smul_mul_assoc, LinearMap.map_smul_of_tower, ← hq, map_mul, Algebra.smul_def]

omit [IsDomain D] [IsFractionRing (MvPolynomial (Fin n) D) K] in
theorem mem_dualMod_iff (B : Subalgebra (MvPolynomial (Fin n) D) F) (τ : F →ₗ[K] K) (y : F) :
    y ∈ dualMod B τ ↔ ∀ b ∈ B, ∃ q : MvPolynomial (Fin n) D, algebraMap _ K q = τ (y * b) :=
  Iff.rfl

omit [IsDomain D] [IsFractionRing (MvPolynomial (Fin n) D) K] in
/-- `B · ω ⊆ ω`. -/
theorem mul_mem_dualMod {B : Subalgebra (MvPolynomial (Fin n) D) F} {τ : F →ₗ[K] K} {b y : F}
    (hb : b ∈ B) (hy : y ∈ dualMod B τ) : b * y ∈ dualMod B τ := fun b' hb' => by
  have e : b * y * b' = y * (b * b') := by ring
  rw [e]
  exact hy (b * b') (B.mul_mem hb hb')

omit [IsDomain D] [IsFractionRing (MvPolynomial (Fin n) D) K] in
theorem mem_dualMod_of_forall_mem_gens {B : Subalgebra (MvPolynomial (Fin n) D) F} {τ : F →ₗ[K] K}
    {s : Finset F} (hs : Submodule.span (MvPolynomial (Fin n) D) (s : Set F) =
      Subalgebra.toSubmodule B) (y : F)
    (h : ∀ b ∈ s, τ (y * b) ∈ Set.range (algebraMap (MvPolynomial (Fin n) D) K)) :
    y ∈ dualMod B τ := by
  intro b hb
  have hb' : b ∈ Submodule.span (MvPolynomial (Fin n) D) (s : Set F) := hs ▸ hb
  clear hb
  induction hb' using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hz
    exact ⟨p + q, by rw [mul_add, map_add, map_add, hp, hq]⟩
  | smul p x _ hx =>
    obtain ⟨q, hq⟩ := hx
    refine ⟨p * q, ?_⟩
    rw [mul_smul_comm, LinearMap.map_smul_of_tower, ← hq, map_mul, Algebra.smul_def]

/-- **`ω = Hom_P(B,P)` is a finitely generated `P`-module** (Lyu Thm 22(ii), via coherence of
`P` = Glaz Cor 7.3.4 = `fg_ker_of_forall_smul_eq_zero`). -/
theorem dualMod_fg (hpr : IsPrufer D) (B : Subalgebra (MvPolynomial (Fin n) D) F)
    (hB : (Subalgebra.toSubmodule B).FG) (hFB : Submodule.span K (B : Set F) = ⊤)
    (τ : F →ₗ[K] K) (hτ : τ ≠ 0) : (dualMod B τ).FG := by
  classical
  obtain ⟨s, hs⟩ := hB
  let Φ : F →ₗ[K] (s → K) := LinearMap.pi fun b : s => τ ∘ₗ LinearMap.mulRight K (b : F)
  let W : Submodule K (s → K) := LinearMap.range Φ
  let ι' : (s → MvPolynomial (Fin n) D) →ₗ[MvPolynomial (Fin n) D] (s → K) :=
    (Algebra.linearMap (MvPolynomial (Fin n) D) K).compLeft s
  let Ψ : (s → MvPolynomial (Fin n) D) →ₗ[MvPolynomial (Fin n) D] ((s → K) ⧸ W) :=
    (W.mkQ).restrictScalars (MvPolynomial (Fin n) D) ∘ₗ ι'
  have hinjP : Function.Injective (algebraMap (MvPolynomial (Fin n) D) K) :=
    IsFractionRing.injective _ K
  have hN : ∀ d : D, d ≠ 0 → ∀ x : (s → K) ⧸ W,
      (C d : MvPolynomial (Fin n) D) • x = 0 → x = 0 := by
    intro d hd x hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    have hne : algebraMap (MvPolynomial (Fin n) D) K (C d) ≠ 0 :=
      (map_ne_zero_iff _ hinjP).mpr (by simpa using hd)
    have h2 : (algebraMap (MvPolynomial (Fin n) D) K (C d))⁻¹ •
        ((C d : MvPolynomial (Fin n) D) • v) = v := by
      rw [← algebraMap_smul K (C d : MvPolynomial (Fin n) D) v, smul_smul, inv_mul_cancel₀ hne,
        one_smul]
    exact h2 ▸ W.smul_mem _ hx
  have hk : (LinearMap.ker Ψ).FG := fg_ker_of_forall_smul_eq_zero hpr n hN Ψ
  have hsB : ∀ b ∈ s, b ∈ B := fun b hb => by
    have : b ∈ Subalgebra.toSubmodule B := hs ▸ Submodule.subset_span hb
    exact this
  have hΦ : ∀ (y : F) (b : s), Φ y b = τ (y * b) := fun y b => by simp [Φ]
  have hι : ∀ (w : s → MvPolynomial (Fin n) D) (b : s), ι' w b =
      algebraMap (MvPolynomial (Fin n) D) K (w b) := fun _ _ => rfl
  have hinj : Function.Injective (Φ.restrictScalars (MvPolynomial (Fin n) D)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h0 : ∀ b ∈ s, τ (y * b) = 0 := fun b hb => by
      rw [← hΦ y ⟨b, hb⟩]
      exact congrFun hy ⟨b, hb⟩
    have h1 : ∀ z ∈ Subalgebra.toSubmodule B, τ (y * z) = 0 := by
      intro z hz
      rw [← hs] at hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact h0 x hx
      | zero => simp
      | add x z _ _ hx hz => rw [mul_add, map_add, hx, hz, add_zero]
      | smul p x _ hx =>
        rw [mul_smul_comm, LinearMap.map_smul_of_tower, hx, smul_zero]
    have h2 : ∀ z : F, τ (y * z) = 0 := by
      intro z
      have hz : z ∈ Submodule.span K (B : Set F) := hFB ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem x hx => exact h1 x hx
      | zero => simp
      | add x z _ _ hx hz => rw [mul_add, map_add, hx, hz, add_zero]
      | smul k x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
    by_contra hy0
    obtain ⟨w, hw⟩ : ∃ w, τ w ≠ 0 := by
      by_contra hall
      exact hτ (LinearMap.ext fun w => by simpa using not_exists.mp hall w)
    apply hw
    have := h2 (y⁻¹ * w)
    rwa [← mul_assoc, mul_inv_cancel₀ hy0, one_mul] at this
  refine Submodule.fg_of_fg_map_injective (Φ.restrictScalars (MvPolynomial (Fin n) D)) hinj ?_
  have hmap : (dualMod B τ).map (Φ.restrictScalars (MvPolynomial (Fin n) D)) =
      (LinearMap.ker Ψ).map ι' := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, hy, rfl⟩
      choose q hq using fun b : s => hy b (hsB b b.property)
      refine ⟨q, ?_, ?_⟩
      · change Submodule.Quotient.mk (ι' q) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have : ι' q = Φ y := funext fun b => by rw [hι, hq, hΦ]
        exact this ▸ ⟨y, rfl⟩
      · funext b
        change ι' q b = Φ y b
        rw [hι, hq, hΦ]
    · rintro ⟨w, hw, rfl⟩
      have hw' : ι' w ∈ W := by
        have : Submodule.Quotient.mk (ι' w) = (0 : (s → K) ⧸ W) := hw
        exact (Submodule.Quotient.mk_eq_zero W).mp this
      obtain ⟨y, hy⟩ := hw'
      refine ⟨y, mem_dualMod_of_forall_mem_gens hs y fun b hb => ?_, hy⟩
      rw [← hΦ y ⟨b, hb⟩, hy]
      exact ⟨w ⟨b, hb⟩, (hι w ⟨b, hb⟩).symm⟩
  rw [hmap]
  exact hk.map _

omit [IsDomain D] in
theorem algebraMap_injective_of_isFractionRing (K : Type u) [Field K]
    [Algebra (MvPolynomial (Fin n) D) K] [IsFractionRing (MvPolynomial (Fin n) D) K]
    [Algebra K F] [IsScalarTower (MvPolynomial (Fin n) D) K F] :
    Function.Injective (algebraMap (MvPolynomial (Fin n) D) F) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) D) K F]
  exact (algebraMap K F).injective.comp (IsFractionRing.injective _ K)

/-- `ω ≠ 0`: clear denominators of `τ` on generators of `B`. -/
theorem dualMod_ne_bot (B : Subalgebra (MvPolynomial (Fin n) D) F)
    (hB : (Subalgebra.toSubmodule B).FG) (τ : F →ₗ[K] K) : dualMod B τ ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := hB
  have hden : ∀ b : F, ∃ (a c : MvPolynomial (Fin n) D), c ≠ 0 ∧
      algebraMap _ K c * τ b = algebraMap _ K a := fun b => by
    obtain ⟨a, c, hc, hac⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) D) (τ b)
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    refine ⟨a, c, hc0, ?_⟩
    rw [← hac]
    have : algebraMap (MvPolynomial (Fin n) D) K c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr hc0
    field_simp
  choose a c hc0 hac using hden
  set C0 : MvPolynomial (Fin n) D := ∏ b ∈ s, c b with hC0
  have hC0ne : C0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hc0 b
  have hy : algebraMap (MvPolynomial (Fin n) D) F C0 ∈ dualMod B τ := by
    refine mem_dualMod_of_forall_mem_gens hs _ fun b hb => ?_
    obtain ⟨e, he⟩ : c b ∣ C0 := Finset.dvd_prod_of_mem c hb
    refine ⟨e * a b, ?_⟩
    have e1 : algebraMap (MvPolynomial (Fin n) D) F C0 * b = C0 • b := (Algebra.smul_def C0 b).symm
    rw [e1, LinearMap.map_smul_of_tower, Algebra.smul_def, he, map_mul, map_mul, ← hac b]
    ring
  intro h
  rw [h] at hy
  exact hC0ne (algebraMap_injective_of_isFractionRing (F := F) K
    (show algebraMap (MvPolynomial (Fin n) D) F C0 = algebraMap (MvPolynomial (Fin n) D) F 0 by
      rw [map_zero]; simpa using hy))

end T100336

/-!
## The core of Lyu Corollary 24

With `P = D[x₁,…,xₙ]` (`D` Prüfer), `K = Frac P`, `F ⊇ K` a field and `B ⊆ F` a `P`-subalgebra
finitely generated as a `P`-module and spanning `F` over `K`: if every `P`-integral `y ∈ F`
has `t y ∈ B` for some `0 ≠ t ∈ D` (i.e. `B ⊗ Frac D` is normal) and, for every maximal `𝔪 ⊂ D`,
`p y ∈ B` for some `p ∉ 𝔪P` (i.e. `B_{𝔪P}` is normal), then the integral closure of `P` in `F`
is a finitely generated `P`-module (hence `B` is N-1).

Lyu proves it via `B'' = Hom_B(ω,ω)` being normal by the elementary Serre criterion (Lemma 23).
Here `ω = dualMod B τ` and `B'' = stabMod ω = {y | y ω ⊆ ω}`; the Lemma-21/Thm-22(i) property
(`x ∈ F`, `t x ∈ ω`, `p x ∈ ω` for `p` primitive at every `𝔪` ⟹ `x ∈ ω`) is
`C_dvd_of_forall_maximal`, and we show directly that every integral `y` lies in `B''` and
that `B''` is finitely generated (finite intersections of f.g. submodules, 053G).
-/

namespace T100336

open MvPolynomial

variable {D : Type u} [CommRing D] [IsDomain D] {n : ℕ}
variable {K F : Type u} [Field K] [Field F]
  [Algebra (MvPolynomial (Fin n) D) K] [IsFractionRing (MvPolynomial (Fin n) D) K]
  [Algebra (MvPolynomial (Fin n) D) F] [Algebra K F]
  [IsScalarTower (MvPolynomial (Fin n) D) K F]

/-- `{y ∈ F | y J ⊆ J}` for a `P`-submodule `J ⊆ F`. -/
def stabMod (J : Submodule (MvPolynomial (Fin n) D) F) : Submodule (MvPolynomial (Fin n) D) F where
  carrier := {y | ∀ j ∈ J, y * j ∈ J}
  add_mem' := fun {x y} hx hy j hj => by rw [add_mul]; exact J.add_mem (hx j hj) (hy j hj)
  zero_mem' := fun j _ => by simp
  smul_mem' := fun p y hy j hj => by rw [smul_mul_assoc]; exact J.smul_mem p (hy j hj)

omit [IsDomain D] in
theorem mem_stabMod_iff (J : Submodule (MvPolynomial (Fin n) D) F) (y : F) :
    y ∈ stabMod J ↔ ∀ j ∈ J, y * j ∈ J := Iff.rfl

theorem stabMod_fg (hpr : IsPrufer D) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) D) F))
    (J : Submodule (MvPolynomial (Fin n) D) F) (hJ : J.FG) (hJ0 : J ≠ ⊥) : (stabMod J).FG := by
  classical
  obtain ⟨T, hT⟩ := id hJ
  set G : Finset F := T.filter (· ≠ 0) with hG
  have hGspan : Submodule.span (MvPolynomial (Fin n) D) (G : Set F) = J := by
    apply le_antisymm
    · rw [Submodule.span_le, ← hT]
      intro x hx
      exact Submodule.subset_span (Finset.mem_filter.mp hx).1
    · rw [← hT, Submodule.span_le]
      intro x hx
      by_cases h0 : x = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_filter.mpr ⟨hx, h0⟩)
  have hGne : G.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hJ0
    rw [← hGspan, h]
    simp
  have hN : ∀ d : D, d ≠ 0 → ∀ x : F, (C d : MvPolynomial (Fin n) D) • x = 0 → x = 0 := by
    intro d hd x hx
    rw [Algebra.smul_def] at hx
    exact (mul_eq_zero.mp hx).resolve_left
      ((map_ne_zero_iff _ hinj).mpr (by simpa using hd))
  have hstab : stabMod J = ⨅ g ∈ G, J.comap (LinearMap.mulRight (MvPolynomial (Fin n) D) g) := by
    ext y
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply]
    constructor
    · intro hy g hg
      exact hy g (hGspan ▸ Submodule.subset_span hg)
    · intro hy j hj
      rw [← hGspan] at hj
      induction hj using Submodule.span_induction with
      | mem x hx => exact hy x hx
      | zero => simp
      | add x z _ _ hx hz => rw [mul_add]; exact J.add_mem hx hz
      | smul p x _ hx => rw [mul_smul_comm]; exact J.smul_mem p hx
  rw [hstab]
  refine fg_iInf_of_forall_smul_eq_zero hpr n hN G hGne _ fun g hg => ?_
  have hg0 : g ≠ 0 := (Finset.mem_filter.mp hg).2
  have : J.comap (LinearMap.mulRight (MvPolynomial (Fin n) D) g) =
      J.map (LinearMap.mulRight (MvPolynomial (Fin n) D) g⁻¹) := by
    ext y
    simp only [Submodule.mem_comap, LinearMap.mulRight_apply, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨y * g, h, by field_simp⟩
    · rintro ⟨z, hz, rfl⟩
      have : z * g⁻¹ * g = z := by field_simp
      rw [this]; exact hz
  rw [this]
  exact hJ.map _

omit [IsDomain D] [IsFractionRing (MvPolynomial (Fin n) D) K] in
theorem tau_algebraMap_mul (τ : F →ₗ[K] K) (p : MvPolynomial (Fin n) D) (z : F) :
    τ (algebraMap (MvPolynomial (Fin n) D) F p * z) =
      algebraMap (MvPolynomial (Fin n) D) K p * τ z := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, Algebra.smul_def]

/-- **The core of Lyu Cor 24.**  See the module docstring. -/
theorem fg_integralClosure_of_dual (hpr : IsPrufer D)
    (B : Subalgebra (MvPolynomial (Fin n) D) F) (hB : (Subalgebra.toSubmodule B).FG)
    (hFB : Submodule.span K (B : Set F) = ⊤) (τ : F →ₗ[K] K) (hτ : τ ≠ 0)
    (hT : ∀ y : F, IsIntegral (MvPolynomial (Fin n) D) y → ∃ t : D, t ≠ 0 ∧
      algebraMap (MvPolynomial (Fin n) D) F (C t) * y ∈ B)
    (hS : ∀ m : Ideal D, m.IsMaximal → ∀ y : F, IsIntegral (MvPolynomial (Fin n) D) y →
      ∃ p : MvPolynomial (Fin n) D, p ∉ gaussIdeal (Fin n) m ∧
        algebraMap (MvPolynomial (Fin n) D) F p * y ∈ B) :
    (Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin n) D) F)).FG := by
  have hinjK := IsFractionRing.injective (MvPolynomial (Fin n) D) K
  have hinj := algebraMap_injective_of_isFractionRing (D := D) (n := n) (F := F) K
  have hJ := dualMod_fg hpr B hB hFB τ hτ
  have hJ0 := dualMod_ne_bot (K := K) B hB τ
  have hst : Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin n) D) F) =
      stabMod (dualMod B τ) := by
    ext y
    constructor
    · intro hy
      have hy' : IsIntegral (MvPolynomial (Fin n) D) y := hy
      rw [mem_stabMod_iff]
      intro j hj b hb
      obtain ⟨t, ht0, htB⟩ := hT y hy'
      have hKt : algebraMap (MvPolynomial (Fin n) D) K (C t) ≠ 0 :=
        (map_ne_zero_iff _ hinjK).mpr (by simpa using ht0)
      obtain ⟨α, hα⟩ := hj ((algebraMap (MvPolynomial (Fin n) D) F (C t) * y) * b)
        (B.mul_mem htB hb)
      have hαg : algebraMap (MvPolynomial (Fin n) D) K α =
          algebraMap (MvPolynomial (Fin n) D) K (C t) * τ (y * j * b) := by
        rw [hα, ← tau_algebraMap_mul]; congr 1; ring
      have hloc : ∀ m : Ideal D, m.IsMaximal → ∃ p : MvPolynomial (Fin n) D,
          p ∉ gaussIdeal (Fin n) m ∧ ∃ β : MvPolynomial (Fin n) D, p * α = C t * β := by
        intro m hm
        obtain ⟨p, hp, hpB⟩ := hS m hm y hy'
        obtain ⟨β, hβ⟩ := hj ((algebraMap (MvPolynomial (Fin n) D) F p * y) * b) (B.mul_mem hpB hb)
        have hβg : algebraMap (MvPolynomial (Fin n) D) K β =
            algebraMap (MvPolynomial (Fin n) D) K p * τ (y * j * b) := by
          rw [hβ, ← tau_algebraMap_mul]; congr 1; ring
        refine ⟨p, hp, β, hinjK ?_⟩
        rw [map_mul, map_mul, hαg, hβg]; ring
      obtain ⟨γ, hγ⟩ := C_dvd_of_forall_maximal hpr α t hloc
      refine ⟨γ, ?_⟩
      apply mul_left_cancel₀ hKt
      rw [← hαg, hγ, map_mul]
    · intro hy
      exact isIntegral_of_smul_mem_submodule (R := MvPolynomial (Fin n) D) (A := F)
        (dualMod B τ) hJ0 hJ y fun j hj => hy j hj
  rw [hst]
  exact stabMod_fg hpr hinj _ hJ hJ0

end T100336

/-!
## Normality of a localization, unpacked (helper for Lyu Lemma 23 / Cor 24)

If `S⁻¹A` is integrally closed (`S ≤ A⁰`) then every element of a fraction field `K` of `A` which
is integral over `A` becomes an element of `A` after multiplying by some `s ∈ S`
(`exists_mul_mem_of_isIntegrallyClosed_localization`).  Lyu's Lemma 23 (elementary Serre
criterion) is then `isIntegrallyClosed_of_localizations_aux`.
-/

namespace T100336

open nonZeroDivisors

/-- If `S⁻¹A` is normal, integral elements of the fraction field are `S`-fractions of `A`. -/
theorem exists_mul_mem_of_isIntegrallyClosed_localization {A : Type*} [CommRing A] [IsDomain A]
    (S : Submonoid A) (hS : S ≤ nonZeroDivisors A) (h : IsIntegrallyClosed (Localization S))
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (x : K) (hx : IsIntegral A x) :
    ∃ s ∈ S, ∃ a : A, algebraMap A K s * x = algebraMap A K a := by
  let R := Localization S
  let f : R →+* K := IsLocalization.lift (M := S) (g := algebraMap A K) (fun s =>
    (IsLocalization.map_units K (⟨s.val, hS s.property⟩ : nonZeroDivisors A)))
  let _ : Algebra R K := f.toAlgebra
  have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq _ a).symm
  have : IsFractionRing R K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R K
  have hx' : IsIntegral R x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx'
  obtain ⟨a, s, hys⟩ := IsLocalization.exists_mk'_eq S y
  refine ⟨s, s.property, a, ?_⟩
  rw [← hy, ← hys, IsScalarTower.algebraMap_apply A R K, IsScalarTower.algebraMap_apply A R K,
    ← map_mul]
  congr 1
  rw [mul_comm, IsLocalization.mk'_spec]

/-- **Lyu Lemma 23** (elementary Serre criterion). -/
theorem isIntegrallyClosed_of_localizations_aux {A : Type*} [CommRing A] [IsDomain A]
    (S T : Submonoid A) (hS : S ≤ nonZeroDivisors A) (hT : T ≤ nonZeroDivisors A)
    (hSn : IsIntegrallyClosed (Localization S)) (hTn : IsIntegrallyClosed (Localization T))
    (hst : ∀ s ∈ S, ∀ t ∈ T, ∀ a : A, s ∣ t * a → s ∣ a) : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨s, hs, a, ha⟩ := exists_mul_mem_of_isIntegrallyClosed_localization S hS hSn _ x hx
  obtain ⟨t, ht, b, hb⟩ := exists_mul_mem_of_isIntegrallyClosed_localization T hT hTn _ x hx
  have hsne : s ≠ 0 := nonZeroDivisors.ne_zero (hS hs)
  have h1 : s * b = t * a := by
    apply IsFractionRing.injective A (FractionRing A)
    simp only [map_mul]
    rw [← hb, ← ha]; ring
  obtain ⟨c, hc⟩ := hst s hs t ht a ⟨b, h1.symm⟩
  refine ⟨c, ?_⟩
  have : algebraMap A (FractionRing A) s * x =
      algebraMap A (FractionRing A) s * algebraMap A _ c := by
    rw [ha, hc, map_mul]
  exact (mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr
    hsne) this).symm

end T100336

/-!
## The generic-fibre step of Lyu Corollary 24(ii)

"As `F` is universally Japanese, `B ⊗_D F` is N-1, so we may replace `B` by a finite algebra to
make `B ⊗_D F` normal."  Here: if `P = D[x₁,…,xₙ]`, `K = Frac P` and `F ⊇ K` is a finite field
extension, then for every `P`-subalgebra `B₀ ⊆ F` which is a finite `P`-module there is a finite
`P`-subalgebra `B ⊇ B₀` such that for every `P`-integral `y ∈ F` some nonzero `t ∈ D` has
`t y ∈ B` (`exists_fg_subalgebra_isIntegral_smul_mem`).  Proof: `Frac(D)[x]` is N-2
(a field is a G-ring and J-2, hence universally Japanese), so the integral closure of the
localization `P_{D∖0}` in `F` is finitely generated; clear denominators.
-/

namespace T100336

open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- `D[x₁,…,xₙ]` localized at the nonzero constants is N-2 (it is `Frac(D)[x₁,…,xₙ]`). -/
theorem isN2_localization_C (D : Type u) [CommRing D] [IsDomain D] (n : ℕ) :
    IsN2 (Localization ((nonZeroDivisors D).map (C : D →+* MvPolynomial (Fin n) D))) := by
  set A := Localization ((nonZeroDivisors D).map (C : D →+* MvPolynomial (Fin n) D))
  have hft : Algebra.FiniteType (FractionRing D) (MvPolynomial (Fin n) (FractionRing D)) :=
    inferInstance
  have hJ := universallyJapanese_of_isGrothendieckRing_of_isJ2
    (isGrothendieckRing_of_field (FractionRing D)) (isJ2_of_field (FractionRing D))
    (MvPolynomial (Fin n) (FractionRing D)) hft inferInstance
  have hN2 : IsN2 (MvPolynomial (Fin n) (FractionRing D)) := IsN2.of_isJapanese hJ
  let e := IsLocalization.algEquiv ((nonZeroDivisors D).map (C : D →+* MvPolynomial (Fin n) D)) A
    (MvPolynomial (Fin n) (FractionRing D))
  have : IsDomain A := by
    refine IsLocalization.isDomain_localization
      (M := (nonZeroDivisors D).map (C : D →+* MvPolynomial (Fin n) D)) ?_
    rintro _ ⟨d, hd, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (by simpa using nonZeroDivisors.ne_zero hd)
  exact IsN2.of_ringEquiv e.symm.toRingEquiv hN2

variable {D : Type u} [CommRing D] [IsDomain D] {n : ℕ}

/-- **Generic fibre step.**  See the module docstring. -/
theorem exists_fg_subalgebra_isIntegral_smul_mem {F K : Type u} [Field F] [Field K]
    [Algebra (MvPolynomial (Fin n) D) F] [Algebra (MvPolynomial (Fin n) D) K]
    [IsFractionRing (MvPolynomial (Fin n) D) K] [Algebra K F]
    [IsScalarTower (MvPolynomial (Fin n) D) K F] (hfin : Module.Finite K F)
    (B₀ : Subalgebra (MvPolynomial (Fin n) D) F) (hB₀ : (Subalgebra.toSubmodule B₀).FG) :
    ∃ B : Subalgebra (MvPolynomial (Fin n) D) F, B₀ ≤ B ∧ (Subalgebra.toSubmodule B).FG ∧
      ∀ y : F, IsIntegral (MvPolynomial (Fin n) D) y → ∃ t : D, t ≠ 0 ∧
        algebraMap (MvPolynomial (Fin n) D) F (C t) * y ∈ B := by
  classical
  let M : Submonoid (MvPolynomial (Fin n) D) := (nonZeroDivisors D).map C
  have hM : ∀ m ∈ M, m ≠ 0 := by
    rintro _ ⟨d, hd, rfl⟩
    simpa using nonZeroDivisors.ne_zero hd
  have hMle : M ≤ nonZeroDivisors (MvPolynomial (Fin n) D) := fun m hm =>
    mem_nonZeroDivisors_of_ne_zero (hM m hm)
  have hinjK := IsFractionRing.injective (MvPolynomial (Fin n) D) K
  have hAN2 : IsN2 (Localization M) := isN2_localization_C D n
  let fK : Localization M →+* K := IsLocalization.lift (M := M)
    (g := algebraMap (MvPolynomial (Fin n) D) K) fun m =>
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinjK).mpr (hM m m.property))
  let _ : Algebra (Localization M) K := fK.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) D) (Localization M) K :=
    IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin n) D) (S := Localization M) (A := K)
      fun p => (IsLocalization.lift_eq _ p).symm
  have : IsFractionRing (Localization M) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M (Localization M) K
  let _ : Algebra (Localization M) F := ((algebraMap K F).comp fK).toAlgebra
  have : IsScalarTower (Localization M) K F := IsScalarTower.of_algebraMap_eq fun a => rfl
  have : IsScalarTower (MvPolynomial (Fin n) D) (Localization M) F :=
    IsScalarTower.of_algebraMap_eq (R := MvPolynomial (Fin n) D) (S := Localization M) (A := F)
      fun p => by
      change _ = algebraMap K F (fK (algebraMap _ (Localization M) p))
      rw [show fK (algebraMap _ (Localization M) p) = algebraMap (MvPolynomial (Fin n) D) K p from
        IsLocalization.lift_eq _ p, ← IsScalarTower.algebraMap_apply]
  have hN := hAN2 K F hfin
  obtain ⟨T', hT'⟩ := (Module.Finite.iff_fg
    (N := Subalgebra.toSubmodule (integralClosure (Localization M) F))).mp hN
  have hT'int : ∀ x ∈ T', IsIntegral (Localization M) x := fun x hx => by
    have : x ∈ Subalgebra.toSubmodule (integralClosure (Localization M) F) :=
      hT' ▸ Submodule.subset_span hx
    exact this
  have hmult : ∀ x ∈ T', ∃ m : M, IsIntegral (MvPolynomial (Fin n) D) ((m : MvPolynomial (Fin n) D) • x) :=
    fun x hx => IsIntegral.exists_multiple_integral_of_isLocalization M x (hT'int x hx)
  choose! mm hmm using hmult
  obtain ⟨s₀, hs₀⟩ := hB₀
  let Z : Finset F := s₀ ∪ T'.image (fun x => ((mm x : M) : MvPolynomial (Fin n) D) • x)
  let B : Subalgebra (MvPolynomial (Fin n) D) F := Algebra.adjoin (MvPolynomial (Fin n) D) (Z : Set F)
  have hZB : ∀ z ∈ Z, z ∈ B := fun z hz => Algebra.subset_adjoin hz
  have hB₀fin : Module.Finite (MvPolynomial (Fin n) D) B₀ := Module.Finite.iff_fg.mpr ⟨s₀, hs₀⟩
  have hint : ∀ z ∈ (Z : Set F), IsIntegral (MvPolynomial (Fin n) D) z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · have hzB : z ∈ B₀ := by
        have : z ∈ Subalgebra.toSubmodule B₀ := hs₀ ▸ Submodule.subset_span h
        exact this
      exact (Algebra.IsIntegral.isIntegral (⟨z, hzB⟩ : B₀)).map B₀.val
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact hmm x hx
  refine ⟨B, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Submodule.span (MvPolynomial (Fin n) D) (s₀ : Set F) := hs₀ ▸ hz
    have : Submodule.span (MvPolynomial (Fin n) D) (s₀ : Set F) ≤ Subalgebra.toSubmodule B :=
      Submodule.span_le.mpr fun x hx => hZB x (Finset.mem_union_left _ hx)
    exact this hz'
  · have : Module.Finite (MvPolynomial (Fin n) D) B :=
      Algebra.finite_adjoin_of_finite_of_isIntegral Z.finite_toSet hint
    exact Module.Finite.iff_fg.mp this
  · intro y hy
    have hyA : IsIntegral (Localization M) y := hy.tower_top
    have hyN : y ∈ Submodule.span (Localization M) (T' : Set F) := hT' ▸ hyA
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hyN
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset M (T'.image f)
    have hq : ∀ x ∈ T', ∃ q : MvPolynomial (Fin n) D,
        algebraMap _ (Localization M) q = (b : MvPolynomial (Fin n) D) • f x := fun x hx =>
      hb (f x) (Finset.mem_image_of_mem f hx)
    choose! q hq using hq
    set μ : MvPolynomial (Fin n) D := ∏ x ∈ T', ((mm x : M) : MvPolynomial (Fin n) D) with hμ
    have hμM : μ ∈ M := Submonoid.prod_mem _ fun x _ => (mm x).property
    have hterm : ∀ x ∈ T', ((μ * b : MvPolynomial (Fin n) D)) • (f x • x) ∈ B := by
      intro x hx
      have e1 : ((μ * b : MvPolynomial (Fin n) D)) • (f x • x) = (μ * q x) • x := by
        rw [← smul_assoc, mul_smul, ← hq x hx,
          show μ • algebraMap (MvPolynomial (Fin n) D) (Localization M) (q x) =
            algebraMap (MvPolynomial (Fin n) D) (Localization M) (μ * q x) by
              rw [Algebra.smul_def, map_mul]]
        exact algebraMap_smul (Localization M) (μ * q x) x
      have e2 : μ = ((mm x : M) : MvPolynomial (Fin n) D) *
          ∏ x' ∈ T'.erase x, ((mm x' : M) : MvPolynomial (Fin n) D) :=
        (Finset.mul_prod_erase T' (fun x' => ((mm x' : M) : MvPolynomial (Fin n) D)) hx).symm
      have e3 : (μ * q x) • x = ((∏ x' ∈ T'.erase x, ((mm x' : M) : MvPolynomial (Fin n) D)) * q x) •
          (((mm x : M) : MvPolynomial (Fin n) D) • x) := by
        rw [← mul_smul, e2]; congr 1; ring
      rw [e1, e3]
      exact B.toSubmodule.smul_mem _ (hZB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    have hsum : ((μ * b : MvPolynomial (Fin n) D)) • y ∈ B := by
      rw [← hf, Finset.smul_sum]
      exact B.sum_mem hterm
    obtain ⟨d, hd, hdeq⟩ : μ * b ∈ M := M.mul_mem hμM b.property
    refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
    rw [hdeq, ← Algebra.smul_def]
    exact hsum

end T100336

/-!
## Assembly of Lyu Corollary 24(ii)

Reduction of the abstract statement (`B` a domain, finite over `P`, `F` any fraction field of `B`)
to the field-level `fg_integralClosure_of_dual`.
-/

namespace T100336

open MvPolynomial

variable {D : Type u} [CommRing D] [IsDomain D] {n : ℕ}

omit [IsDomain D] in
/-- `F = K · B` for `F = Frac B`, `B` finite over `P` and `K = Frac P`. -/
theorem span_range_algebraMap_eq_top (B F K : Type u) [CommRing B] [IsDomain B]
    [Algebra (MvPolynomial (Fin n) D) B] [Module.Finite (MvPolynomial (Fin n) D) B]
    [Field F] [Algebra B F] [IsFractionRing B F] [Algebra (MvPolynomial (Fin n) D) F]
    [IsScalarTower (MvPolynomial (Fin n) D) B F] [Field K]
    [Algebra (MvPolynomial (Fin n) D) K] [Algebra K F]
    [IsScalarTower (MvPolynomial (Fin n) D) K F] :
    Submodule.span K (Set.range (algebraMap B F)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  set S : Subalgebra K F := Algebra.adjoin K (Set.range (algebraMap B F)) with hS
  have hbS : algebraMap B F b ∈ S := Algebra.subset_adjoin ⟨b, rfl⟩
  have haS : algebraMap B F a ∈ S := Algebra.subset_adjoin ⟨a, rfl⟩
  have hint : IsIntegral K (algebraMap B F b) :=
    (Algebra.IsIntegral.isIntegral b : IsIntegral (MvPolynomial (Fin n) D) b).map
      (IsScalarTower.toAlgHom (MvPolynomial (Fin n) D) B F) |>.tower_top
  have hinv : (algebraMap B F b)⁻¹ ∈ S :=
    Subalgebra.inv_mem_of_algebraic (A := S) (x := ⟨algebraMap B F b, hbS⟩) hint.isAlgebraic
  have hz : algebraMap B F a / algebraMap B F b ∈ S := by
    rw [div_eq_mul_inv]; exact S.mul_mem haS hinv
  have : Subalgebra.toSubmodule S ≤ Submodule.span K (Set.range (algebraMap B F)) := by
    rw [hS, Algebra.adjoin_eq_span]
    refine Submodule.span_mono ?_
    have hle : Submonoid.closure (Set.range (algebraMap B F)) ≤
        MonoidHom.mrange (algebraMap B F : B →* F) := Submonoid.closure_le.mpr fun x hx => hx
    intro x hx
    exact hle hx
  exact this hz

/-- **Lyu Corollary 24(ii).**  See `NaiveDualizing.lean`. -/
theorem isN1_of_hloc (hpr : IsPrufer D) (B : Type u) [CommRing B] [IsDomain B]
    [Algebra (MvPolynomial (Fin n) D) B] [Module.Finite (MvPolynomial (Fin n) D) B]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) D) B))
    (hloc : ∀ (m : Ideal D) [m.IsMaximal], IsIntegrallyClosed
      (Localization (Algebra.algebraMapSubmonoid B (gaussIdeal (Fin n) m).primeCompl))) :
    IsN1 B := by
  intro F _ _ _
  classical
  let _ : Algebra (MvPolynomial (Fin n) D) F :=
    ((algebraMap B F).comp (algebraMap (MvPolynomial (Fin n) D) B)).toAlgebra
  have hst : IsScalarTower (MvPolynomial (Fin n) D) B F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinjF : Function.Injective (algebraMap (MvPolynomial (Fin n) D) F) :=
    (IsFractionRing.injective B F).comp hinj
  let K := FractionRing (MvPolynomial (Fin n) D)
  let _ : Algebra K F := (IsFractionRing.lift hinjF : K →+* F).toAlgebra
  have hKt : IsScalarTower (MvPolynomial (Fin n) D) K F :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinjF p).symm
  let f := IsScalarTower.toAlgHom (MvPolynomial (Fin n) D) B F
  let B₀ : Subalgebra (MvPolynomial (Fin n) D) F := f.range
  have hB₀ : (Subalgebra.toSubmodule B₀).FG := by
    have : Subalgebra.toSubmodule B₀ = (⊤ : Submodule (MvPolynomial (Fin n) D) B).map f.toLinearMap := by
      ext x
      simp [B₀]
    rw [this]
    exact Module.Finite.fg_top.map _
  have hspan : Submodule.span K (B₀ : Set F) = ⊤ := by
    have := span_range_algebraMap_eq_top (D := D) (n := n) B F K
    rw [← this]
    congr 1
  obtain ⟨s₀, hs₀⟩ := hB₀
  have hfin : Module.Finite K F := by
    refine ⟨⟨s₀, ?_⟩⟩
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span (MvPolynomial (Fin n) D) (s₀ : Set F) := hs₀ ▸ hx
    exact Submodule.span_le_restrictScalars (MvPolynomial (Fin n) D) K (s₀ : Set F) hx'
  obtain ⟨B₁, hB₀B₁, hB₁, hT⟩ := exists_fg_subalgebra_isIntegral_smul_mem hfin B₀ ⟨s₀, hs₀⟩
  have hFB₁ : Submodule.span K (B₁ : Set F) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    exact Submodule.span_mono hB₀B₁
  have hS : ∀ m : Ideal D, m.IsMaximal → ∀ y : F, IsIntegral (MvPolynomial (Fin n) D) y →
      ∃ p : MvPolynomial (Fin n) D, p ∉ gaussIdeal (Fin n) m ∧
        algebraMap (MvPolynomial (Fin n) D) F p * y ∈ B₁ := by
    intro m hm y hy
    have hyB : IsIntegral B y := hy.tower_top
    have hle : Algebra.algebraMapSubmonoid B (gaussIdeal (Fin n) m).primeCompl ≤
        nonZeroDivisors B := by
      rintro _ ⟨p, hp, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).mpr ?_)
      rintro rfl
      exact hp (Ideal.zero_mem _)
    have := hm
    obtain ⟨_, ⟨p, hp, rfl⟩, a, h⟩ :=
      exists_mul_mem_of_isIntegrallyClosed_localization _ hle (hloc m) F y hyB
    exact ⟨p, hp, hB₀B₁ ⟨a, h.symm⟩⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : F →ₗ[K] K, τ ≠ 0 := by
    let b := Module.Free.chooseBasis K F
    obtain ⟨i⟩ := b.index_nonempty
    refine ⟨b.coord i, fun h => ?_⟩
    have := LinearMap.congr_fun h (b i)
    simp at this
  have hN := fg_integralClosure_of_dual hpr B₁ hB₁ hFB₁ τ hτ hT hS
  obtain ⟨s, hs⟩ := hN
  refine (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (integralClosure B F))).mpr ⟨s, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have : x ∈ Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin n) D) F) :=
      hs ▸ Submodule.subset_span hx
    exact (this : IsIntegral (MvPolynomial (Fin n) D) x).tower_top
  · intro x hx
    have hx' : IsIntegral B x := hx
    have : IsIntegral (MvPolynomial (Fin n) D) x := isIntegral_trans (R := MvPolynomial (Fin n) D) (A := B) x hx'
    have h2 : x ∈ Submodule.span (MvPolynomial (Fin n) D) (s : Set F) := hs ▸ this
    exact Submodule.span_le_restrictScalars (MvPolynomial (Fin n) D) B (s : Set F) h2

end T100336

/-!
## Naive dualizing modules, the elementary Serre criterion, Lyu Cor 24

Reference: Lyu 2025 §2.3–2.4 (Lemma 21, Theorem 22, Lemma 23, Corollary 24) and Lemma 26.

We do not build `B'' = Hom_B(ω,ω)` as an abstract ring: the field-level core
(the `dualMod` section below) realises `ω = Hom_P(B,P)` as `{y ∈ F | τ(yB) ⊆ P}` for a
`K`-linear form `τ`, `B''` as `{y | yω ⊆ ω}`, and proves directly that every `P`-integral `y ∈ F`
lies in `B''` (Lyu's Lemma 21 + Thm 22(i) + Lemma 23, fused: `C_dvd_of_forall_maximal`) and that
`B''` is finitely generated (053G over a Prüfer base, `dualMod_fg`, `stabMod_fg`), so the
integral closure equals `B''` and is finite.  `exists_fg_subalgebra_isIntegral_smul_mem` is the "replace `B` by
a finite algebra with `B ⊗ F` normal" step; `isN1_of_hloc` reduces the abstract
statement to the core.

`D` Prüfer, `P = D[x₁,…,xₙ]`, `B ⊇ P` a domain finite over `P`, `ω = Hom_P(B, P)`,
`B'' = Hom_B(ω, ω) ⊆ Frac B`.  Exported:

* `isCompact_gaussIdeal_maximal` — Lemma 26.
* `DartLean.T100336.isIntegrallyClosed_of_localizations_aux` — Lemma 23 (elementary Serre criterion).
* `isN1_of_forall_isIntegrallyClosed_gauss` — Corollary 24(ii): if `B_{𝔪P}` is normal for every
  maximal `𝔪` of `D`, then `B` is N-1.  (Proof: replace `B` by a finite extension with `B ⊗ F`
  normal (`F` universally Japanese); `B''` is finite and finitely presented over `B` by Thm 22(ii)
  (coherence over a Prüfer base, `DartLean/Slop/Valuation/RaynaudGruson.lean`; Stacks 0561, 087R), satisfies Lemma
  23(iii) by Thm 22(i) (Lemma 21; a
  primitive `f` is a nonzerodivisor with `P/fP` flat over `D`), and is normal by Lemma 23 after
  localizing at each `𝔪`; so `B''` is the normalization.)
-/

namespace T100336

/-- The set of maximal ideals of a ring is quasi-compact (as a subspace of `Spec`). -/
theorem isCompact_setOf_isMaximal (R : Type u) [CommRing R] :
    IsCompact {p : PrimeSpectrum R | p.asIdeal.IsMaximal} := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  classical
  let G : Set R := {f | ∃ i, (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ U i}
  have hI : Ideal.span G = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (show (⟨m, hm.isPrime⟩ : PrimeSpectrum R) ∈
      {p : PrimeSpectrum R | p.asIdeal.IsMaximal} from hm))
    obtain ⟨_, ⟨f, rfl⟩, hmf, hfU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
      (hU i) _ hi
    exact hmf (hle (Ideal.subset_span ⟨i, hfU⟩))
  have h1 : (1 : R) ∈ Ideal.span G := hI ▸ Submodule.mem_top
  obtain ⟨s, hsG, hs1⟩ := Submodule.mem_span_finite_of_mem_span h1
  have hex : ∀ f : s, ∃ i, (PrimeSpectrum.basicOpen f.val : Set (PrimeSpectrum R)) ⊆ U i :=
    fun f => hsG f.property
  choose i hi using hex
  refine ⟨s.attach.image i, fun p hp => ?_⟩
  have : ∃ f : s, f.val ∉ p.asIdeal := by
    by_contra hall0
    have hall : ∀ f : s, f.val ∈ p.asIdeal := fun f => by_contra fun h => hall0 ⟨f, h⟩
    have : (1 : R) ∈ p.asIdeal := by
      have hle : Submodule.span R (s : Set R) ≤ p.asIdeal :=
        Submodule.span_le.mpr fun f hf => hall ⟨f, hf⟩
      exact hle hs1
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  obtain ⟨f, hf⟩ := this
  simp only [Set.mem_iUnion]
  exact ⟨i f, by simp, hi f hf⟩

/-- `p ↦ p·R[x]` as a map of spectra. -/
noncomputable def gaussSpec (R : Type u) [CommRing R] (n : ℕ) :
    PrimeSpectrum R → PrimeSpectrum (MvPolynomial (Fin n) R) :=
  fun p => ⟨gaussIdeal (Fin n) p.asIdeal, inferInstance⟩

theorem continuous_gaussSpec (R : Type u) [CommRing R] (n : ℕ) : Continuous (gaussSpec R n) := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  have : gaussSpec R n ⁻¹' (PrimeSpectrum.basicOpen f : Set _) =
      ⋃ d, (PrimeSpectrum.basicOpen (f.coeff d) : Set (PrimeSpectrum R)) := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, Set.mem_iUnion]
    change f ∉ gaussIdeal (Fin n) p.asIdeal ↔ _
    rw [mem_gaussIdeal_iff]
    push Not
    rfl
  rw [this]
  exact isOpen_iUnion fun d => (PrimeSpectrum.basicOpen (f.coeff d)).isOpen

/-- **Lyu Lemma 26.** The set `{𝔪P : 𝔪 ∈ Max D}` is quasi-compact in `Spec D[x]`.
Proof (Lyu §2.4): `𝔭 ↦ 𝔭P` is continuous (`continuous_gaussSpec`: the preimage of `D(F)` is the
union of the `D(coefficients of F)`), and `Max R` is quasi-compact. -/
theorem isCompact_gaussIdeal_maximal (R : Type u) [CommRing R] (n : ℕ) :
    IsCompact {q : PrimeSpectrum (MvPolynomial (Fin n) R) |
      ∃ m : Ideal R, m.IsMaximal ∧ q.asIdeal = gaussIdeal (Fin n) m} := by
  have : {q : PrimeSpectrum (MvPolynomial (Fin n) R) |
      ∃ m : Ideal R, m.IsMaximal ∧ q.asIdeal = gaussIdeal (Fin n) m} =
      gaussSpec R n '' {p : PrimeSpectrum R | p.asIdeal.IsMaximal} := by
    ext q
    constructor
    · rintro ⟨m, hm, hq⟩
      exact ⟨⟨m, hm.isPrime⟩, hm, PrimeSpectrum.ext hq.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.asIdeal, hp, rfl⟩
  rw [this]
  exact (isCompact_setOf_isMaximal R).image (continuous_gaussSpec R n)

/-- **Lyu Corollary 24(ii).** Let `D` be Prüfer and `B` a domain containing and finite over
`P = D[x₁,…,xₙ]`.  If `B_{𝔪P}` is normal for every maximal ideal `𝔪` of `D`, then `B` is N-1. -/
theorem isN1_of_forall_isIntegrallyClosed_gauss {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) (n : ℕ) (B : Type u) [CommRing B] [IsDomain B]
    [Algebra (MvPolynomial (Fin n) D) B] [Module.Finite (MvPolynomial (Fin n) D) B]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) D) B))
    (hloc : ∀ (m : Ideal D) [m.IsMaximal], IsIntegrallyClosed
      (Localization (Algebra.algebraMapSubmonoid B (gaussIdeal (Fin n) m).primeCompl))) :
    IsN1 B :=
  isN1_of_hloc hpr B hinj hloc

end T100336

end DartLean
