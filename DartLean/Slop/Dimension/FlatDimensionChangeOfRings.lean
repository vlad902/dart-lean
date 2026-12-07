module

public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric
public import DartLean.Slop.Dimension.CountableWeakGlobalDimTwo
public import DartLean.Slop.Dimension.WeakGlobalDimRetract
public import DartLean.Slop.Dimension.ArtinianLocalGlobalDim

@[expose] public section

/-!
# First change of rings for flat dimension

* `hasFlatDimensionLT_of_exact` (any ring): for `0 → X → P → Z → 0` exact,
  `fd P < n + 1` and `fd Z < n + 2` give `fd X < n + 1` (via character modules and the injective
  dimension of `X⁺`).
* `not_hasFlatDimensionLT_restrict` (commutative `S`, `x ∈ S⁰`, `B = S ⧸ (x)`): a `B`-module `M`
  with `fd_B M` finite has `fd_S M ≥ fd_B M + 1`, i.e. `fd_B M < k + 2` and
  `fd_S M < k + 2` force `fd_{S/x} M < k + 1` (the flat analogue of Kaplansky's first change of
  rings theorem, I. Kaplansky, *Commutative Rings*, Allyn and Bacon 1970, Theorem 202, proved
  the same way).
* `weakGlobalDim_eq_top_of_quotient`: if `S ⧸ (x) ≃+* A` with `x` a nonzerodivisor and `A` has
  modules of every finite flat dimension (e.g. localizations of every finite weak global
  dimension, `exists_module_of_localization`), then `w.gl.dim S = ∞`.  This does **not** need
  `w.gl.dim A < ∞`; it applies to `A⟦X⟧` for `A` non-coherent, where `A⟦X⟧` is not `A`-flat.
-/

universe u

open CategoryTheory TensorProduct

namespace DartLean

namespace FlatChangeOfRings

/-! ### Flat dimension along a short exact sequence -/

section SES

variable {R : Type u} [Ring R]

/-- **Flat dimension of the kernel**: if `0 → X → P → Z → 0` is exact, `fd P < n + 1` and
`fd Z < n + 2`, then `fd X < n + 1`. -/
theorem hasFlatDimensionLT_of_exact {X P Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup P] [Module R P] [AddCommGroup Z] [Module R Z]
    (i : X →ₗ[R] P) (p : P →ₗ[R] Z) (hi : Function.Injective i) (hex : Function.Exact i p)
    (hp : Function.Surjective p) (n : ℕ) (hP : HasFlatDimensionLT (n + 1) (ModuleCat.of R P))
    (hZ : HasFlatDimensionLT (n + 2) (ModuleCat.of R Z)) :
    HasFlatDimensionLT (n + 1) (ModuleCat.of R X) := by
  have hS := dualShortComplex_shortExact i p (fun x ↦ hex.apply_apply_eq_zero x) hi hex hp
  have h2 := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _ hP
  have h1 := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 2) _ hZ
  have h3 : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R X)) (n + 1) :=
    hS.hasInjectiveDimensionLT_X₃ (n + 1) h2 h1
  exact WeakGlobalDimFG.hasFlatDimensionLT_of_ext n _ fun _ _ e ↦
    e.eq_zero_of_hasInjectiveDimensionLT (n + 1) le_rfl

/-- A flat module has flat dimension `< n + 1`. -/
theorem hasFlatDimensionLT_of_isFlat {P : Type u} [AddCommGroup P] [Module R P] (hP : IsFlat R P)
    (n : ℕ) : HasFlatDimensionLT (n + 1) (ModuleCat.of R P) :=
  hasFlatDimensionLT_of_ge _ 1 (n + 1) (by omega) ((hasFlatDimensionLT_one_iff' _).mpr hP)

end SES

/-! ### Change of rings along `S → S ⧸ (x)` -/

section Comm

variable {S : Type u} [CommRing S] (x : S)

/-- `S ⧸ (x)`. -/
abbrev Bq : Type u := S ⧸ Ideal.span {x}

/-- Reduction mod `x`, coordinatewise on `ι →₀ S`. -/
noncomputable abbrev ρ (ι : Type u) : (ι →₀ S) →ₗ[S] (ι →₀ Bq x) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap S (Bq x))

theorem ρ_surjective (ι : Type u) : Function.Surjective (ρ x ι) :=
  Finsupp.mapRange_surjective _ (map_zero _) Ideal.Quotient.mk_surjective

theorem ρ_eq_zero_iff {ι : Type u} (k : ι →₀ S) : ρ x ι k = 0 ↔ ∀ i, k i ∈ Ideal.span {x} := by
  simp only [Finsupp.ext_iff, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    Finsupp.coe_zero, Pi.zero_apply, Algebra.linearMap_apply, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem]

/-- `x` kills every `S ⧸ (x)`-module. -/
theorem x_smul_eq_zero {N : Type*} [AddCommGroup N] [Module (Bq x) N] [Module S N]
    [IsScalarTower S (Bq x) N] (n : N) : x • n = 0 := by
  rw [← algebraMap_smul (Bq x) x n, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x), zero_smul]

variable {x}

theorem smul_injective (hx : x ∈ nonZeroDivisors S) (ι : Type u) :
    Function.Injective fun f : ι →₀ S ↦ x • f := by
  intro f g h
  ext i
  have := congrArg (fun f : ι →₀ S ↦ f i) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_cancel_left_mem_nonZeroDivisors hx).mp this

theorem exists_smul_eq (hx : x ∈ nonZeroDivisors S) {ι : Type u} (k : ι →₀ S)
    (hk : ρ x ι k = 0) : ∃ f : ι →₀ S, x • f = k := by
  classical
  rw [ρ_eq_zero_iff] at hk
  have : ∀ i, ∃ c, x * c = k i := fun i ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hk i)
    exact ⟨c, by rw [mul_comm]; exact hc⟩
  choose c hc using this
  refine ⟨Finsupp.onFinset k.support c fun i hi ↦ ?_, ?_⟩
  · rw [Finsupp.mem_support_iff]
    intro h0
    apply hi
    have := hc i
    rw [h0] at this
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hx).mp this
  · ext i
    simp [hc]

/-- `ι →₀ S ⧸ (x)` has flat dimension `≤ 1` over `S`: `0 → Sᵢ →x Sᵢ → (S/x)ᵢ → 0`. -/
theorem hasFlatDimensionLT_two_finsupp (hx : x ∈ nonZeroDivisors S) (ι : Type u) :
    HasFlatDimensionLT 2 (ModuleCat.of S (ι →₀ Bq x)) := by
  let m : (ι →₀ S) →ₗ[S] LinearMap.ker (ρ x ι) :=
    LinearMap.codRestrict _ (x • LinearMap.id) fun f ↦ by
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      exact x_smul_eq_zero x _
  have hK : IsFlat S (LinearMap.ker (ρ x ι)) := by
    refine IsFlat.of_linearEquiv (isFlat_finsupp ι) (LinearEquiv.ofBijective m ⟨fun f g h ↦ ?_, ?_⟩)
    · exact smul_injective hx ι (congrArg Subtype.val h)
    · rintro ⟨k, hk⟩
      obtain ⟨f, rfl⟩ := exists_smul_eq hx k hk
      exact ⟨f, rfl⟩
  rw [CountableWeakGlobalDimTwo.hasFlatDimensionLT_two_iff]
  exact ⟨ModuleCat.of S (ι →₀ S), ModuleCat.ofHom (ρ x ι), isFlat_finsupp _,
    ρ_surjective x ι, hK⟩

/-- **The base-case sequence, abstractly.**  Let `π : F ↠ M` (`S`-linear) with kernel `K`, `x`
regular on `F`, and `ρ : F ↠ G` onto an `S ⧸ (x)`-module with `ker ρ ⊆ xF`, together with
`πq : G ↠ M` (`S ⧸ (x)`-linear) with `πq ∘ ρ = π`.  Then `0 → M → K/xK → ker πq → 0`
(`π f ↦ [x f]`) is an exact sequence of `S ⧸ (x)`-modules. -/
theorem exists_seq {M F G : Type u} [AddCommGroup M] [Module (Bq x) M] [Module S M]
    [IsScalarTower S (Bq x) M] [AddCommGroup F] [Module S F] [AddCommGroup G] [Module (Bq x) G]
    [Module S G] [IsScalarTower S (Bq x) G]
    (hxF : ∀ f g : F, x • f = x • g → f = g) (π : F →ₗ[S] M) (hπ : Function.Surjective π)
    (ρ : F →ₗ[S] G) (hρs : Function.Surjective ρ)
    (hρ : ∀ k, ρ k = 0 → ∃ f, x • f = k) (πq : G →ₗ[Bq x] M) (hρπ : ∀ f, πq (ρ f) = π f) :
    ∃ (ψ : M →ₗ[Bq x] LinearMap.ker π ⧸
        (Ideal.span {x} : Ideal S) • (⊤ : Submodule S (LinearMap.ker π)))
      (φ : (LinearMap.ker π ⧸ (Ideal.span {x} : Ideal S) • (⊤ : Submodule S (LinearMap.ker π)))
        →ₗ[Bq x] LinearMap.ker πq),
      Function.Injective ψ ∧ Function.Surjective φ ∧ Function.Exact ψ φ := by
  set I : Ideal S := Ideal.span {x} with hI
  have hsurj : Function.Surjective (algebraMap S (Bq x)) := Ideal.Quotient.mk_surjective
  set K := LinearMap.ker π with hKdef
  let Kq := K ⧸ I • (⊤ : Submodule S K)
  set Z := LinearMap.ker πq with hZdef
  -- `φ : K/xK → Z`, induced by `ρ`
  let φ₀ : K →ₗ[S] Z :=
    { toFun := fun k ↦ ⟨ρ k, by rw [LinearMap.mem_ker, hρπ]; exact k.property⟩
      map_add' := fun k k' ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun s k ↦ Subtype.ext (map_smul _ _ _) }
  have hφ₀ : I • (⊤ : Submodule S K) ≤ LinearMap.ker φ₀ := by
    rw [Submodule.smul_le]
    intro r hr k _
    rw [LinearMap.mem_ker, map_smul]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    refine Subtype.ext ?_
    change (c * x) • ρ k = 0
    rw [mul_smul, show x • ρ k = 0 from x_smul_eq_zero x _, smul_zero]
  let φ : Kq →ₗ[Bq x] Z := ((I • (⊤ : Submodule S K)).liftQ φ₀ hφ₀).extendScalarsOfSurjective hsurj
  have hφ : ∀ k : K, φ (Submodule.Quotient.mk k) = φ₀ k := fun k ↦ rfl
  -- `ψ : M → K/xK`, `π f ↦ [x f]`
  have hxK : ∀ f : F, (x • LinearMap.id : F →ₗ[S] F) f ∈ K := fun f ↦ by
    simp only [hKdef, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    exact x_smul_eq_zero x _
  let ψ₀ : F →ₗ[S] Kq :=
    (I • (⊤ : Submodule S K)).mkQ ∘ₗ LinearMap.codRestrict K (x • LinearMap.id) hxK
  have hψ₀K : K ≤ LinearMap.ker ψ₀ := by
    intro f hf
    rw [LinearMap.mem_ker]
    simp only [ψ₀, LinearMap.comp_apply]
    have : LinearMap.codRestrict K (x • LinearMap.id) hxK f = x • (⟨f, hf⟩ : K) := Subtype.ext rfl
    rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top
  let ψ₁ : M →ₗ[S] Kq :=
    (K.liftQ ψ₀ hψ₀K) ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hψ₁ : ∀ f, ψ₁ (π f) = ψ₀ f := by
    intro f
    have : (π.quotKerEquivOfSurjective hπ).symm (π f) = K.mkQ f := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [ψ₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
  let ψ : M →ₗ[Bq x] Kq := ψ₁.extendScalarsOfSurjective hsurj
  have hψ : ∀ f, ψ (π f) = ψ₀ f := hψ₁
  have h1 : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun m hm ↦ ?_
    obtain ⟨f, rfl⟩ := hπ m
    rw [hψ] at hm
    have hm' : LinearMap.codRestrict K (x • LinearMap.id) hxK f ∈ I • (⊤ : Submodule S K) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact hm
    rw [hI, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hm'
    obtain ⟨b, -, hb⟩ := hm'
    have hbf : (b : F) = f := hxF _ _ (congrArg Subtype.val hb)
    rw [← hbf]
    exact b.property
  have h2 : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨g, rfl⟩ := hρs z
    have hg : g ∈ K := by
      rw [hKdef, LinearMap.mem_ker, ← hρπ]
      exact hz
    exact ⟨Submodule.Quotient.mk ⟨g, hg⟩, rfl⟩
  have h3 : Function.Exact ψ φ := by
    intro y
    obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro h0
      rw [hφ] at h0
      have h0' : ρ k = 0 := congrArg Subtype.val h0
      obtain ⟨f, hf⟩ := hρ (k : F) h0'
      refine ⟨π f, ?_⟩
      rw [hψ]
      change Submodule.Quotient.mk (LinearMap.codRestrict K (x • LinearMap.id) hxK f) =
        Submodule.Quotient.mk k
      congr 1
      exact Subtype.ext hf
    · rintro ⟨m, hm⟩
      obtain ⟨f, rfl⟩ := hπ m
      rw [hψ] at hm
      rw [← hm]
      change φ (Submodule.Quotient.mk (LinearMap.codRestrict K (x • LinearMap.id) hxK f)) = 0
      rw [hφ]
      exact Subtype.ext (by
        change ρ (x • f) = 0
        rw [map_smul]
        exact x_smul_eq_zero x _)
  exact ⟨ψ, φ, h1, h2, h3⟩

/-- **Flat base case, abstractly.**  In the setting of `exists_seq`, if `ker π` is `S`-flat and
`ker πq` is `S ⧸ (x)`-flat, then `K/xK = (S/x) ⊗ K` is flat and so is `M`. -/
theorem isFlat_of_seq {M F G : Type u} [AddCommGroup M] [Module (Bq x) M] [Module S M]
    [IsScalarTower S (Bq x) M] [AddCommGroup F] [Module S F] [AddCommGroup G] [Module (Bq x) G]
    [Module S G] [IsScalarTower S (Bq x) G]
    (hxF : ∀ f g : F, x • f = x • g → f = g) (π : F →ₗ[S] M) (hπ : Function.Surjective π)
    (hK : IsFlat S (LinearMap.ker π)) (ρ : F →ₗ[S] G) (hρs : Function.Surjective ρ)
    (hρ : ∀ k, ρ k = 0 → ∃ f, x • f = k) (πq : G →ₗ[Bq x] M) (hρπ : ∀ f, πq (ρ f) = π f)
    (hZ : IsFlat (Bq x) (LinearMap.ker πq)) : Module.Flat (Bq x) M := by
  obtain ⟨ψ, φ, h1, h2, h3⟩ := exists_seq hxF π hπ ρ hρs hρ πq hρπ
  have hKq : IsFlat (Bq x)
      (LinearMap.ker π ⧸ (Ideal.span {x} : Ideal S) • (⊤ : Submodule S (LinearMap.ker π))) := by
    have : Module.Flat S (LinearMap.ker π) := (isFlat_iff_flat _).mp hK
    have h : IsFlat (Bq x)
        (LinearMap.ker π ⧸ (Ideal.span {x} : Ideal S) • (⊤ : Submodule S (LinearMap.ker π))) :=
      (isFlat_iff_flat _).mpr (Module.Flat.of_linearEquiv
        ((TensorProduct.quotTensorEquivQuotSMul (LinearMap.ker π)
          (Ideal.span {x} : Ideal S)).extendScalarsOfSurjective
            (Ideal.Quotient.mk_surjective : Function.Surjective (algebraMap S (Bq x)))).symm)
    exact @h
  exact (isFlat_iff_flat M).mp (IsFlat.of_exact hKq hZ ψ φ h1 h2 h3)

/-- **Base case.**  If a `S ⧸ (x)`-module `M` has `fd ≤ 1` both over `S ⧸ (x)` and over `S`, it
is `S ⧸ (x)`-flat (`isFlat_of_seq` with `F = S⁽ᴹ⁾`, `G = (S ⧸ (x))⁽ᴹ⁾`). -/
theorem isFlat_of_hasFlatDimensionLT_two (hx : x ∈ nonZeroDivisors S) (M : Type u)
    [AddCommGroup M] [Module (Bq x) M] [Module S M] [IsScalarTower S (Bq x) M]
    (hB : HasFlatDimensionLT 2 (ModuleCat.of (Bq x) M))
    (hS : HasFlatDimensionLT 2 (ModuleCat.of S M)) : Module.Flat (Bq x) M := by
  let π : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective S M
  let πq : (M →₀ Bq x) →ₗ[Bq x] M := Finsupp.linearCombination (Bq x) id
  have hπq : Function.Surjective πq := Finsupp.linearCombination_id_surjective _ M
  have hρπ : ∀ f, πq (ρ x M f) = π f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single m s =>
      simp only [πq, π, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.linearCombination_single, id, Algebra.linearMap_apply]
      exact algebraMap_smul (Bq x) s m
  exact isFlat_of_seq (fun f g h ↦ smul_injective hx M h) π hπ
    (CountableWeakGlobalDimTwo.isFlat_ker_of_hasFlatDimensionLT_two hS (isFlat_finsupp _) π hπ)
    (ρ x M) (ρ_surjective x M) (fun k hk ↦ exists_smul_eq hx k hk) πq hρπ
    (CountableWeakGlobalDimTwo.isFlat_ker_of_hasFlatDimensionLT_two hB (isFlat_finsupp _) πq hπq)

/-- **First change of rings (flat dimension, lower bound).**  For `x ∈ S⁰` and an
`S ⧸ (x)`-module `M`, `fd_{S/x} M < k + 2` and `fd_S M < k + 2` give `fd_{S/x} M < k + 1`.
Induction on `k`: the base case is `isFlat_of_hasFlatDimensionLT_two`; for the step, the kernel `Ω`
of `(S/x)⁽ᴹ⁾ ↠ M` drops one in both dimensions (`hasFlatDimensionLT_of_exact`, using
`fd_S (S/x)⁽ᴹ⁾ ≤ 1`). -/
theorem hasFlatDimensionLT_of_restrict (hx : x ∈ nonZeroDivisors S) (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module (Bq x) M] [Module S M] [IsScalarTower S (Bq x) M],
      HasFlatDimensionLT (k + 2) (ModuleCat.of (Bq x) M) →
      HasFlatDimensionLT (k + 2) (ModuleCat.of S M) →
      HasFlatDimensionLT (k + 1) (ModuleCat.of (Bq x) M) := by
  induction k with
  | zero =>
    intro M _ _ _ _ hB hS
    exact (hasFlatDimensionLT_one_iff _).mpr (isFlat_of_hasFlatDimensionLT_two hx M hB hS)
  | succ k ih =>
    intro M _ _ _ _ hB hS
    let πq : (M →₀ Bq x) →ₗ[Bq x] M := Finsupp.linearCombination (Bq x) id
    have hπq : Function.Surjective πq := Finsupp.linearCombination_id_surjective _ M
    have hΩB : HasFlatDimensionLT (k + 2) (ModuleCat.of (Bq x) (LinearMap.ker πq)) :=
      hasFlatDimensionLT_of_exact (LinearMap.ker πq).subtype πq (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _) hπq (k + 1)
        (hasFlatDimensionLT_of_isFlat (isFlat_finsupp _) _) hB
    have hΩS : HasFlatDimensionLT (k + 2) (ModuleCat.of S (LinearMap.ker πq)) :=
      hasFlatDimensionLT_of_exact ((LinearMap.ker πq).subtype.restrictScalars S)
        (πq.restrictScalars S) (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map πq) hπq (k + 1)
        (hasFlatDimensionLT_of_ge _ 2 (k + 2) (by omega) (hasFlatDimensionLT_two_finsupp hx M)) hS
    have hΩ := ih (LinearMap.ker πq) hΩB hΩS
    exact (hasFlatDimensionLT_succ_iff_ker (k + 1) _).mpr
      ⟨ModuleCat.of (Bq x) (M →₀ Bq x), ModuleCat.ofHom πq, isFlat_finsupp _, hπq, hΩ⟩

/-- `fd_{S/x} M = k + 1` (exactly) forces `fd_S M ≥ k + 2`. -/
theorem not_hasFlatDimensionLT_restrict (hx : x ∈ nonZeroDivisors S) (k : ℕ) (M : Type u)
    [AddCommGroup M] [Module (Bq x) M] [Module S M] [IsScalarTower S (Bq x) M]
    (hB : HasFlatDimensionLT (k + 2) (ModuleCat.of (Bq x) M))
    (hB' : ¬ HasFlatDimensionLT (k + 1) (ModuleCat.of (Bq x) M)) :
    ¬ HasFlatDimensionLT (k + 2) (ModuleCat.of S M) :=
  fun hS ↦ hB' (hasFlatDimensionLT_of_restrict hx k M hB hS)

/-- **`w.gl.dim S = ∞` from modules of every finite flat dimension over `S ⧸ (x)`.**  If
`x ∈ S⁰`, `S ⧸ (x) ≃+* A`, and `A` has, for every `k`, a module of flat dimension exactly `k + 1`,
then `w.gl.dim S = ∞`. -/
theorem weakGlobalDim_eq_top_of_quotient (hx : x ∈ nonZeroDivisors S) {A : Type u} [CommRing A]
    (e : Bq x ≃+* A)
    (h : ∀ k : ℕ, ∃ M : ModuleCat.{u} A,
      HasFlatDimensionLT (k + 2) M ∧ ¬ HasFlatDimensionLT (k + 1) M) :
    weakGlobalDim S = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_natCast_ge_of_ne_top hne
  obtain ⟨M, h1, h2⟩ := h m
  let : Module (Bq x) M := Module.compHom M e.toRingHom
  let : Module S M := Module.compHom M (e.toRingHom.comp (algebraMap S (Bq x)))
  have : IsScalarTower S (Bq x) M := ⟨fun s b n ↦ by
    change e (s • b) • n = e (algebraMap S (Bq x) s) • (e b • n)
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  have hB : HasFlatDimensionLT (m + 2) (ModuleCat.of (Bq x) M) :=
    WeakGlobalDimSymm.hasFlatDimensionLT_of_semilinear e (m + 2) (ModuleCat.of (Bq x) M) M
      (AddEquiv.refl _) (fun _ _ ↦ rfl) h1
  have hB' : ¬ HasFlatDimensionLT (m + 1) (ModuleCat.of (Bq x) M) := fun h' ↦ h2
    (WeakGlobalDimSymm.hasFlatDimensionLT_of_semilinear e.symm (m + 1) M (ModuleCat.of (Bq x) M)
      (AddEquiv.refl _) (fun a n ↦ by
        change a • n = e (e.symm a) • n
        rw [RingEquiv.apply_symm_apply]) h')
  have hS : HasFlatDimensionLT (m + 2) (ModuleCat.of S M) :=
    hasFlatDimensionLT_succ _ _ ((weakGlobalDim_le_natCast_iff S m).mp hm _)
  exact not_hasFlatDimensionLT_restrict hx m M hB hB' hS

end Comm

/-! ### Modules of exact flat dimension from localizations -/

section Localization

variable {A : Type u} [CommRing A]

/-- If a localization `V⁻¹A` has weak global dimension exactly `k + 1`, then `A` has a module of
flat dimension exactly `k + 1` (a `V⁻¹A`-module of that flat dimension, restricted to `A`). -/
theorem exists_module_of_localization (V : Submonoid A) (k : ℕ)
    (h : weakGlobalDim (Localization V) = ((k + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ M : ModuleCat.{u} A, HasFlatDimensionLT (k + 2) M ∧ ¬ HasFlatDimensionLT (k + 1) M := by
  have hle : weakGlobalDim (Localization V) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := h.le
  have hnle : ¬ weakGlobalDim (Localization V) ≤ ((k : ℕ) : WithBot ℕ∞) := by
    rw [h]
    exact_mod_cast (by omega : ¬ k + 1 ≤ k)
  rw [weakGlobalDim_le_natCast_iff] at hle hnle
  push Not at hnle
  obtain ⟨N, hN⟩ := hnle
  let : Module A N := Module.compHom N (algebraMap A (Localization V))
  have : IsScalarTower A (Localization V) N := IsScalarTower.of_compHom _ _ _
  refine ⟨ModuleCat.of A N, ?_, fun h' ↦ hN ?_⟩
  · have hfl : IsFlat A ((ModuleCat.restrictScalars (algebraMap A (Localization V))).obj
        (ModuleCat.of (Localization V) (Localization V))) := by
      have : Module.Flat A (Localization V) := IsLocalization.flat _ V
      have h0 : IsFlat A (Localization V) := (isFlat_iff_flat _).mpr this
      let e : Localization V ≃ₗ[A] ((ModuleCat.restrictScalars (algebraMap A (Localization V))).obj
          (ModuleCat.of (Localization V) (Localization V))) :=
        { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl, map_smul' := fun a y ↦ Algebra.smul_def a y }
      exact @IsFlat.of_linearEquiv A _ _ _ _ _ _ _ h0 e
    exact WeakGlobalDimRetract.hasFlatDimensionLT_restrictScalars (algebraMap A (Localization V)) hfl (k + 2) N (hle N)
  · have := isLocalizedModule_id V N (Localization V)
    exact hasFlatDimensionLT_of_isLocalizedModule V (k + 1) (ModuleCat.of A N) N LinearMap.id h'

end Localization

end FlatChangeOfRings

end DartLean
