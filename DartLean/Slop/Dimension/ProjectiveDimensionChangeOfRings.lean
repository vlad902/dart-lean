module

public import DartLean.Slop.Dimension.FlatDimensionChangeOfRings
public import TauCeti.RingTheory.Regular.ProjectiveDimension

@[expose] public section

/-!
# First change of rings for projective dimension

I. Kaplansky, *Commutative Rings* (rev. ed. 1974), §4-1 Theorem C (p. 124; Theorem 202 of the
1970 edition): for a non-zero-divisor `x` of a commutative ring `S`, `B = S ⧸ (x)` and a
`B`-module `M` with `pd_B M = n < ∞`, `pd_S M = n + 1`.  Both halves are proved here, in the
`HasProjectiveDimensionLT` packaging of `FlatDimensionChangeOfRings.lean` (whose flat-dimension
argument this mirrors):

* `hasProjectiveDimensionLT_of_restrict` (lower bound): `pd_B M < k + 2` and `pd_S M < k + 2`
  give `pd_B M < k + 1`.  Base case `projective_of_hasProjectiveDimensionLT_two`: the sequence
  `0 → M → K/xK → Ω → 0` (`K` the `S`-syzygy, `Ω` the `B`-syzygy of `M`) splits.
* `hasProjectiveDimensionLT_restrict` (upper bound): `pd_B M < k + 1` gives `pd_S M < k + 2`.
* `natCast_le_globalDimension_of_not_hasProjectiveDimensionLT`: one module with `pd ≥ n` forces
  `gl.dim ≥ n`.
-/

universe u

open CategoryTheory TensorProduct

namespace DartLean

namespace ProjChangeOfRings

open FlatChangeOfRings

/-! ### Short exact sequences of linear maps -/

section SES

variable {R : Type u} [Ring R] {X P Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup P] [Module R P] [AddCommGroup Z] [Module R Z]

/-- `0 → X → P → Z → 0` as a short complex of `ModuleCat R`. -/
noncomputable abbrev sc (i : X →ₗ[R] P) (p : P →ₗ[R] Z) (hex : Function.Exact i p) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p) (by
    ext y; exact hex.apply_apply_eq_zero y)

/-- `pd P < n`, `pd Z < n + 1` ⟹ `pd X < n`. -/
theorem pd_X₁ (i : X →ₗ[R] P) (p : P →ₗ[R] Z) (hi : Function.Injective i)
    (hex : Function.Exact i p) (hp : Function.Surjective p) (n : ℕ)
    (hP : HasProjectiveDimensionLT (ModuleCat.of R P) n)
    (hZ : HasProjectiveDimensionLT (ModuleCat.of R Z) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of R X) n :=
  (ModuleCat.shortComplex_shortExact (sc i p hex) hex hi hp).hasProjectiveDimensionLT_X₁ n hP hZ

/-- `pd X < n`, `pd P < n + 1` ⟹ `pd Z < n + 1`. -/
theorem pd_X₃ (i : X →ₗ[R] P) (p : P →ₗ[R] Z) (hi : Function.Injective i)
    (hex : Function.Exact i p) (hp : Function.Surjective p) (n : ℕ)
    (hX : HasProjectiveDimensionLT (ModuleCat.of R X) n)
    (hP : HasProjectiveDimensionLT (ModuleCat.of R P) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of R Z) (n + 1) :=
  (ModuleCat.shortComplex_shortExact (sc i p hex) hex hi hp).hasProjectiveDimensionLT_X₃ n hX hP

theorem pd_of_projective (Q : Type u) [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (n : ℕ) : HasProjectiveDimensionLT (ModuleCat.of R Q) (n + 1) := by
  have : Projective (ModuleCat.of R Q) := (IsProjective.iff_projective (R := R) Q).mp inferInstance
  exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)

theorem projective_of_pd_one {Q : Type u} [AddCommGroup Q] [Module R Q]
    (h : HasProjectiveDimensionLT (ModuleCat.of R Q) 1) : Module.Projective R Q :=
  (IsProjective.iff_projective (R := R) Q).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr h)

/-- The kernel of a surjection from a projective module onto a module of `pd ≤ 1` is projective. -/
theorem projective_ker [Module.Projective R P] (p : P →ₗ[R] Z) (hp : Function.Surjective p)
    (hZ : HasProjectiveDimensionLT (ModuleCat.of R Z) 2) :
    Module.Projective R (LinearMap.ker p) :=
  projective_of_pd_one <| pd_X₁ (LinearMap.ker p).subtype p (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map p) hp 1 (pd_of_projective _ 0) hZ

end SES

/-- **One module of projective dimension `≥ n` forces `gl.dim R ≥ n`.** -/
theorem natCast_le_globalDimension_of_not_hasProjectiveDimensionLT {R : Type u} [Ring R]
    (n : ℕ) (M : ModuleCat.{u} R) (h : ¬ HasProjectiveDimensionLT M n) :
    ((n : ℕ) : WithBot ℕ∞) ≤ globalDimension.{u} R :=
  ((projectiveDimension_ge_iff M n).mpr h).trans (le_iSup (fun M : ModuleCat.{u} R ↦
    projectiveDimension M) M)

/-! ### Change of rings along `S → S ⧸ (x)` -/

section Comm

variable {S : Type u} [CommRing S] {x : S}

/-- `ι →₀ S ⧸ (x)` has projective dimension `≤ 1` over `S`: `0 → Sᵢ →x Sᵢ → (S/x)ᵢ → 0`. -/
theorem hasProjectiveDimensionLT_two_finsupp (hx : x ∈ nonZeroDivisors S) (ι : Type u) :
    HasProjectiveDimensionLT (ModuleCat.of S (ι →₀ Bq x)) 2 := by
  let m : (ι →₀ S) →ₗ[S] (ι →₀ S) := x • LinearMap.id
  have hex : Function.Exact m (ρ x ι) := by
    intro k
    constructor
    · intro hk
      obtain ⟨f, hf⟩ := exists_smul_eq hx k hk
      exact ⟨f, hf⟩
    · rintro ⟨f, rfl⟩
      change ρ x ι (x • f) = 0
      rw [map_smul]
      exact x_smul_eq_zero x _
  exact pd_X₃ m (ρ x ι) (smul_injective hx ι) hex (ρ_surjective x ι) 1
    (pd_of_projective _ 0) (pd_of_projective _ 1)

variable (x) in
/-- The free presentation of a `S ⧸ (x)`-module over `S ⧸ (x)`. -/
noncomputable abbrev πq (M : Type u) [AddCommGroup M] [Module (Bq x) M] :
    (M →₀ Bq x) →ₗ[Bq x] M :=
  Finsupp.linearCombination (Bq x) id

/-- **Projective base case, abstractly.**  In the setting of `FlatChangeOfRings.exists_seq`, if
`ker π` is `S`-projective and `ker πq` is `S ⧸ (x)`-projective, then `K/xK = (S/x) ⊗ K` is
projective, the sequence `0 → M → K/xK → ker πq → 0` splits, and `M` is `S ⧸ (x)`-projective. -/
theorem projective_of_seq {M F G : Type u} [AddCommGroup M] [Module (Bq x) M] [Module S M]
    [IsScalarTower S (Bq x) M] [AddCommGroup F] [Module S F] [AddCommGroup G] [Module (Bq x) G]
    [Module S G] [IsScalarTower S (Bq x) G]
    (hxF : ∀ f g : F, x • f = x • g → f = g) (π : F →ₗ[S] M) (hπ : Function.Surjective π)
    (hK : Module.Projective S (LinearMap.ker π)) (ρ : F →ₗ[S] G) (hρs : Function.Surjective ρ)
    (hρ : ∀ k, ρ k = 0 → ∃ f, x • f = k) (πq : G →ₗ[Bq x] M) (hρπ : ∀ f, πq (ρ f) = π f)
    (hZ : Module.Projective (Bq x) (LinearMap.ker πq)) : Module.Projective (Bq x) M := by
  obtain ⟨ψ, φ, h1, h2, h3⟩ := exists_seq hxF π hπ ρ hρs hρ πq hρπ
  have hKq : Module.Projective (Bq x)
      (LinearMap.ker π ⧸ (Ideal.span {x} : Ideal S) • (⊤ : Submodule S (LinearMap.ker π))) :=
    Module.Projective.of_equiv ((TensorProduct.quotTensorEquivQuotSMul (LinearMap.ker π)
      (Ideal.span {x} : Ideal S)).extendScalarsOfSurjective
        (Ideal.Quotient.mk_surjective : Function.Surjective (algebraMap S (Bq x))))
  -- the sequence splits because `Z` is projective
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id h2
  obtain ⟨r, hr⟩ := ((h3.split_tfae h1 h2).out 1 2).mp
    (⟨σ, hσ⟩ : ∃ l, φ ∘ₗ l = LinearMap.id)
  exact Module.Projective.of_split ψ r hr

/-- **Base case.**  If a `S ⧸ (x)`-module `M` has `pd ≤ 1` both over `S ⧸ (x)` and over `S`, it
is `S ⧸ (x)`-projective (`projective_of_seq` with `F = S⁽ᴹ⁾`, `G = (S ⧸ (x))⁽ᴹ⁾`). -/
theorem projective_of_hasProjectiveDimensionLT_two (hx : x ∈ nonZeroDivisors S) (M : Type u)
    [AddCommGroup M] [Module (Bq x) M] [Module S M] [IsScalarTower S (Bq x) M]
    (hB : HasProjectiveDimensionLT (ModuleCat.of (Bq x) M) 2)
    (hS : HasProjectiveDimensionLT (ModuleCat.of S M) 2) : Module.Projective (Bq x) M := by
  let π : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective S M
  have hπq : Function.Surjective (πq x M) := Finsupp.linearCombination_id_surjective _ M
  have hρπ : ∀ f, πq x M (ρ x M f) = π f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single m s =>
      simp only [πq, π, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.linearCombination_single, id, Algebra.linearMap_apply]
      exact algebraMap_smul (Bq x) s m
  exact projective_of_seq (fun f g h ↦ smul_injective hx M h) π hπ (projective_ker π hπ hS)
    (ρ x M) (ρ_surjective x M) (fun k hk ↦ exists_smul_eq hx k hk) (πq x M) hρπ
    (projective_ker (πq x M) hπq hB)

/-- **First change of rings (projective dimension, lower bound).**  For `x ∈ S⁰` and an
`S ⧸ (x)`-module `M`, `pd_{S/x} M < k + 2` and `pd_S M < k + 2` give `pd_{S/x} M < k + 1`. -/
theorem hasProjectiveDimensionLT_of_restrict (hx : x ∈ nonZeroDivisors S) (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module (Bq x) M] [Module S M] [IsScalarTower S (Bq x) M],
      HasProjectiveDimensionLT (ModuleCat.of (Bq x) M) (k + 2) →
      HasProjectiveDimensionLT (ModuleCat.of S M) (k + 2) →
      HasProjectiveDimensionLT (ModuleCat.of (Bq x) M) (k + 1) := by
  induction k with
  | zero =>
    intro M _ _ _ _ hB hS
    have := projective_of_hasProjectiveDimensionLT_two hx M hB hS
    exact pd_of_projective M 0
  | succ k ih =>
    intro M _ _ _ _ hB hS
    have hπq : Function.Surjective (πq x M) := Finsupp.linearCombination_id_surjective _ M
    have hΩB : HasProjectiveDimensionLT (ModuleCat.of (Bq x) (LinearMap.ker (πq x M))) (k + 2) :=
      pd_X₁ (LinearMap.ker (πq x M)).subtype (πq x M) (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _) hπq (k + 2) (pd_of_projective _ _) hB
    have := hasProjectiveDimensionLT_two_finsupp hx M
    have hΩS : HasProjectiveDimensionLT (ModuleCat.of S (LinearMap.ker (πq x M))) (k + 2) :=
      pd_X₁ ((LinearMap.ker (πq x M)).subtype.restrictScalars S) ((πq x M).restrictScalars S)
        (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map (πq x M)) hπq (k + 2)
        (hasProjectiveDimensionLT_of_ge _ 2 (k + 2) (by omega)) hS
    have hΩ := ih (LinearMap.ker (πq x M)) hΩB hΩS
    exact pd_X₃ (LinearMap.ker (πq x M)).subtype (πq x M) (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_ker_map _) hπq (k + 1) hΩ (pd_of_projective _ _)

/-- **First change of rings (projective dimension, upper bound).**  For `x ∈ S⁰` and an
`S ⧸ (x)`-module `M`, `pd_{S/x} M < k + 1` gives `pd_S M < k + 2`. -/
theorem hasProjectiveDimensionLT_restrict (hx : x ∈ nonZeroDivisors S) (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module (Bq x) M] [Module S M] [IsScalarTower S (Bq x) M],
      HasProjectiveDimensionLT (ModuleCat.of (Bq x) M) (k + 1) →
      HasProjectiveDimensionLT (ModuleCat.of S M) (k + 2) := fun M _ _ _ _ hB ↦
  have : HasProjectiveDimensionLE (ModuleCat.of (Bq x) M) k := hB
  ModuleCat.hasProjectiveDimensionLE_of_isScalarTower_quotient hx k M

end Comm

end ProjChangeOfRings

end DartLean
