module

public import DartLean.Slop.Dimension.GlobalDimension

@[expose] public section

universe u

open CategoryTheory Limits

namespace DartLean

/-!
# Bounds for the global dimension beyond `≤ 1`

`DartLean/Slop/Dimension/GlobalDimension.lean` stops at `globalDimension R ≤ 1 ↔ R` hereditary.  This file
adds what is needed to certify a global dimension of `2` (or any `n + 1`):

* `globalDimension_le_succ_of_forall_ideal` — the upper half.  Auslander's reduction
  (`globalDimension_le_natCast_of_quotients`) plus `hasProjectiveDimensionLE_quotient_succ`
  (`pd (R ⧸ I) ≤ pd I + 1`) turns `gl.dim R ≤ n + 1` into a statement about *left ideals only*:
  every left ideal has projective dimension `≤ n`.  For `n = 0` this is exactly
  `globalDimension_le_one_iff`.
* `two_le_globalDimension_of_not_projective_ideal` — the lower half: one non-projective left ideal
  forces `gl.dim R ≥ 2`.
* `hasProjectiveDimensionLE_one_of_exact` — the standard way to certify `pd M ≤ 1`: a projective
  presentation `0 → K → P → M → 0` with `K` projective.
* `projective_prod`, `projective_of_linearEquiv` — the small projectivity toolkit those arguments
  need; direct summands are
  TauCeti's `Module.Projective.of_isCompl`.

Everything here is for arbitrary (noncommutative) rings, with `Ideal R` meaning *left* ideals; the
right-handed statements are obtained by applying them to `Rᵐᵒᵖ`.
-/

/-! ## Order arithmetic in `WithBot ℕ∞` -/

/-- In `WithBot ℕ∞` there is nothing strictly between `1` and `2`. -/
theorem two_le_of_not_le_one {x : WithBot ℕ∞} (h : ¬ x ≤ 1) : (2 : WithBot ℕ∞) ≤ x := by
  induction x with
  | bot => exact absurd bot_le h
  | coe y =>
    induction y with
    | top => exact le_top
    | coe n =>
      have hn : ¬ (n ≤ 1) := by
        intro hn
        exact h (by exact_mod_cast hn)
      have h2 : 2 ≤ n := by omega
      have h3 : ((2 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by exact_mod_cast h2
      simpa using h3

/-- In `WithBot ℕ∞` there is nothing strictly between `0` and `1`. -/
theorem one_le_of_not_le_zero {x : WithBot ℕ∞} (h : ¬ x ≤ 0) : (1 : WithBot ℕ∞) ≤ x := by
  induction x with
  | bot => exact absurd bot_le h
  | coe y =>
    induction y with
    | top => exact le_top
    | coe n =>
      have hn : ¬ (n ≤ 0) := by
        intro hn
        exact h (by exact_mod_cast hn)
      have h1 : 1 ≤ n := by omega
      have h3 : ((1 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by exact_mod_cast h1
      simpa using h3

/-! ## A small projectivity toolkit -/

variable {R : Type u} [Ring R]

/-- Projectivity transports along a linear equivalence. -/
theorem projective_of_linearEquiv {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Projective R M] (e : M ≃ₗ[R] N) : Module.Projective R N :=
  Module.Projective.of_equiv' e

/-- A product of two projective modules is projective (Mathlib has the direct-sum version only
through `Module.Free`). -/
theorem projective_prod {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Projective R M] [Module.Projective R N] : Module.Projective R (M × N) := by
  obtain ⟨M₁, _, _, _, i₁, s₁, h₁⟩ := Module.Projective.iff_split.mp ‹Module.Projective R M›
  obtain ⟨M₂, _, _, _, i₂, s₂, h₂⟩ := Module.Projective.iff_split.mp ‹Module.Projective R N›
  refine Module.Projective.of_split (M := M₁ × M₂) (i₁.prodMap i₂) (s₁.prodMap s₂) ?_
  rw [LinearMap.prodMap_comp, h₁, h₂, LinearMap.prodMap_id]

/-- **A two-generator retraction certifies projectivity of a left ideal.**  If `w₁, w₂ ∈ X` and
there is an `R`-linear `i : X → R × R` with `(i m).1 * w₁ + (i m).2 * w₂ = m` for every `m ∈ X`,
then `X` is a direct summand of `R × R`, hence projective.  (Take `w₂ = 0` for a cyclic `X`.) -/
theorem projective_of_retract₂ (X : Ideal R) (w₁ w₂ : R) (hw₁ : w₁ ∈ X) (hw₂ : w₂ ∈ X)
    (i : X →ₗ[R] R × R) (h : ∀ m : X, (i m).1 * w₁ + (i m).2 * w₂ = (m : R)) :
    Module.Projective R X := by
  have : Module.Projective R (R × R) := projective_prod
  have hmem : ∀ yz : R × R, yz.1 * w₁ + yz.2 * w₂ ∈ X := fun yz ↦
    X.add_mem (by simpa using X.smul_mem yz.1 hw₁) (by simpa using X.smul_mem yz.2 hw₂)
  let s : R × R →ₗ[R] X :=
    { toFun := fun yz ↦ ⟨yz.1 * w₁ + yz.2 * w₂, hmem yz⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp [add_mul]
        abel
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp [mul_assoc, mul_add] }
  refine Module.Projective.of_split (M := R × R) i s ?_
  ext m
  exact h m

/-! ## Certifying `pd M ≤ 1` -/

/-- A projective module has projective dimension `≤ 1` (indeed `≤ 0`). -/
theorem hasProjectiveDimensionLE_one_of_projective (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Projective R M] : HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  have : HasProjectiveDimensionLT (ModuleCat.of R M) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := R) M).mp inferInstance)
  exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R M) 1 2 (by norm_num)

/-- **A projective presentation with projective kernel certifies `pd M ≤ 1`**: if `K → P → M` is
exact with `i` injective, `f` surjective and both `K` and `P` projective, then `M` has projective
dimension at most `1`. -/
theorem hasProjectiveDimensionLE_one_of_exact {K P M : Type u} [AddCommGroup K] [Module R K]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [Module.Projective R K] [Module.Projective R P]
    (i : K →ₗ[R] P) (f : P →ₗ[R] M) (hex : Function.Exact i f) (hi : Function.Injective i)
    (hf : Function.Surjective f) :
    HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  let S : ShortComplex (ModuleCat.{u} R) :=
    { X₁ := ModuleCat.of R K
      X₂ := ModuleCat.of R P
      X₃ := ModuleCat.of R M
      f := ModuleCat.ofHom i
      g := ModuleCat.ofHom f
      zero := by ext x; exact hex.apply_apply_eq_zero x }
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hi hf
  have h₁ : HasProjectiveDimensionLT S.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := R) K).mp inferInstance)
  have : HasProjectiveDimensionLT S.X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := R) P).mp inferInstance)
  have h₂ : HasProjectiveDimensionLT S.X₂ 2 :=
    hasProjectiveDimensionLT_of_ge S.X₂ 1 2 (by norm_num)
  exact hS.hasProjectiveDimensionLT_X₃ 1 h₁ h₂

/-! ## From left ideals to the global dimension -/

/-- `pd (R ⧸ I) ≤ pd I + 1` for a left ideal `I`.  (The case `n = 0` is
`hasProjectiveDimensionLE_quotient_of_projective`.) -/
theorem hasProjectiveDimensionLE_quotient_succ (I : Ideal R) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R I) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (n + 1) := by
  have : HasProjectiveDimensionLT (idealShortComplex I).X₂ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      (inferInstanceAs (CategoryTheory.Projective (ModuleCat.of R R)))
  have hR : HasProjectiveDimensionLT (idealShortComplex I).X₂ (n + 2) :=
    hasProjectiveDimensionLT_of_ge (idealShortComplex I).X₂ 1 (n + 2) (by omega)
  exact (idealShortComplex_shortExact I).hasProjectiveDimensionLT_X₃ (n + 1) h hR

/-- **`gl.dim R ≤ n + 1` as soon as every left ideal has projective dimension `≤ n`.**
For `n = 0` this is the easy half of `globalDimension_le_one_iff`. -/
theorem globalDimension_le_succ_of_forall_ideal (R : Type u) [Ring R] (n : ℕ)
    (h : ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R I) n) :
    globalDimension.{u} R ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
  refine globalDimension_le_natCast_of_quotients R (n + 1) fun I ↦ ?_
  have := hasProjectiveDimensionLE_quotient_succ I n (h I)
  exact hasProjectiveDimensionLT_of_iso
    ((Shrink.linearEquiv R (R ⧸ I)).symm.toModuleIso) (n + 2)

/-- **A non-projective left ideal forces `gl.dim R ≥ 2`.** -/
theorem two_le_globalDimension_of_not_projective_ideal (R : Type u) [Ring R] {I : Ideal R}
    (h : ¬ Module.Projective R I) : (2 : WithBot ℕ∞) ≤ globalDimension.{u} R :=
  two_le_of_not_le_one fun hle ↦ h ((globalDimension_le_one_iff R).mp hle I)

/-- **`gl.dim R = 2`**, packaged: every left ideal has projective dimension `≤ 1`, and at least
one of them is not projective. -/
theorem globalDimension_eq_two (R : Type u) [Ring R]
    (hle : ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R I) 1)
    {I : Ideal R} (hI : ¬ Module.Projective R I) :
    globalDimension.{u} R = 2 :=
  le_antisymm (by simpa using globalDimension_le_succ_of_forall_ideal R 1 hle)
    (two_le_globalDimension_of_not_projective_ideal R hI)

end DartLean
