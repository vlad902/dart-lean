module

public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.Rings.R_132.Def
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import DartLean.Slop.Dimension.KrullDimFamilies

@[expose] public section

open MvPolynomial IsLocalRing

namespace DartLean

namespace R_132.P115

/-! # `RING_000132` is not a regular local ring (`PROP_000115`, **lacks**)

DaRT's reason is *"because `R[[X]]` is not a UFD, `R` cannot be regular"* (regular local ⟹
`R[[X]]` regular local ⟹ UFD, Auslander–Buchsbaum).  We use the direct argument instead:
`R = 𝔽[x,y,z]_{(x,y,z)}/(x²+y³+z⁷)` is a hypersurface whose equation lies in `𝔪²`, so

* `dim R ≤ dim 𝔽[x,y,z]/(f) ≤ 3 − 1 = 2` (`f` is a nonzerodivisor of the domain `𝔽[x,y,z]`);
* the maximal ideal needs at least `3` generators: the local homomorphism
  `φ : R → 𝔽 ⊕ 𝔽³` (trivial square-zero extension) sending `x, y, z` to the three basis vectors
  of the square-zero part is well defined since `φ(f) = e₀² + e₁³ + e₂⁷ = 0`; for a generating set
  `s` of `𝔪`, the square-zero parts of `φ(𝔪)` lie in the `𝔽`-span of those of `φ(s)`, yet they
  contain the whole of `𝔽³`.

So `spanFinrank 𝔪 ≥ 3 > 2 ≥ dim R`, and `R` is not regular. -/

variable (prm : R_132.Param.{u})

/-- The trivial square-zero extension `𝔽 ⊕ 𝔽³`. -/
abbrev T (prm : R_132.Param.{u}) : Type u := TrivSqZeroExt prm.F (Fin 3 → prm.F)

/-- `x_i ↦ eᵢ` on `𝔽[x, y, z]`. -/
noncomputable def ψ₀ : R_132Poly prm →+* T prm :=
  eval₂Hom (TrivSqZeroExt.inlHom prm.F (Fin 3 → prm.F))
    (fun i => TrivSqZeroExt.inr (Pi.single i 1))

theorem inr_pow_eq_zero (v : Fin 3 → prm.F) {n : ℕ} (hn : 2 ≤ n) :
    (TrivSqZeroExt.inr v : T prm) ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_two, TrivSqZeroExt.inr_mul_inr, zero_mul]

theorem ψ₀_f : ψ₀ prm (f_132 prm) = 0 := by
  simp only [ψ₀, f_132, map_add, map_pow, coe_eval₂Hom, eval₂_X]
  rw [inr_pow_eq_zero prm _ (le_refl 2), inr_pow_eq_zero prm _ (by norm_num),
    inr_pow_eq_zero prm _ (by norm_num)]
  simp

theorem fst_comp_ψ₀ :
    (TrivSqZeroExt.fstHom prm.F prm.F (Fin 3 → prm.F)).toRingHom.comp (ψ₀ prm) =
      (eval (0 : Fin 3 → prm.F) : R_132Poly prm →+* prm.F) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ψ₀]
  · intro i; simp [ψ₀]

/-- `ψ₀` descended to `A_132`. -/
noncomputable def ψA : A_132 prm →+* T prm :=
  Ideal.Quotient.lift _ (ψ₀ prm) <| by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, ψ₀_f, mul_zero]

theorem ψA_π (p : R_132Poly prm) : ψA prm (π_132 prm p) = ψ₀ prm p := rfl

theorem fst_ψA (a : A_132 prm) : (ψA prm a).fst = ε_132 prm a := by
  obtain ⟨p, rfl⟩ := π_132_surjective prm a
  rw [ψA_π, ε_132_π]
  exact congrArg (fun g => g p) (fst_comp_ψ₀ prm)

theorem isUnit_ψA (s : (m_132 prm).primeCompl) : IsUnit (ψA prm s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_ψA, isUnit_iff_ne_zero]
  intro h
  have hk : (s : A_132 prm) ∈ RingHom.ker (ε_132 prm) := h
  rw [ker_ε_132] at hk
  exact s.property hk

/-- The local homomorphism `R_132 → 𝔽 ⊕ 𝔽³`. -/
noncomputable def φ : Localization.AtPrime (m_132 prm) →+* T prm :=
  IsLocalization.lift (M := (m_132 prm).primeCompl) (isUnit_ψA prm)

theorem φ_algebraMap (a : A_132 prm) :
    φ prm (algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)) a) = ψA prm a :=
  IsLocalization.lift_eq _ a

/-- The generators `x_i` of the maximal ideal of `R_132`. -/
noncomputable def xs (i : Fin 3) : Localization.AtPrime (m_132 prm) :=
  algebraMap (A_132 prm) (Localization.AtPrime (m_132 prm)) (π_132 prm (X i))

theorem φ_xs (i : Fin 3) : φ prm (xs prm i) = TrivSqZeroExt.inr (Pi.single i 1) := by
  rw [xs, φ_algebraMap, ψA_π]
  simp [ψ₀]

/-- `fst ∘ φ` kills the maximal ideal: its kernel is maximal (it is onto `𝔽`). -/
theorem fst_φ_eq_zero {r : Localization.AtPrime (m_132 prm)}
    (hr : r ∈ maximalIdeal (Localization.AtPrime (m_132 prm))) : (φ prm r).fst = 0 := by
  let g : Localization.AtPrime (m_132 prm) →+* prm.F :=
    (TrivSqZeroExt.fstHom prm.F prm.F (Fin 3 → prm.F)).toRingHom.comp (φ prm)
  have hsurj : Function.Surjective g := by
    intro a
    refine ⟨algebraMap (A_132 prm) _ (π_132 prm (C a)), ?_⟩
    simp only [g, RingHom.comp_apply, φ_algebraMap, ψA_π]
    simp [ψ₀]
  have hmax : (RingHom.ker g).IsMaximal := RingHom.ker_isMaximal_of_surjective g hsurj
  have heq : RingHom.ker g = maximalIdeal _ := IsLocalRing.eq_maximalIdeal hmax
  rw [← heq, RingHom.mem_ker] at hr
  exact hr

theorem xs_mem (i : Fin 3) : xs prm i ∈ maximalIdeal (Localization.AtPrime (m_132 prm)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, xs]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by fin_cases i <;> simp))

/-- **The maximal ideal of `R_132` needs at least three generators.** -/
theorem three_le_spanFinrank :
    3 ≤ (maximalIdeal (Localization.AtPrime (m_132 prm))).spanFinrank := by
  classical
  set Rl := Localization.AtPrime (m_132 prm)
  have hfg : (maximalIdeal Rl).FG := IsNoetherian.noetherian _
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  let L : Rl → Fin 3 → prm.F := fun r => (φ prm r).snd
  let W : Submodule prm.F (Fin 3 → prm.F) := Submodule.span prm.F ((s.image L : Finset _) : Set (Fin 3 → prm.F))
  have key : ∀ r ∈ maximalIdeal Rl, L r ∈ W := by
    intro r hr
    have hr' : r ∈ Submodule.span Rl s := by rw [hspan]; exact hr
    clear hr
    induction hr' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    | zero => simp [L]
    | add x y _ _ hx hy => simpa [L] using W.add_mem hx hy
    | smul a x hxm hx =>
      have hx0 : (φ prm x).fst = 0 := fst_φ_eq_zero prm (hspan ▸ hxm)
      simp only [smul_eq_mul, L, map_mul, TrivSqZeroExt.snd_mul, hx0]
      simpa using W.smul_mem _ hx
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun prm.F (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := key _ (xs_mem prm i)
    simpa [L, φ_xs] using this
  have h1 : Module.finrank prm.F W ≤ (s.image L).card := finrank_span_finset_le_card _
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  rw [← hcard]
  exact h1.trans Finset.card_image_le

/-- `dim 𝔽[x, y, z]/(f) ≤ 2`. -/
theorem ringKrullDim_A_le_two : ringKrullDim (A_132 prm) ≤ 2 := by
  have hf : f_132 prm ≠ 0 := by
    intro h
    have := congrArg (eval (![1, 0, 0] : Fin 3 → prm.F)) h
    simp [f_132] at this
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h
  have h' : ringKrullDim (R_132Poly prm ⧸ Ideal.span {f_132 prm}) + 1 ≤ 3 := by simpa using h
  exact DartLean.withBot_le_two_of_add_one_le_three h'

theorem ringKrullDim_le_two : ringKrullDim (Localization.AtPrime (m_132 prm)) ≤ 2 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (m_132 prm) (Localization.AtPrime (m_132 prm))]
  exact (Ideal.height_le_ringKrullDim_of_ne_top (m_132_isMaximal prm).ne_top).trans
    (ringKrullDim_A_le_two prm)

end R_132.P115

/-- DART records `RING_000132 × PROP_000115` ("regular local") as **lacks**. -/
@[dart_ring_property]
theorem not_P_115_R_132 (prm : R_132.Param.{u}) : ¬ P_115 (R_132 prm) := by
  rintro ⟨_, hreg⟩
  have hreg' : IsRegularLocalRing (Localization.AtPrime (m_132 prm)) := hreg
  have h := hreg'.spanFinrank_maximalIdeal
  have h3 := R_132.P115.three_le_spanFinrank prm
  have h2 := R_132.P115.ringKrullDim_le_two prm
  rw [← h] at h2
  have : ((maximalIdeal (Localization.AtPrime (m_132 prm))).spanFinrank : WithBot ℕ∞) ≤
      ((2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h2
  have := WithBot.coe_le_coe.mp this
  norm_cast at this
  omega

end DartLean
