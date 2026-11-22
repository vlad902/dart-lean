module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_166.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.FreeAlgebra.FreeAlgebraGlobalDim
public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.Rings.R_166.Grading
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimensionBounds

@[expose] public section

namespace DartLean

/-! # `RING_000166` (`ℤ⟨x₀, x₁, …⟩`) is not semihereditary (`PROP_000071`)

The finitely generated left ideal `I = R·2 + R·x₀` is not projective.  If it were, the surjection
`R² → I`, `(p, q) ↦ p·2 + q·x₀` would split by some `σ`.  Write `σ(2) = (p, q)` and
`σ(x₀) = (u, v)`.  Then `p·2 + q·x₀ = 2`, and since `x₀ · 2 = 2 · x₀` in `I`, linearity gives
`x₀ p = 2 u`.  Under `ℤ⟨x⟩ → ℤ[X]` (`x₀ ↦ X`, other letters `↦ 0`) this reads `2P + XQ = 2` and
`XP = 2U`; the constant term of the first gives `P(0) = 1`, the `X`-coefficient of the second
gives `P(0) = 2U₁`.  Contradiction.  (DaRT's argument via `Tor^{ℤ[x₀]}_2(F₂, F₂) ≠ 0` reduces to
the same fact that `(2, x)` is not projective over `ℤ[x]`.)  The right side follows by word
reversal. -/

namespace R_166

open Polynomial R_166

/-- `ℤ⟨x⟩ → ℤ[X]`: `x₀ ↦ X`, every other letter `↦ 0`. -/
noncomputable def π : FreeAlgebra ℤ ℕ →+* ℤ[X] :=
  (FreeAlgebra.lift ℤ fun i : ℕ => if i = 0 then (X : ℤ[X]) else 0).toRingHom

theorem π_x0 : π (x 0) = X := by simp [π, x]

theorem not_P_71_left : ¬ P_71.left R_166 := by
  classical
  intro h
  let I : Ideal (FreeAlgebra ℤ ℕ) := Ideal.span {2, x 0}
  have hIfg : I.FG := ⟨{2, x 0}, by simp [I]⟩
  have hproj : Module.Projective (FreeAlgebra ℤ ℕ) I := h I hIfg
  let g1 : I := ⟨2, Ideal.subset_span (by simp)⟩
  let g2 : I := ⟨x 0, Ideal.subset_span (by simp)⟩
  let μ : (FreeAlgebra ℤ ℕ × FreeAlgebra ℤ ℕ) →ₗ[FreeAlgebra ℤ ℕ] I :=
    (LinearMap.toSpanSingleton _ I g1).coprod (LinearMap.toSpanSingleton _ I g2)
  have hμ : ∀ p q, (μ (p, q) : FreeAlgebra ℤ ℕ) = p * 2 + q * x 0 := fun p q => by
    simp [μ, g1, g2, LinearMap.toSpanSingleton_apply]
  have hsurj : Function.Surjective μ := by
    rintro ⟨y, hy⟩
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hy
    exact ⟨(c, d), Subtype.ext (by rw [hμ]; simpa using hcd)⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property μ LinearMap.id hsurj
  have h1 : μ (σ g1) = g1 := LinearMap.congr_fun hσ g1
  have hcomm : (x 0) • g1 = (2 : FreeAlgebra ℤ ℕ) • g2 := Subtype.ext (by
    change x 0 * 2 = 2 * x 0
    exact (Nat.cast_commute 2 (x 0)).symm)
  have h2 : x 0 • σ g1 = (2 : FreeAlgebra ℤ ℕ) • σ g2 := by
    rw [← map_smul, ← map_smul, hcomm]
  set p := (σ g1).1
  set q := (σ g1).2
  set u := (σ g2).1
  have e1 : p * 2 + q * x 0 = 2 := by
    have := congrArg Subtype.val h1
    rw [← Prod.mk.eta (p := σ g1), hμ] at this
    exact this
  have e2 : x 0 * p = 2 * u := congrArg Prod.fst h2
  have f1 := congrArg (fun r => (π r).coeff 0) e1
  have f2 := congrArg (fun r => (π r).coeff 1) e2
  simp only [map_add, map_mul, map_ofNat, π_x0, coeff_add, coeff_mul_X_zero, add_zero,
    coeff_X_mul] at f1 f2
  rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_mul_C] at f1
  rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul] at f2
  rw [coeff_C_zero] at f1
  omega

end R_166

/-- **`#R_166 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since it is not Noetherian. -/
@[dart_ring_fact]
theorem R_166_card_eq : Cardinal.mk R_166 = Cardinal.aleph0 := by
  have : Countable R_166 := P_149_R_166
  have : Infinite R_166 := infinite_of_not_isNoetherianRing not_P_64_left_R_166
  exact Cardinal.mk_eq_aleph0 R_166

/-- **DART's `DIM_000001` for `RING_000166`: `∞`.**  The free algebra `ℤ⟨x₀, x₁, …⟩` maps onto
the commutative polynomial ring `ℤ[x₀, x₁, …]`, which has infinite Krull dimension
(`ringKrullDim_mvPolynomial_of_infinite`), and a surjection can only lower the dimension
(`ringClassicalKrullDim_le_of_surjective`). -/
@[dart_ring_fact]
theorem R_166_krullDim_eq : ringClassicalKrullDim R_166 = ⊤ := by
  refine top_le_iff.mp ?_
  have hsurj : Function.Surjective
      (FreeAlgebra.lift ℤ (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) : FreeAlgebra ℤ ℕ →+*
        MvPolynomial ℕ ℤ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨algebraMap ℤ _ a, by simp⟩
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ a b⟩
    | mul_X p i hp =>
      obtain ⟨a, rfl⟩ := hp
      exact ⟨a * FreeAlgebra.ι ℤ i, by simp⟩
  have h := ringClassicalKrullDim_le_of_surjective _ hsurj
  rw [ringClassicalKrullDim_eq_ringKrullDim, ringKrullDim_mvPolynomial_of_infinite] at h
  exact h

namespace R_166

/-- `ℤ` is hereditary: `gl.dim ℤ ≤ 1`. -/
theorem globalDimension_int_le_one : globalDimension.{0} ℤ ≤ 1 :=
  (globalDimension_le_one_iff ℤ).mpr fun I => projective_ideal_of_isPrincipalIdealRing I

/-- `w.gl.dim R_166 ≥ 2`: if it were `≤ 1`, every left ideal would be flat, every finitely
generated one finitely presented (`R_166` is left coherent), hence projective, making `R_166`
left semihereditary. -/
theorem two_le_weakGlobalDim : 2 ≤ weakGlobalDim R_166 := by
  refine DartLean.two_le_of_not_le_one fun h => R_166.not_P_71_left fun I hI => ?_
  have : Module.FinitePresentation R_166 I := P_87_left_R_166 I hI
  exact projective_of_isFlat_of_finitePresentation (isFlat_ideal_of_weakGlobalDim_le_one h I)

/-- `gl.dim R_166 ≤ 2`: `gl.dim ℤ⟨X⟩ ≤ gl.dim ℤ + 1`. -/
theorem globalDimension_le_two : globalDimension.{0} R_166 ≤ 2 :=
  FreeAlgebraGlobalDim.globalDimension_le (R := ℤ) (X := ℕ) 1
    (by exact_mod_cast globalDimension_int_le_one)

end R_166

/-- **DART's `DIM_000005` for `RING_000166`: `2`.**  Upper bound: the tensor-algebra resolution
`0 → ⊕ₓ T ⊗_ℤ M → T ⊗_ℤ M → M → 0` gives `gl.dim ℤ⟨X⟩ ≤ gl.dim ℤ + 1 = 2`
(`FreeAlgebraGlobalDim.globalDimension_le`).  Lower bound: `R_166` is left coherent but not left
semihereditary, so `w.gl.dim ≥ 2`. -/
@[dart_ring_fact]
theorem R_166_weakGlobalDim_eq : weakGlobalDim R_166 = 2 :=
  le_antisymm ((weakGlobalDim_le_globalDimension R_166).trans R_166.globalDimension_le_two)
    R_166.two_le_weakGlobalDim

/-- **DART's `DIM_000004` (left) for `RING_000166`: `2`.** -/
@[dart_ring_fact]
theorem R_166_globalDimension_eq : globalDimension.{0} R_166 = 2 :=
  le_antisymm R_166.globalDimension_le_two
    (R_166.two_le_weakGlobalDim.trans (weakGlobalDim_le_globalDimension R_166))

/-- **DART's `DIM_000004` (right) for `RING_000166`: `2`** (word reversal `R_166 ≃ R_166ᵐᵒᵖ`). -/
@[dart_ring_fact]
theorem R_166_globalDimension_op_eq : globalDimension.{0} R_166ᵐᵒᵖ = 2 := by
  rw [← globalDimension_eq_of_ringEquiv R_166.starEquiv, R_166_globalDimension_eq]

end DartLean
