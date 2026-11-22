module

public import DartLean.Slop.Polynomial.MvPolynomialLowDegree
public import DartLean.Slop.Rings.R_214.Def

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000214`: `𝔪`-adic separation, the engine of ACC on principal ideals (`PROP_000088`)

DaRT records `has_on_left = true` with citation `CITE_000694` — William J. Heinzer and David C.
Lantz, *ACCP in polynomial rings: a counterexample*, Proc. Amer. Math. Soc. **121** (1994),
975–977 — and `has_on_right = true` "by symmetry".  This is the positive half of that paper's
example: `R = R_214` has ACCP while `R[x] = R_215` does not (`not_P_88_left_R_215`).

Heinzer–Lantz argue with the grading of `S = K[X₁, X₂, …]/({Xₙ(Xₙ₋₁ − Xₙ) : n ≥ 2})`, which is
graded because the defining ideal is homogeneous (its generators are homogeneous of total degree
`2`).  They use it twice:

* elements of `S` outside `𝔪 = (x₁, x₂, …)` are nonzerodivisors and do not change the order of
  what they multiply — here this is `mem_pow_ker_of_mul_mem` (`DartLean/Slop/Divisibility/ACCPOrder.lean`), which is
  not needed at all in the end because Mathlib's `IsLocalization.AtPrime.under_maximalIdeal_pow`
  already says `𝔪ᵏ` is saturated in the localization at the *maximal* ideal `𝔪`;
* the order is finite on nonzero elements, i.e. `⋂ₖ 𝔪ᵏ = 0`, which is `R_214.sep_base` below and
  is exactly `⋂ₖ (Jᵏ + I) = I` for the homogeneous `I = I_214`
  (`mem_of_forall_mem_sup_span_X_pow`, `DartLean/Slop/Polynomial/MvPolynomialLowDegree.lean`).

Given those, ACCP is formal: in a local ring a strict inclusion `(a) ⊊ (b)` writes `a = b·c` with
`c` a non-unit, hence `c ∈ 𝔪`, so the `𝔪`-adic order of the generator strictly drops
(`wellFoundedGT_isPrincipal_of_isLocal`).  Heinzer–Lantz phrase the same computation as
`ord(f₁) > ord(f₂)`.
-/

namespace R_214

variable (prm : R_214.Param.{u})

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The defining ideal of `RING_000214` is homogeneous: each generator `X_{n+1}(Xₙ − X_{n+1})` is
homogeneous of total degree `2`. -/
theorem I_214_isHomogeneous :
    (I_214 prm).IsHomogeneous (homogeneousSubmodule ℕ+ prm.K) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨2, ?_⟩
  have h1 : (X (n + 1) : R_214Poly prm).IsHomogeneous 1 := isHomogeneous_X _ _
  have h2 : ((X n - X (n + 1) : R_214Poly prm)).IsHomogeneous 1 :=
    (homogeneousSubmodule ℕ+ prm.K 1).sub_mem (isHomogeneous_X _ _) (isHomogeneous_X _ _)
  simpa using h1.mul h2

/-- `𝔪 = (x₁, x₂, …)` is the image of the irrelevant ideal of `K[X₁, X₂, …]`. -/
theorem m_214_eq_map :
    m_214 prm = Ideal.map (π_214 prm) (Ideal.span (Set.range (X : ℕ+ → R_214Poly prm))) := by
  rw [m_214, Ideal.map_span, ← Set.range_comp]
  rfl

/-- **Separation of the `𝔪`-adic filtration on `S = R_214Base`**: `⋂ₙ 𝔪ⁿ = 0`.  Equivalently
`⋂ₙ (Jⁿ + I) = I` upstairs, which holds because `I` is homogeneous. -/
theorem sep_base (f : R_214Base prm) (h : ∀ n : ℕ, f ∈ (m_214 prm) ^ n) : f = 0 := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm f
  refine (Ideal.Quotient.eq_zero_iff_mem).mpr
    (mem_of_forall_mem_sup_span_X_pow (I_214_isHomogeneous prm) ?_)
  intro n
  have hmem := h n
  rw [m_214_eq_map, ← Ideal.map_pow] at hmem
  obtain ⟨G, hG, hGF⟩ := (Ideal.mem_map_iff_of_surjective _ (π_214_surjective prm)).mp hmem
  refine Submodule.mem_sup.mpr ⟨G, hG, F - G, ?_, by ring⟩
  refine (Ideal.Quotient.eq_zero_iff_mem).mp ?_
  change π_214 prm (F - G) = 0
  rw [map_sub, hGF, sub_self]

/-- **Separation downstairs**: `⋂ₙ (𝔪 R_214)ⁿ = 0`.  `𝔪` is maximal, so its powers are already
saturated with respect to `𝔪`'s complement (`IsLocalization.AtPrime.under_maximalIdeal_pow`). -/
theorem sep_loc (x : R_214 prm) (h : ∀ n : ℕ, x ∈ (IsLocalRing.maximalIdeal (R_214 prm)) ^ n) :
    x = 0 := by
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl x
  have hf : f = 0 := by
    refine sep_base prm f fun n => ?_
    have hmemn : algebraMap (R_214Base prm) (R_214 prm) f
        ∈ (IsLocalRing.maximalIdeal (R_214 prm)) ^ n := by
      rw [← IsLocalization.mk'_spec (R_214 prm) f s]
      exact Ideal.mul_mem_right _ _ (h n)
    have := IsLocalization.AtPrime.under_maximalIdeal_pow (p := m_214 prm) (R_214 prm) n
    exact this ▸ hmemn
  rw [hf]
  simp

end R_214

end DartLean
