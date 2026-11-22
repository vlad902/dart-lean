module

public import DartLean.Slop.Rings.R_169.Properties
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Rings.R_169.WeakGlobalDimKernelLocalization
public import DartLean.Slop.Rings.R_169.Structure
public import DartLean.Slop.ChainConditions.UniformDimConstructions
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

/-!
# Dimensions of Kerr's ring `R_169`

Infinite weak global dimension, uniform dimension `2`, cardinality and Krull dimension.
-/

namespace DartLean

section

/-! ## Kerr's ring `R_169` has infinite weak global dimension

`F : R_169 → D = ℚ[u, xᵢ, yᵢ]` has kernel `ℚγ` (`R_169.ker_F`), and `b₀ γ = 0`, while `F(b₀) = x₀`
clears denominators: `x₀ᵏ p ∈ F(R_169)` for every `p ∈ D` (the only missing generator `u` is
`F(a₀)/x₀`).  So `R_169[b₀⁻¹] = D[x₀⁻¹]` (`R_169.isLocalization_comap`), and further
localizing `D` at the nonzero polynomials in all variables except `y₀, …, y_{n-1}` (which keeps
`x₀` inverted) gives `K[y₀, …, y_{n-1}]`, of global dimension `n`.  Weak global dimension does not
grow under localization, so `w.gl.dim R_169 ≥ n` for every `n`. -/

open MvPolynomial

namespace R_169

/-- `X ≃ Fin n ⊕ X`: the first `n` of the `yᵢ` split off, the remaining `yᵢ` shift down. -/
def splitY (n : ℕ) : VarD169 ≃ Fin n ⊕ VarD169 where
  toFun
    | .x i => .inr (.x i)
    | .u => .inr .u
    | .y i => if h : i < n then .inl ⟨i, h⟩ else .inr (.y (i - n))
  invFun
    | .inl j => .y j
    | .inr (.x i) => .x i
    | .inr .u => .u
    | .inr (.y i) => .y (i + n)
  left_inv v := by
    cases v with
    | x i => rfl
    | u => rfl
    | y i =>
      by_cases h : i < n
      · simp [h]
      · simp only [h, dite_false, VarD169.y.injEq]
        omega
  right_inv w := by
    rcases w with j | (i | i | _)
    · simp [j.isLt]
    · rfl
    · simp
    · rfl

/-- The element `b₀ ∈ R_169`, with `F b₀ = x₀`. -/
noncomputable def b0 : R_169 := π_169 (X (.b 0))

theorem F_b0 : F b0 = X (.x 0) := F_b 0

/-- `b₀ · ker F = 0`: `ker F = ℚγ` and `b₀ γ = ε(b₀) γ = 0`. -/
theorem b0_mul_of_F_eq_zero (r : R_169) (hr : F r = 0) : b0 * r = 0 := by
  obtain ⟨c, rfl⟩ := mem_span_γ.mp ((F_eq_zero_iff r).mp hr)
  rw [mul_left_comm, b0, mul_γ, ε_b, map_zero, zero_mul, mul_zero]

/-- `x₀` clears the denominators of `D` over `F(R_169)`. -/
theorem exists_F_eq (p : D_169) : ∃ (k : ℕ) (r : R_169), F b0 ^ k * p = F r := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, κ a, by simp⟩
  | add p q hp hq =>
    obtain ⟨k1, r1, h1⟩ := hp
    obtain ⟨k2, r2, h2⟩ := hq
    refine ⟨k1 + k2, b0 ^ k2 * r1 + b0 ^ k1 * r2, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]
    ring
  | mul_X p v hp =>
    obtain ⟨k, r, h⟩ := hp
    cases v with
    | x i =>
      refine ⟨k, r * π_169 (X (.b i)), ?_⟩
      rw [map_mul, ← h, F_b]; ring
    | y i =>
      refine ⟨k, r * π_169 (X (.c i)), ?_⟩
      rw [map_mul, ← h, F_c]; ring
    | u =>
      refine ⟨k + 1, r * π_169 (X (.a 0)), ?_⟩
      rw [map_mul, ← h, F_π, f_169_a, F_b0]; ring

end R_169

end

section

open MvPolynomial

/-! ## `udim R_169 = 2`

Kerr's ring `R_169 = T/I` maps onto a domain by `F : R_169 → D = ℚ[X]` with kernel the minimal
ideal `ℚγ` (`R_169.F_eq_zero_iff`), and every positive-degree element kills `γ`.  So for
`z = b₀` (`F z = x₀ ≠ 0`, `z γ = 0`) the ideals `(z)` and `ℚγ` are uniform and independent with
essential sum: `udim R_169 = 2`.  (By contrast `M₂(R_169) = R_204` is not Goldie, yet has finite
uniform dimension `4`.) -/

/-- The essential decomposition of `R_169` into two uniform ideals, `(b₀) ⊕ ℚγ`. -/
theorem R_169_exists_isUniformSum :
    ∃ E : Submodule R_169 R_169, IsUniformSum 2 E ∧ IsEssential E :=
  ⟨_, UDC.isUniformSum_two_of_comm R_169.F (g := γ_R169) (z := π_169 (X (.b 0)))
    (fun r h => (R_169.F_eq_zero_iff r).mp h)
    (DartLean.MinInjKasch.isUniformSubmodule_of_isAtom R_169.isAtom_span_γ)
    (by rw [R_169.mul_γ, R_169.ε_b, map_zero, zero_mul])
    (by rw [R_169.F_b]; exact X_ne_zero _)⟩

end

/-- **`#R_169 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since it is not Noetherian. -/
@[dart_ring_fact]
theorem R_169_card_eq : Cardinal.mk R_169 = Cardinal.aleph0 := by
  have : Countable R_169 := P_149_R_169
  have : Infinite R_169 := infinite_of_not_isNoetherianRing not_P_64_left_R_169
  exact Cardinal.mk_eq_aleph0 R_169

/-- `ρ : D → ℚ[x₀, x₁, …]`, `xᵢ ↦ xᵢ`, `yᵢ ↦ 0`, `u ↦ 1`. -/
noncomputable def rho169 : D_169 →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval fun v => match v with
    | .x i => MvPolynomial.X i
    | .y _ => 0
    | .u => 1

/-- `R_169 ↠ ℚ[x₀, x₁, …]`: Kerr's `f` followed by `ρ`; it kills `I ⊆ ker f`. -/
noncomputable def R169ToPoly : R_169 →+* MvPolynomial ℕ ℚ :=
  Ideal.Quotient.lift I_169 ((rho169.comp f_169 : T169sub →ₐ[ℚ] MvPolynomial ℕ ℚ) : _ →+* _)
    fun a ha => by
      have h : f_169 a = 0 := I_169_le_Pker_169 ha
      change rho169 (f_169 a) = 0
      rw [h, map_zero]

theorem R169ToPoly_surjective : Function.Surjective R169ToPoly := by
  intro p
  refine ⟨π_169 (MvPolynomial.rename VarT169.b p), ?_⟩
  change (rho169.comp f_169).comp (MvPolynomial.rename VarT169.b) p = p
  have : (rho169.comp f_169).comp (MvPolynomial.rename VarT169.b) = AlgHom.id ℚ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [rho169, f_169, sub_169]
  rw [this]
  rfl

/-- **`ringKrullDim R_169 = ⊤`** (`DIM_000001`): Kerr's ideal `I` lies in `P = ker f`, and
`T/P ≅ f(T)` maps onto the polynomial ring `ℚ[x₀, x₁, …]` by `u ↦ 1`, `yᵢ ↦ 0`; a polynomial ring
in infinitely many variables has infinite Krull dimension. -/
@[dart_ring_fact]
theorem R_169_krullDim_eq : ringClassicalKrullDim R_169 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine top_le_iff.mp ?_
  rw [← ringKrullDim_mvPolynomial_of_infinite (R := ℚ) (σ := ℕ)]
  exact ringKrullDim_le_of_surjective _ R169ToPoly_surjective

open R_169 in
/-- **DART's `DIM_000005` for `RING_000169`: `∞`.** -/
@[dart_ring_fact]
theorem R_169_weakGlobalDim_eq : weakGlobalDim R_169 = ⊤ :=
  R_169.weakGlobalDim_eq_top_of_kernel F b0 b0_mul_of_F_eq_zero exists_F_eq
    fun n => by
      rw [F_b0]
      exact R_169.exists_localization_mvPolynomial_fin ℚ n (splitY n) (.x 0) (.x 0)
        rfl

/-- **DART's `DIM_000004` for `RING_000169`: `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_169_globalDimension_eq : globalDimension.{0} R_169 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_169_weakGlobalDim_eq

/-- **DART's `DIM_000004` (right) for `RING_000169`: `∞`** (`R_169` is commutative). -/
@[dart_ring_fact]
theorem R_169_globalDimension_op_eq : globalDimension.{0} R_169ᵐᵒᵖ = ⊤ := by
  rw [← globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R_169), R_169_globalDimension_eq]

section
open MvPolynomial
/-- **DART's `DIM_000006` for `RING_000169`**: uniform dimension `2` (the ring is commutative, so
this is both cells). -/
@[dart_ring_fact]
theorem R_169_udim_eq : udim R_169 R_169 = 2 :=
  let h := R_169_exists_isUniformSum.choose_spec
  udim_eq_of_isUniformSum h.1 h.2
end

end DartLean
