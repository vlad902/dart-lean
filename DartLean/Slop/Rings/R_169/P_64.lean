module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Polynomial.MvPolynomialNotNoetherian
public import DartLean.Slop.Rings.R_169.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000169` surjects onto `ℚ[x₀, x₁, …]`

DART's stated reason is *"if it were, all of its matrix rings would be Goldie (and `M₂(R)` is
not)"* — which needs the whole point of Kerr's construction.  There is a much cheaper witness:
**`R_169` surjects onto a polynomial ring in countably many variables.**

Specialise Kerr's map `f : T → D`, `aᵢ ↦ u xᵢ`, `bᵢ ↦ xᵢ`, `cᵢ ↦ yᵢ`, `dᵢ ↦ u yᵢ`, by setting
`u = 0` and `yᵢ = 0` in `D`.  The composite `ψ : T → ℚ[x₀, x₁, …]` kills the *whole* of
`P = ker f` (it factors through `f`), hence kills Kerr's ideal `I ⊆ P` (`I_169_le_Pker_169`), so
it descends to `Φ : R_169 → ℚ[x₀, x₁, …]`.  It is surjective because `bᵢ ↦ xᵢ` — indeed
`X i ↦ X (.b i)` is an explicit section.  A polynomial ring in infinitely many variables is not
Noetherian (`not_isNoetherianRing_mvPolynomial_nat`), and Noetherianity passes to quotients, so
`R_169` is not Noetherian either. -/

/-- The specialisation `u ↦ 0`, `xᵢ ↦ Xᵢ`, `yᵢ ↦ 0` of `D = ℚ[u, x, y]`. -/
noncomputable def spec_169 : VarD169 → MvPolynomial ℕ ℚ
  | .x i => X i
  | .y _ => 0
  | .u => 0

/-- `ψ = (u ↦ 0, y ↦ 0) ∘ f : T → ℚ[x₀, x₁, …]`. -/
noncomputable def ψ_169 : T169sub →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  (MvPolynomial.aeval spec_169).comp f_169

@[simp] theorem ψ_169_b (i : ℕ) : ψ_169 (X (.b i)) = X i := by
  simp [ψ_169, spec_169]

/-- `Φ : R_169 ↠ ℚ[x₀, x₁, …]`. -/
noncomputable def Φ_169 : R_169 →+* MvPolynomial ℕ ℚ :=
  Ideal.Quotient.lift I_169 (ψ_169 : T169sub →+* MvPolynomial ℕ ℚ)
    (fun p hp => by
      have h0 : (f_169 : T169sub →+* D_169) p = 0 := by
        have := I_169_le_Pker_169 hp
        rwa [Pker_169, RingHom.mem_ker] at this
      change (MvPolynomial.aeval spec_169) (f_169 p) = 0
      rw [show f_169 p = (0 : D_169) from h0, map_zero])

@[simp] theorem Φ_169_π (p : T169sub) : Φ_169 (π_169 p) = ψ_169 p := rfl

/-- The explicit section `Xᵢ ↦ π(bᵢ)`. -/
noncomputable def sec_169 : MvPolynomial ℕ ℚ →ₐ[ℚ] T169sub :=
  MvPolynomial.aeval (fun i => X (VarT169.b i))

theorem Φ_169_surjective : Function.Surjective Φ_169 := by
  intro q
  refine ⟨π_169 (sec_169 q), ?_⟩
  rw [Φ_169_π]
  induction q using MvPolynomial.induction_on with
  | C a => simp [sec_169, ψ_169]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [sec_169] at hp ⊢
      simp only [map_mul, aeval_X, ψ_169, AlgHom.coe_comp, Function.comp_apply, f_169_b]
      simp only [spec_169]
      rw [show (aeval spec_169) (f_169 ((aeval fun i => X (VarT169.b i)) p)) = p from hp]

/-- **`RING_000169` is not Noetherian** (`PROP_000064` LACKS). -/
@[dart_ring_property]
theorem not_P_64_left_R_169 : ¬ P_64.left R_169 := by
  intro h
  have : IsNoetherianRing R_169 := h
  exact not_isNoetherianRing_mvPolynomial_nat
    (isNoetherianRing_of_surjective R_169 (MvPolynomial ℕ ℚ) Φ_169 Φ_169_surjective)

end DartLean
