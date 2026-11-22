module

public import DartLean.Slop.Distributive.PreValuationDistributive
public import DartLean.Slop.Rings.R_62.Def
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open TrivSqZeroExt Polynomial

namespace DartLean

/-! # `RING_000062` is Armendariz (`PROP_000155`)

Each linear functional `φ : V → ℚ` induces a ring hom `ψ_φ = TrivSqZeroExt.map φ :
T(ℚ, V) → T(ℚ, ℚ) = ℚ[ε]`, and the family `(ψ_φ)_φ` is jointly injective because functionals
separate the points of a vector space.  The dual numbers `ℚ[ε]` are a chain ring, hence
Armendariz (`P_155_of_preValuationRing`).  So `f g = 0` in `R_62[X]` gives
`ψ_φ(f_i g_j) = 0` for every `φ`, hence `f_i g_j = 0`. -/

namespace R_62

/-- The dual numbers over `ℚ` are Armendariz (a chain ring). -/
theorem P_155_dual : P_155 (TrivSqZeroExt ℚ ℚ) := by
  have : PreValuationRing (TrivSqZeroExt ℚ ℚ) :=
    preValuationRing_trivSqZeroExt
      (fun d hd y => ⟨d⁻¹ * y, by rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]⟩)
      (fun x y => by
        by_cases hx : x = 0
        · exact Or.inr ⟨0, by rw [hx, zero_smul]⟩
        · exact Or.inl ⟨y * x⁻¹, by rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]⟩)
  exact P_155_of_preValuationRing _

theorem eq_zero_of_forall_map (prm : R_62.Param.{u}) {x : TrivSqZeroExt ℚ prm.V}
    (h : ∀ φ : Module.Dual ℚ prm.V, TrivSqZeroExt.map φ x = 0) : x = 0 := by
  obtain ⟨φ₀⟩ : Nonempty (Module.Dual ℚ prm.V) := ⟨0⟩
  refine TrivSqZeroExt.ext ?_ ?_
  · simpa using congrArg TrivSqZeroExt.fst (h φ₀)
  · refine (Module.forall_dual_apply_eq_zero_iff ℚ x.snd).mp fun φ => ?_
    simpa using congrArg TrivSqZeroExt.snd (h φ)

end R_62

/-- **`RING_000062` is Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem P_155_R_62 (prm : R_62.Param.{u}) : P_155 (R_62 prm) := by
  change ∀ f g : Polynomial (TrivSqZeroExt ℚ prm.V), f * g = 0 → ∀ i j : ℕ,
    f.coeff i * g.coeff j = 0
  intro f g hfg i j
  refine R_62.eq_zero_of_forall_map prm fun φ => ?_
  let ψ : TrivSqZeroExt ℚ prm.V →+* TrivSqZeroExt ℚ ℚ := (TrivSqZeroExt.map φ).toRingHom
  have hmap : f.map ψ * g.map ψ = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have := R_62.P_155_dual _ _ hmap i j
  rw [Polynomial.coeff_map, Polynomial.coeff_map, ← map_mul] at this
  exact this

end DartLean
