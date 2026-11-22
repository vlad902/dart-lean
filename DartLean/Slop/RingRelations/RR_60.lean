module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Slop.Rings.R_64.Def

@[expose] public section

namespace DartLean

namespace RR_60

/-- `ℚ[x] → ℚ⟦x⟧`, `x ↦ x²`, agrees with `Polynomial.expand ℚ 2` composed with the canonical
coercion `ℚ[x] ↪ ℚ⟦x⟧`. -/
theorem aeval_X_sq_eq_coe_expand (p : Polynomial ℚ) :
    Polynomial.aeval ((PowerSeries.X : PowerSeries ℚ) ^ 2) p
      = ((Polynomial.expand ℚ 2 p : Polynomial ℚ) : PowerSeries ℚ) := by
  have h :
      (Polynomial.aeval ((PowerSeries.X : PowerSeries ℚ) ^ 2) : Polynomial ℚ →ₐ[ℚ] PowerSeries ℚ)
        = (Polynomial.coeToPowerSeries.algHom ℚ).comp (Polynomial.expand ℚ 2) := by
    apply Polynomial.algHom_ext
    simp [Polynomial.expand_X, Polynomial.coeToPowerSeries.algHom_apply]
  exact AlgHom.congr_fun h p

/-- Every power of `x²` other than `x¹` has vanishing linear coefficient, so `expand ℚ 2 p`
(viewed as a power series) always lands in `ℚ[[x², x³]]`. -/
theorem mem (p : Polynomial ℚ) :
    Polynomial.aeval ((PowerSeries.X : PowerSeries ℚ) ^ 2) p ∈ R_64 := by
  rw [mem_R_64, aeval_X_sq_eq_coe_expand, Polynomial.coeff_coe,
    Polynomial.coeff_expand (show 0 < 2 by norm_num)]
  norm_num

/-- `ℚ[x] → ℚ[[x², x³]]`, `x ↦ x²`. -/
noncomputable def emb : Polynomial ℚ →+* R_64 :=
  (Polynomial.aeval ((PowerSeries.X : PowerSeries ℚ) ^ 2) : Polynomial ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom.codRestrict
    R_64 mem

theorem emb_injective : Function.Injective emb := by
  apply RingHom.injective_codRestrict.mpr
  intro p q hpq
  have h : ((Polynomial.expand ℚ 2 p : Polynomial ℚ) : PowerSeries ℚ)
      = ((Polynomial.expand ℚ 2 q : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [← aeval_X_sq_eq_coe_expand, ← aeval_X_sq_eq_coe_expand]
    exact hpq
  exact Polynomial.expand_injective (show 0 < 2 by norm_num) (Polynomial.coe_injective ℚ h)

end RR_60

/-- `RINGRELATION_000060`: `RING_000007` (`ℚ[x]`) `SUBRING_OF` `RING_000064` (`ℚ[[x², x³]]`).
The map `x ↦ x²` (Mathlib's `Polynomial.expand ℚ 2` viewed inside `ℚ⟦x⟧`) is injective since
`expand` is injective and the coercion `ℚ[x] ↪ ℚ⟦x⟧` is injective. -/
@[dart_ring_rel]
theorem RR_60 : SubringOf R_7 R_64 :=
  ⟨RR_60.emb, RR_60.emb_injective⟩

end DartLean
