module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_44.MatrixUnits

@[expose] public section

open Polynomial

namespace DartLean

/-- `RING_000044` is **not Armendariz** (`PROP_000155`, `has_on_left = has_on_right = false`).

This is DART's own recorded witness, *"Use `f(x) = e₁₂x + e₁₃`, `g(x) = e₃₄x − e₂₄` of `A[x]`"*,
transcribed to the `0`-based matrix units of `Def.lean` (`e₁₂ ↦ E₀₁`, `e₁₃ ↦ E₀₂`, `e₃₄ ↦ E₂₃`,
`e₂₄ ↦ E₁₃`), all of which lie in `S ⊆ R_44`.  With

  `f = E₀₂ + E₀₁·x`,  `g = -E₁₃ + E₂₃·x`

the three coefficients of `f g` vanish:

* `x⁰`: `E₀₂ (-E₁₃) = 0` (column `2` ≠ row `1`);
* `x¹`: `E₀₂ E₂₃ + E₀₁ (-E₁₃) = E₀₃ - E₀₃ = 0`;
* `x²`: `E₀₁ E₂₃ = 0` (column `1` ≠ row `2`),

so `f g = 0` in `R_44[x]`; yet `f.coeff 0 * g.coeff 1 = E₀₂ E₂₃ = E₀₃ ≠ 0`. -/
@[dart_ring_property]
theorem not_P_155_R_44 : ¬ P_155 R_44 := by
  dsimp [P_155]
  intro h
  set a₀ : R_44 := R_44.E 0 2 with ha₀
  set a₁ : R_44 := R_44.E 0 1 with ha₁
  set b₀ : R_44 := -R_44.E 1 3 with hb₀
  set b₁ : R_44 := R_44.E 2 3 with hb₁
  -- the three coefficient identities
  have h00 : a₀ * b₀ = 0 := by
    rw [ha₀, hb₀, mul_neg, R_44.E_mul_E_of_ne (by omega) (by omega) (by omega), neg_zero]
  have h11 : a₁ * b₁ = 0 := by
    rw [ha₁, hb₁, R_44.E_mul_E_of_ne (by omega) (by omega) (by omega)]
  have h01 : a₀ * b₁ + a₁ * b₀ = 0 := by
    rw [ha₀, ha₁, hb₀, hb₁, mul_neg,
      R_44.E_mul_E (i := 0) (j := 2) (l := 3) (by omega) (by omega),
      R_44.E_mul_E (i := 0) (j := 1) (l := 3) (by omega) (by omega), add_neg_cancel]
  -- the product of the two witnesses is zero
  have expand : (monomial 0 a₀ + monomial 1 a₁) * (monomial 0 b₀ + monomial 1 b₁)
      = monomial 0 (a₀ * b₀) + monomial 1 (a₀ * b₁ + a₁ * b₀) + monomial 2 (a₁ * b₁) := by
    rw [add_mul, mul_add, mul_add, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, monomial_mul_monomial, (monomial 1).map_add]
    norm_num
    abel
  have hfg : (monomial 0 a₀ + monomial 1 a₁) * (monomial 0 b₀ + monomial 1 b₁) = 0 := by
    rw [expand, h00, h11, h01]
    simp
  have key := h _ _ hfg 0 1
  rw [coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial] at key
  norm_num at key
  rw [ha₀, hb₁, R_44.E_mul_E (i := 0) (j := 2) (l := 3) (by omega) (by omega)] at key
  exact R_44.E_ne_zero (i := 0) (j := 3) (by omega) key

end DartLean
