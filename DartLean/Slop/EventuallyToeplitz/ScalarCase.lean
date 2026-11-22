module

public import DartLean.Slop.EventuallyToeplitz.UnitCriterion
public import DartLean.Slop.EventuallyToeplitz.ScalarCaseAux2

@[expose] public section

namespace DartLean

namespace Ster2014

universe u v

/-! # Stage 7b: Šter's scalar case — `a · Iₙ` is clean in `Mₙ(S(R, F))` when `R ≅ R^{n+1}`

Stage **S7b**.  J. Šter, *The clean property is not a Morita invariant*, J. Algebra
**420** (2014) 15–38, **Theorem 6.2**, "conversely" half, pp. 34–37, from "Clearly, if
`ψ(a) ∈ F⟦X⟧`" to the end, at `a = toepS φ` (Šter's `h(a) = 0`; the reduction to that case is
the cut, done in `Assembly.lean` with stages S5/S6).

Hypotheses, compared to Šter's: `R` clean (used for `K_{n+1,1} = E + U` in `M_k(R)`), and
`R ≅ R^{n+1}` **as data** (`a`, `b`) in place of "separative with `[R_R]` of order `n` in `K₀`" +
Props. 4.4 and 6.1.  (Šter's `u = u₀^k` is only used through its block shape, which by the
block-triangular criterion exists iff `R^k ≅ R^{(n+1)k}`.)

Proof outline (`k ≥ 1` minimal with `X^k φ ∈ F⟦X⟧`, `b = shiftUp^k = toepS X^{−k}`,
`c = shiftDown^k = toepS X^k`, `ρ = eCut k`, `π = 1 − ρ = b c`):
1. `φ ∈ F⟦X⟧`: `toepS φ` is a unit (`φ₀ ≠ 0`) or `1 +` a unit, so `a Iₙ` is clean.
2. Otherwise: blocks `T₀` (upper triangular, diagonal `φ_{−k} ≠ 0`), `T₁` of `a`; `K`, `K'` from
   `exists_blockIso`; `K_n = E + U` by cleanness of `M_k(R)` (`IsClean.matrix`); `g`, `xᵢ`
   (`2k × 2k` blocks, `SterS.block`), `E₁ = [[g, 0, …], [x₂, 0, …], …]` idempotent
   (`r c = E` where `g = c r`).
3. `Y = a Iₙ − E₁`; `Q = [[b^{n−1}, ρ, bρ, …, b^{n−2}ρ], [0, c, …], …, [0, …, c]]` (the first row
   is `b^{n−1}, ρ, …` — the `ρ` in position `(1, 2)` is lost in the PDF's text layer) with explicit
   inverse `[[c^{n−1}, 0, …], [ρ, b, 0, …], [ρc, 0, b, …], …, [ρc^{n−2}, 0, …, b]]`.
   `QY` is upper triangular with diagonal `x, ca, …, ca`; `ca = toepS (X^k φ)` is a unit.
4. `x` is a unit: `isUnit_of_blockTriangular` with `m = k`, `p = (n+1)k`,
   `Υ = toepL (X^k φ)`, corner `scalarCol …` (`scalarCol_iso`), then `isUnit_of_isUnit_coe`.

Estimate 700–1100 lines.  (Agent may assume `1 ≤ n` internally; `n = 0` is trivial.)

**Formalization layout.**  Steps 2–3 are ring-generic (`ScalarAux.isCleanElem_scalar_of_data` in
`ScalarCaseAux.lean`, with shift/`emb` entry lemmas); steps 2 and 4 for `S(R, F)` are
`isCleanElem_scalar_of_order_neg` (`ScalarCaseAux2.lean`), which takes the two S4 criteria as
hypotheses; this file supplies them and handles `n = 0` and step 1.  Deviation from Šter: `Q` is
used only to reduce to `x ∈ U(S)`, and `x` is shown to be a unit by S4(ii) + S7a directly (no `v`).
-/

open SterS P53 SterT54 ScalarAux Matrix


variable {R : Type u} [Ring R] [Nontrivial R] {F : Type v} [Field F] [Algebra F R]

/-- **Šter 2014, Theorem 6.2 (scalar case), for `R ≅ R^{n+1}`**: for every `φ ∈ F((X))`, the scalar
matrix `toepS φ · Iₙ` is clean in `Mₙ(S(R, F))`. -/
theorem isCleanElem_scalar_toepS (hR : IsClean R) {n : ℕ} (a b : Fin (n + 1) → R)
    (hab : ∀ i j, a i * b j = if i = j then 1 else 0) (hba : ∑ i, b i * a i = 1)
    (φ : LaurentSeries F) :
    IsCleanElem (Matrix.scalar (Fin n) (toepS φ : ↥(sub R F))) := by
  rcases n with _ | m
  · exact ⟨0, 1, IsIdempotentElem.zero, isUnit_one, Subsingleton.elim _ _⟩
  by_cases hφ : IsPS φ
  · by_cases h0 : φ.coeff 0 = 0
    · -- `toepS φ = 1 + toepS (φ − 1)`, and `toepS (φ − 1)` is a unit
      have hPS : IsPS (φ - 1) := fun z hz => by
        rw [HahnSeries.coeff_sub, hφ z hz, coeff_one_of_ne (ne_of_lt hz), sub_zero]
      have hc0 : (φ - 1).coeff 0 ≠ 0 := by
        rw [HahnSeries.coeff_sub, h0, HahnSeries.coeff_one, ite_eq_left rfl, zero_sub]
        exact neg_ne_zero.2 one_ne_zero
      have hu := isUnit_toepS_of_isPS (A := R) hPS hc0
      refine ⟨1, Matrix.scalar (Fin (m + 1)) (toepS (φ - 1)), IsIdempotentElem.one,
        hu.map (Matrix.scalar (Fin (m + 1))), ?_⟩
      rw [toepS_sub, toepS_one, map_sub, map_one]
      abel
    · exact ⟨0, _, IsIdempotentElem.zero,
        (isUnit_toepS_of_isPS (A := R) hφ h0).map (Matrix.scalar (Fin (m + 1))),
        (zero_add _).symm⟩
  · have hne : φ ≠ 0 := fun h => hφ (by rw [h]; exact fun z _ => rfl)
    have hneg : φ.order < 0 := by
      by_contra hc
      exact hφ (isPS_of_order_nonneg (by omega))
    have hk : 0 < (-φ.order).toNat := by omega
    have hord : φ.order = -(((-φ.order).toNat : ℕ) : ℤ) := by omega
    exact isCleanElem_scalar_of_order_neg hR a b hab hba φ hk hord
      (fun hΥ hlow htail K' h1 h2 => isUnit_of_blockTriangular hΥ hlow htail K' h1 h2)
      (fun hx hψ => isUnit_of_isUnit_coe hx hψ)

end Ster2014

end DartLean
