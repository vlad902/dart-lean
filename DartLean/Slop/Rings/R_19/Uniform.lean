module

public import DartLean.Slop.Triangular.TriangularUniform
public import DartLean.Slop.Rings.R_19.Def
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

/-! # Uniform dimension of `R_19 = [[ℤ, ℚ], [0, ℚ]]` -/

namespace DartLean

/-! ## `RING_000019 = [[ℤ, ℚ], [0, ℚ]]` has left uniform dimension `2`

The Peirce decomposition `_RR = [[ℤ, 0], [0, 0]] ⊕ [[0, ℚ], [0, ℚ]]` has uniform summands:

* `[[ℤ, 0], [0, 0]] ≅ ℤ` is uniform because `ℤ` is a commutative domain — two nonzero elements
  have the common nonzero multiple `a a'`;
* `[[0, ℚ], [0, ℚ]]` is uniform because every nonzero left ideal inside it contains a nonzero
  off-diagonal element `[[0, q], [0, 0]]` (multiply by `[[0, 0], [0, 0]]`… precisely: by
  `[[0, q₀], [0, 0]]` on the left, which turns the `(2,2)`-entry into an off-diagonal entry), and
  `ℚ` is a uniform `ℤ`-module — two nonzero rationals have a common nonzero integer multiple.

The consequence that matters is `R_19_hasFiniteUniformDimension`: it feeds Small's theorem
(`isLeftSemihereditaryRing_of_op_of_orthogonallyFinite`) in `P_71.lean`. -/

/-- Two nonzero rationals have a common nonzero integer multiple: `ℚ` is a uniform `ℤ`-module. -/
theorem rat_exists_common_zsmul (p p' : ℚ) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    ∃ c c' : ℤ, (c : ℚ) * p = (c' : ℚ) * p' ∧ (c : ℚ) * p ≠ 0 := by
  refine ⟨((p / p').den : ℤ), (p / p').num, ?_, ?_⟩
  · have h1 : (((p / p').num : ℤ) : ℚ) / (((p / p').den : ℤ) : ℚ) = p / p' := by
      push_cast
      exact Rat.num_div_den (p / p')
    have hden : (((p / p').den : ℤ) : ℚ) ≠ 0 := by simp
    rw [div_eq_div_iff hden hp'] at h1
    linarith [h1]
  · exact mul_ne_zero (by simp) hp

/-- `_RR = [[ℤ, 0], [0, 0]] ⊕ [[0, ℚ], [0, ℚ]]` is a direct sum of two uniform left ideals. -/
theorem R_19_isUniformSum_two : IsUniformSum 2 (⊤ : Submodule R_19 R_19) := by
  refine Triangular.isUniformSum_two_top (A := ℤ) (B := ℚ) (N := R_19N) ?_ ?_ ?_
  · intro a a' ha ha'
    exact ⟨a', a, mul_comm a' a, mul_ne_zero ha' ha⟩
  · intro b n hb hn
    have hb' : (b : ℚ) ≠ 0 := hb
    have hn' : (R_19N.val n) ≠ 0 := hn
    have hsmul : (MulOpposite.op b : ℚᵐᵒᵖ) • n = R_19N.of (R_19N.val n * b) := by
      change (MulOpposite.op b : ℚᵐᵒᵖ) • (R_19N.val n) = _
      rw [op_smul_eq_mul]
      rfl
    rw [hsmul]
    exact fun h => mul_ne_zero hn' hb' (R_19N.of_eq_zero_iff.mp h)
  · intro n n' hn hn'
    obtain ⟨c, c', hcc, hne⟩ :=
      rat_exists_common_zsmul (R_19N.val n) (R_19N.val n') hn hn'
    refine ⟨c, c', ?_, ?_⟩
    · have h1 : c • n = R_19N.of ((c : ℚ) * R_19N.val n) := by
        change (c • (R_19N.val n) : ℚ) = _
        rw [zsmul_eq_mul]
        rfl
      have h2 : c' • n' = R_19N.of ((c' : ℚ) * R_19N.val n') := by
        change (c' • (R_19N.val n') : ℚ) = _
        rw [zsmul_eq_mul]
        rfl
      rw [h1, h2, hcc]
    · have h1 : c • n = R_19N.of ((c : ℚ) * R_19N.val n) := by
        change (c • (R_19N.val n) : ℚ) = _
        rw [zsmul_eq_mul]
        rfl
      rw [h1]
      exact fun h => hne (R_19N.of_eq_zero_iff.mp h)

/-- **`RING_000019` has finite left uniform dimension** (namely `2`, by
`R_19_isUniformSum_two`). -/
theorem R_19_hasFiniteUniformDimension : HasFiniteUniformDimension R_19 R_19 :=
  hasFiniteUniformDimension_of_isUniformSum R_19_isUniformSum_two isEssential_top

/-! ## Right uniform dimension of `R_19 = [[ℤ, ℚ], [0, ℚ]]`

`R_R = [[ℤ, ℚ], [0, 0]] ⊕ [[0, 0], [0, ℚ]]`: the second row is the field `ℚ`, and the first row is
uniform because its off-diagonal part `ℚ` is a simple right `ℚ`-module into which every nonzero
`[[a, q], [0, 0]]` multiplies (`a · 1 ≠ 0`). -/

end DartLean
