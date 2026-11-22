module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_101141` — quasi-continuous (L) ∧ quasi-duo (L) ⟹ McCoy (L)

**Proof.**  No literature source states the rule; the ingredients are classical.
1. *Square-zero elements lie in `J(R)`.*  In a left quasi-duo ring every nilpotent lies in every
   (two-sided) maximal left ideal (Yu; Lam–Dugas, *Quasi-duo rings and stable range descent*,
   J. Pure Appl. Algebra 195 (2005), Prop. 4.3).
2. *`sqFree_top_of_isQC`: `_R R` is square free.*  Given left ideals `U ≅ V` with `U ∩ V = 0`,
   quasi-continuity gives complementary summands `X ⊇ U`, `T ⊇ V` (Mohamed–Müller, *Continuous and
   Discrete Modules*, Thm 2.8) that are relatively injective (ibid. Prop. 2.10).  Extending `θ` and
   `θ⁻¹` gives `u ∈ e R (1 - e)`, `w` with `x = x u w` on `U`; `u² = 0` so `u w ∈ J` and `x = 0`.
3. *`P_156_left_of_sqFree`: square free ⟹ left McCoy.*  With `E = E(_R R)`, `End(E)` is left
   quasi-duo (its quotient by the endomorphisms with essential kernel is strongly regular,
   Mohamed–Müller Lemma 3.4 / Lam 13.1).  If `f g = 0` and the coefficients `b_t` of `g` had no
   common nonzero left annihilator, the extensions `β_t` of `y ↦ y b_t` would satisfy
   `∑ γ_t β_t = 1`, while `∑ β_t X^t` kills `f ∈ E[X]`, which (Toeplitz lemma over a quasi-duo ring)
   puts every `β_t` in one maximal left ideal.
See `DartLean/Slop/Annihilators/SquareFreeMcCoy.lean`.  Only "square-zero elements lie in `J`" is
used from quasi-duo; `T_101142` and `T_101143` are the same argument with right quasi-duo and NI.
-/

variable {R : Type u} [Ring R]

/-- **T_101141** (matching `T_101141/LOG.yaml`, `2:109 ∧ 2:96 ⟹ 2:156`): *a left quasi-continuous,
left quasi-duo ring is left McCoy.* -/
@[dart_ring_theorem]
theorem T_101141 : P_109.left R ∧ P_96.left R → P_156.left R := fun ⟨h109, h96⟩ =>
  SquareFreeMcCoy.P_156_left_of_P_109_left h109 (SquareFreeMcCoy.mem_jacobson_of_P_96_left h96)

/-- Mirror of **T_101141** (`3:109 ∧ 3:96 ⟹ 3:156`), applied to `Rᵐᵒᵖ`. -/
theorem T_101141_right : P_109.right R ∧ P_96.right R → P_156.right R := fun h =>
  T_101141 (R := Rᵐᵒᵖ) h

end DartLean
