module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_101141` — quasi-duo (L or R) ∧ quasi-continuous (L) ⟹ McCoy (L)

DaRT readable: "ring is quasi-duo on the left or right AND ring is quasi-continuous on the left
===> ring is McCoy on the left".

**Proof.**  No literature source states the rule; the ingredients are classical.
1. *Square-zero elements lie in `J(R)`.*  In a left quasi-duo ring every nilpotent lies in every
   (two-sided) maximal left ideal (Yu; Lam–Dugas, *Quasi-duo rings and stable range descent*,
   J. Pure Appl. Algebra 195 (2005), Prop. 4.3).  The same holds for right quasi-duo (Yu's
   argument on `Rᵐᵒᵖ`, and `J(Rᵐᵒᵖ) = J(R)ᵒᵖ`).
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
used from quasi-duo, which is why either side suffices; `T_101143` is the same argument with NI.
-/

variable {R : Type u} [Ring R]

/-- **T_101141** (matching `T_101141/LOG.yaml`, `4:96 ∧ 2:109 ⟹ 2:156`): *a left
quasi-continuous ring that is quasi-duo on the left or right is left McCoy.* -/
@[dart_ring_theorem]
theorem T_101141 : (P_96.left R ∨ P_96.right R) ∧ P_109.left R → P_156.left R
  | ⟨.inl h96, h109⟩ =>
    SquareFreeMcCoy.P_156_left_of_P_109_left h109 (SquareFreeMcCoy.mem_jacobson_of_P_96_left h96)
  | ⟨.inr h96, h109⟩ =>
    SquareFreeMcCoy.P_156_left_of_P_109_left h109 (SquareFreeMcCoy.mem_jacobson_of_P_96_right h96)

end DartLean
