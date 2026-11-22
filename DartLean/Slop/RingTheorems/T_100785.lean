module

public import DartLean.Slop.Divisibility.HereditaryACCPHelpers
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100785` — left hereditary ∧ finite right uniform dimension ⟹ left ACCP

**Citation.**  None; own proof, built on G. M. Bergman and
P. M. Cohn, *The centres of 2-firs and hereditary rings*, Proc. London Math. Soc. (3) 23 (1971)
83–98, Lemma 1.1, and L. W. Small, *Semihereditary rings*, Bull. Amer. Math. Soc. 73 (1967)
656–658, Theorem 1 (both reproved here).

**Proof** (`HereditaryACCP`).  Let `R a₀ ≤ R a₁ ≤ ⋯` (`aₙ = cₙ aₙ₊₁`) not stop, with projective
union `L`.  Finite right uniform dimension makes `R` orthogonally finite, so `R` is right Rickart
(Small).
1. *Mittag-Leffler.*  With a dual basis of `L`, the right ideal `Eₙ = {φ(aₙ) : φ ∈ L*}` is
   principal, `Eₙ = τₙ R`, and `Eₙ ≅ vₙ R` (`vₙ² = vₙ`, `r(τₙ) = (1 - vₙ) R`).
2. *Split surjections.*  `Eₙ₊₁ ↠ Eₙ`, `y ↦ cₙ y`, splits: `wₙ ∈ vₙ R vₙ₊₁`, `zₙ ∈ vₙ₊₁ R vₙ`,
   `wₙ zₙ = vₙ`, so `uₙ = zₙ wₙ ≤ vₙ₊₁`.
3. *Bergman–Cohn.*  If `uₙ = vₙ₊₁` for all `n ≥ N`, then `R a_N` is dense in `L`, so the dual
   basis of `L` is supported in the finite support of `a_N` and the chain stops.
4. *Counting.*  `p ↦ zₙ p wₙ` carries orthogonal nonzero idempotents below `vₙ` to ones below
   `vₙ₊₁`, and `vₙ₊₁ - uₙ` can be added whenever it is nonzero.  So `R` has `k` orthogonal
   nonzero idempotents `eᵢ` for every `k`, and the `eᵢ R` are `k` independent right ideals,
   against finite right uniform dimension.

**Tightness.**  The left-left version (`2:85`) is already derivable (Sandomierski: left hereditary
with finite left uniform dimension is left Noetherian).  Right uniform dimension cannot be
weakened to orthogonal finiteness: a left hereditary, orthogonally finite ring can lack left ACCP. -/

variable {R : Type u} [Ring R]

/-- **T_100785** (matching `T_100785/LOG.yaml`, side codes `2:70 ∧ 3:85 ⟹ 2:88`): *a left hereditary
ring with finite right uniform dimension has ACC on principal left ideals.* -/
@[dart_ring_theorem]
theorem T_100785 : P_70.left R ∧ P_85.right R → P_88.left R := fun ⟨h70, h85⟩ =>
  HereditaryACCP.p88_left_of_tower h70
    (orthogonallyFinite_of_hasFiniteUniformDimension_self h85).unop
    fun _ _ _ hT hinf => HereditaryACCP.false_of_tower_of_hasFiniteUniformDimension h85 hT hinf

/-- **T_100785, mirror** (side codes `3:70 ∧ 2:85 ⟹ 3:88`): `T_100785` at `Rᵐᵒᵖ`. -/
theorem T_100785_right : P_70.right R ∧ P_85.left R → P_88.right R := fun ⟨h70, h85⟩ =>
  T_100785 (R := Rᵐᵒᵖ) ⟨h70, RingProperty.right_op_of_left R h85⟩

end DartLean
