module

public import DartLean.Slop.QuasiFrobenius.ACCAnnKaschHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100954` — ACC on left annihilators ∧ right continuous ⟹ left Kasch

Stated exactly as the rule.  No literature source states it; the proof combines standard results.
Proof (`ACCAnnKasch.P_81_left_of_P_92_right`):
1. ACC on left annihilators makes `R` I-finite (an infinite orthogonal family `gₙ` gives the
   strictly increasing chain `l({gₘ | m ≥ n})`).
2. Utumi / N–Y Theorem 4.27 on `Rᵐᵒᵖ`: right continuous ∧ I-finite ⟹ semiperfect with
   `J ⊆ Z_r` (every `j ∈ J` has essential right annihilator).
3. `r(J)` is essential as a right ideal: for `a ≠ 0` pick `c = at ≠ 0` with `l(c)` maximal among
   left annihilators of nonzero elements of `aR` (ACC).  For `j ∈ J`, `r(j)` meets `cR` in some
   `cs ≠ 0`; `l(c) ⊆ l(cs)` forces equality, and `j ∈ l(cs)`, so `jc = 0`.
4. N–Y Lemma 1.48: semiperfect with `r(J)` essential as a right ideal ⟹ left Kasch (for a maximal
   left ideal `m`, take `e` idempotent with `1 - e ∈ m`, `Re ∩ m ⊆ J`, and `0 ≠ c ∈ eR` with
   `Jc = 0`; then `m = l(c)`). -/

variable {R : Type u} [Ring R]

/-- **T_100954**: ACC on left annihilators ∧ right continuous ⟹ left Kasch. -/
@[dart_ring_theorem]
theorem T_100954 : P_89.left R ∧ P_92.right R → P_81.left R := fun ⟨h89, h92⟩ =>
  ACCAnnKasch.P_81_left_of_P_92_right h89 h92

/-- Mirror of `T_100954`: ACC on right annihilators ∧ left continuous ⟹ right Kasch. -/
theorem T_100954_right : P_89.right R ∧ P_92.left R → P_81.right R := fun ⟨h89, h92⟩ =>
  T_100954 (R := Rᵐᵒᵖ) ⟨h89, (RingProperty.left_iff_right_op R).mp h92⟩

end DartLean
