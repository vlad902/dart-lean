module

public import DartLean.Slop.RingTheorems.T_100936.PIRUniformSymmetric
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100936` — PIR (L) ∧ uniform (R) ⟹ symmetric ∧ uniform (L)

**Proof.**  This project's own elementary argument; DaRT's publications and A. V. Jategaonkar,
*Left Principal Ideal Rings*, LNM 123 (1970) were searched and state no such rule.  The engine is
`DartLean/Slop/RingTheorems/T_100936/PIRUniformSymmetric.lean`.  Let `R` be a left PIR with `R_R` uniform.
1. The left zero-divisors `Z = {c | ∃ b ≠ 0, c b = 0}` form a two-sided ideal (right
   uniformity), which is completely prime and nilpotent: with `Z = R z`, `z b = 0`, the
   two-sided chain `r(z^k)` stabilises (left Noetherian), and `z^k R ∩ b R ≠ 0` then forces
   `z^k = 0`.
2. If `Z = 0`, `R` is a left Noetherian domain: symmetric, and left Ore (Goldie), i.e. left
   uniform.
3. If `Z ≠ 0`, every element outside `Z` is a unit (`PIRUniform.isUnit_of_notMem`, from T_100924),
   `Z = R a₀`, every `x ≠ 0` is `u a₀^i` with `u` a unit, and `a₀` normalises the units.  So
   `a b c` and `a c b` are both a unit times `a₀^{i+j+l}`; and every nonzero left ideal contains
   `a₀^m ≠ 0`, the top power.

This avoids Jategaonkar's structure theory (LNM 123, Thm 4.1, Thm 7.1, Prop. 7.4, Lemma 7.6)
which is thus avoided.  It also shows `R` is NI (`Z` is the set of nilpotents).
-/

variable {R : Type u} [Ring R]

/-- **T_100936** (matching `T_100936/LOG.yaml`, `2:66 ∧ 3:105 ⟹ 0:36 ∧ 2:105`):
*a left principal ideal ring that is right uniform is symmetric and left uniform.* -/
@[dart_ring_theorem]
theorem T_100936 : P_66.left R ∧ P_105.right R → P_36 R ∧ P_105.left R := by
  rintro ⟨h66, h105⟩
  have : IsPrincipalIdealRing R := h66
  have : Nontrivial Rᵐᵒᵖ := h105.1
  have : Nontrivial R := (MulOpposite.opEquiv : R ≃ Rᵐᵒᵖ).nontrivial
  exact PIRUniformSymmetric.P_36_and_P_105_left
    (PIRUniformSymmetric.rightUniform_of_P_105_right h105)

/-- Mirror of **T_100936** (`3:66 ∧ 2:105 ⟹ 0:36 ∧ 3:105`), applied to `Rᵐᵒᵖ`. -/
theorem T_100936_right : P_66.right R ∧ P_105.left R → P_36 R ∧ P_105.right R := by
  rintro ⟨h66, h105⟩
  obtain ⟨h36, h105'⟩ := T_100936 (R := Rᵐᵒᵖ)
    ⟨h66, (RingProperty.left_iff_right_op R).mp h105⟩
  exact ⟨(P_36.symmetric_iff R).mpr h36, h105'⟩

end DartLean
