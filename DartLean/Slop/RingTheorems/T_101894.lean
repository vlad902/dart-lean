module

public import DartLean.Slop.BezoutMininjectiveHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101894` — left Bezout ∧ orthogonally finite ∧ right nonsingular ⟹ right mininjective

**Statement** (`T_101894/LOG.yaml`, side codes `3:73 ∧ 2:67 ∧ 0:39 ⟹ 3:179`).

**Proof sketch** (details in `DartLean/Slop/BezoutMininjectiveHelpers.lean`).  Let `k R` be a
minimal right ideal.  Since `R` is right nonsingular, `r(k)` is not essential, so there is `a ≠ 0`
with `a R ∩ r(k) = 0`; writing `k a z = k`, `e = a z` is an idempotent with `r(e) = r(k)`.  Hence
`e R ≅ k R` is simple and every `y` with `r(k) ⊆ r(y)` satisfies `y = y e ∈ R e`.  The key
lemma `BezoutOrthMin.exists_mul_eq_of_simple` says that in a left Bezout, orthogonally finite ring
`R e` is then a simple left ideal: a maximal good idempotent `E ∈ R e R` with `e R (1 - E) = 0`
exists by orthogonal finiteness, and left Bezout plus Dedekind finiteness (`T_151`) force
`(1 - E) R E = 0` (look at the cyclic left ideal `R (1 - E) + R x`).  As `0 ≠ k = k e ∈ R e`,
`R k = R e ∋ y`, which is right mininjectivity in Nicholson–Yousif's elementwise form
(*Quasi-Frobenius Rings*, Lemma 2.1).

No published source is known; the argument is this project's own.  The rule is one-sided; its
mirror is `T_101894_left`. -/

variable {R : Type u} [Ring R]

/-- **T_101894**: *right nonsingular ∧ left Bezout ∧ orthogonally finite ⟹ right mininjective.* -/
@[dart_ring_theorem]
theorem T_101894 : P_73.right R ∧ P_67.left R ∧ P_39 R → P_179.right R := by
  rintro ⟨h73, h67, h39⟩
  exact BezoutOrthMin.P_179_right h73 h67 h39

/-- Mirror of `T_101894`: *left nonsingular ∧ right Bezout ∧ orthogonally finite ⟹ left
mininjective.* -/
theorem T_101894_left : P_73.left R ∧ P_67.right R ∧ P_39 R → P_179.left R := by
  rintro ⟨h73, h67, h39⟩
  have h := BezoutOrthMin.P_179_right (R := Rᵐᵒᵖ) (P_73.well_defined (RingEquiv.opOp R) h73)
    h67 (P_39.symmetric h39)
  exact P_179.well_defined (RingEquiv.opOp R).symm h

end DartLean
