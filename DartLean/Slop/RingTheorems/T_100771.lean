module

public import DartLean.Slop.Socle.TopSimpleSocleHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100771` — left Kasch ∧ simple left socle ⟹ top simple

**Proof** (`TopSimpleSocle.le_jacobson_of_kasch`).  Every proper two-sided ideal `I` lies in
`J(R)`, so `R ⧸ J(R)` is simple.  Take `x ∈ I` and a maximal left ideal `M'`.  `I ⊆ M` for some
maximal `M`.  Left Kasch gives `a, a' ≠ 0` with `M a = 0 = M' a'`; `R a` and `R a'` are minimal
left ideals inside the simple socle `S`, so `R a = S = R a'` and `a' = c a`.  Then
`x a' = (x c) a = 0` because `x c ∈ I ⊆ M`, and `x ∉ M'` would give `1 = m + r x`, `a' = 0`.  So
`x ∈ M'` for every `M'`, i.e. `x ∈ J(R)`.

Both hypotheses are used on the same side.  Combined with T_100770 it also gives strongly connected
and stably finite.  Uncited: own proof; no source found.
-/

variable {R : Type u} [Ring R]

/-- **T_100771** (matching `T_100771/LOG.yaml`, side codes `2 ∧ 2 ⟹ 0`): *left Kasch ∧ simple left
socle ⟹ top simple*. -/
@[dart_ring_theorem]
theorem T_100771 : P_81.left R ∧ P_98.left R → P_29 R :=
  fun ⟨h81, h98⟩ => TopSimpleSocle.P_29_of_P_81_left_of_P_98_left h81 h98

/-- **T_100771, mirror** (side codes `3 ∧ 3 ⟹ 0`). -/
theorem T_100771_mirror : P_81.right R ∧ P_98.right R → P_29 R :=
  fun ⟨h81, h98⟩ => (P_29.symmetric_iff R).mpr
    (TopSimpleSocle.P_29_of_P_81_left_of_P_98_left (R := Rᵐᵒᵖ) h81 h98)

end DartLean
