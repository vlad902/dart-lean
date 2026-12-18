module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingTheorems.T_100942
public import DartLean.Slop.RingTheorems.T_102220.Blocks
public import DartLean.Slop.RingTheorems.T_387
public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.Socle.MarkovMaxPI

@[expose] public section

universe u

namespace DartLean

/-! # `T_102101` — left Johns rings are left max

**Citation.** W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in
Mathematics **158**, Cambridge University Press, 2003, Lemma 8.7 (1), (6), pp. 205–206, mirrored
to left Johns rings: a left Noetherian left dual ring has nilpotent Jacobson radical and its
Jacobson quotient is a left V ring.  The quotient step is also Faith–Menal, *A counter example to
a conjecture of Johns*, Proc. Amer. Math. Soc. **116** (1992), Theorem 2.3.

A left Johns ring is a left Noetherian left dual ring (`P_91.left` plus `P_64.left`, equivalently
`P_89.left` plus `P_91.left` by `T_100942_left`).  Its Jacobson radical is nilpotent
(`isNilpotent_jacobson_of_johns`), and `R ⧸ J(R)` is a left V ring
(`T102220.radical_quotient_v`).  A left V ring is left max (`T_387`), and a nilpotent radical
lifts maximal submodules from the quotient (`P_148_left_of_quotient_of_isLeftTNilpotent`).

**Strengthening.**  The proof only uses left Noetherianity rather than ACC on left annihilators,
so we state the stronger form with `P_64.left` in place of `P_89.left`; the two are equivalent
under left duality (`T_100942_left_iff`). -/

variable {R : Type u} [Ring R]

/-- **Strengthened `T_102101`**: left Noetherian ∧ left dual ⟹ left max. -/
theorem T_102101_noetherian (h : P_64.left R ∧ P_91.left R) : P_148.left R := by
  rcases h with ⟨h64, h91⟩
  have : IsNoetherianRing R := h64
  have hd : IsLeftDualRing R := isLeftDualRing_iff.mp h91
  have hnil : IsNilpotent (Ring.jacobson R) := isNilpotent_jacobson_of_johns hd
  have hV : P_75.left (R ⧸ Ring.jacobson R) := T102220.radical_quotient_v hd
  have hmaxQ : P_148.left (R ⧸ Ring.jacobson R) := T_387 hV
  exact MarkovMaxPI.P_148_left_of_quotient_of_isLeftTNilpotent (Ring.jacobson R)
    hmaxQ (isLeftTNilpotent_of_isNilpotent hnil)

/-- **T_102101** (side codes `2 ∧ 2 ⟹ 2`): *left ACC on annihilators ∧ left dual ⟹ left max*. -/
@[dart_ring_theorem]
theorem T_102101 : P_89.left R ∧ P_91.left R → P_148.left R := by
  rintro ⟨h89, h91⟩
  have h64 : P_64.left R := T_100942_left ⟨h91, h89⟩
  exact T_102101_noetherian ⟨h64, h91⟩

/-- The right-handed mirror of `T_102101`. -/
theorem T_102101_right : P_89.right R ∧ P_91.right R → P_148.right R := by
  rintro ⟨h89, h91⟩
  have h89' : P_89.left Rᵐᵒᵖ := (RingProperty.right_iff_left_op (P := P_89) R).mp h89
  have h91' : P_91.left Rᵐᵒᵖ := (RingProperty.right_iff_left_op (P := P_91) R).mp h91
  exact (RingProperty.right_iff_left_op (P := P_148) R).mpr
    (T_102101 (R := Rᵐᵒᵖ) ⟨h89', h91'⟩)

end DartLean
