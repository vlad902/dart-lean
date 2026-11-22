module

public import DartLean.Slop.Modules.Semihereditary
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingTheorems.T_593

@[expose] public section

universe u

namespace DartLean

/-! # `T_100701` — semilocal ∧ semihereditary (left) ⟹ semihereditary (right)

**Citation.**  L. W. Small, *Semihereditary rings*, Bull. Amer. Math. Soc. **73** (1967) 656–658,
Theorem 3: a right semihereditary ring all of whose matrix rings `Rₙ` are orthogonally finite is
left semihereditary.  The rule is its mirror with "semilocal" supplying the hypothesis.

**Proof.**  `Mₙ(R)` is semilocal for `n > 0` (`MP_2_P_24`), a semilocal ring is orthogonally finite
(`T_593`), and `M₀(R)` is the zero ring.  Small's theorem in this repo is
`isLeftSemihereditaryRing_op_of_orthogonallyFinite` (`Semihereditary.lean`).  Orthogonal
finiteness of `R` alone does not suffice for Small's theorem (it does not pass to `M₂(R)`; see
`T_263`), which is why the matrix-stable hypothesis "semilocal" is used.
-/

variable {R : Type u} [Ring R]

/-- Every matrix ring over a semilocal ring is orthogonally finite. -/
theorem T100701.orthogonallyFinite_matrix (h24 : P_24 R) (n : ℕ) :
    OrthogonallyFinite (Matrix (Fin n) (Fin n) R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rintro ⟨g, -, hg⟩
    exact hg 0 (Subsingleton.elim _ _)
  · exact T_593 (MP_2_P_24 n hn h24)

/-- **T_100701**: semilocal ∧ left semihereditary ⟹ right semihereditary. -/
@[dart_ring_theorem]
theorem T_100701 : P_24 R ∧ P_71.left R → P_71.right R := fun ⟨h24, h71⟩ =>
  isLeftSemihereditaryRing_op_of_orthogonallyFinite h71 (T100701.orthogonallyFinite_matrix h24)

/-- Mirror of **T_100701**: semilocal ∧ right semihereditary ⟹ left semihereditary. -/
theorem T_100701_right : P_24 R ∧ P_71.right R → P_71.left R := fun ⟨h24, h71⟩ =>
  isLeftSemihereditaryRing_of_op_of_orthogonallyFinite h71
    (T100701.orthogonallyFinite_matrix h24)

/-- A semilocal ring is left semihereditary iff it is right semihereditary. -/
theorem T_100701_iff (h24 : P_24 R) : P_71.left R ↔ P_71.right R :=
  ⟨fun h => T_100701 ⟨h24, h⟩, fun h => T_100701_right ⟨h24, h⟩⟩

end DartLean
