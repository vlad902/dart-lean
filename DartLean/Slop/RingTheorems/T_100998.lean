module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100998` — left FPF ∧ right semi-Artinian ⟹ finitely generated left socle

No citation: this project's own proof.

**Proof** (`FPFSocle.fg_socle_of_P_177`, in `DartLean/Slop/FPF/FPFSocleFinite.lean`). The
no-infinite-independent-family statement holds for right semi-Artinian rings
(`FPFSocle.no_infinite_indep_of_right`: the Zorn step runs in `Rᵐᵒᵖ`),
so a left FPF, right semi-Artinian ring has no infinite independent family of nonzero two-sided
ideals, and `FPFSocle.fg_socle` gives a f.g. left socle.
-/

variable {R : Type u} [Ring R]

/-- **T_100998** (side codes `2:79 ∧ 3:177 ⟹ 2:99`). -/
@[dart_ring_theorem]
theorem T_100998 : P_79.left R ∧ P_177.right R → P_99.left R :=
  fun ⟨h79, h177⟩ => FPFSocle.fg_socle_of_P_177 h79 (Or.inr h177)

/-- **T_100998, mirror** (side codes `3:79 ∧ 2:177 ⟹ 3:99`). -/
theorem T_100998_right : P_79.right R ∧ P_177.left R → P_99.right R :=
  fun ⟨h79, h177⟩ => T_100998 (R := Rᵐᵒᵖ) ⟨h79, RingProperty.right_op_of_left R h177⟩

end DartLean
