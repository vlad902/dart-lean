module

public import DartLean.Slop.Duo.LamDugasQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100280` — right Kasch semicommutative ⟹ right quasi-duo

**Citation** (`T_100280/CITE.yaml`): T. Y. Lam and A. S. Dugas, *Quasi-duo rings and stable range
descent*, J. Pure Appl. Algebra 195 (2005), Proposition 4.11.

Proof (left-handed, `LDQD.P_96_left_of_P_81_left_of_P_32`): Kasch embeds `R ⧸ M` in `R`, so
`M = l(a)` for the image `a` of `1`; semicommutativity makes `l(a)` two-sided.  No strengthening;
mirror proved. -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_100280** (left). -/
theorem T_100280_mirror (h : P_81.left R ∧ P_32 R) : P_96.left R :=
  LDQD.P_96_left_of_P_81_left_of_P_32 h.1 h.2

/-- **T_100280**: right Kasch ∧ semicommutative ⟹ right quasi-duo. -/
@[dart_ring_theorem]
theorem T_100280 (h : P_81.right R ∧ P_32 R) : P_96.right R :=
  T_100280_mirror (R := Rᵐᵒᵖ) ⟨h.1, P_32.symmetric h.2⟩

end DartLean
