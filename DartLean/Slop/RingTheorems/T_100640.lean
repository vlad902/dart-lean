module

public import DartLean.Slop.FPF.FPFSemiregularBiregular
public import DartLean.Slop.RingProperties.P_92.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100640` — left FPF ∧ right continuous ∧ essential right socle ⟹ stably finite

**Proof** (`DartLean/Slop/FPF/FPFSemiregularBiregular.lean`).  A right continuous ring is
semiregular (Utumi), and right continuity with an essential right socle makes
`Q = R/J(R)` regular with essential right socle; the FPF side is immaterial to
`FPFBireg.exists_add_eq_one`, which holds for left or right FPF. The cross-side step is Brauer's
transfer in the regular ring `Q`: a minimal right ideal `mQ` with `m = mam` yields the minimal left
ideal `Q(ma)` (`FPFBireg.isMinL_of_isMinR`). General form: `FPFBireg.P_42_of_P_79_of_P_92_of_P_101`.
Own proof; no literature source found. -/

variable {R : Type u} [Ring R]

/-- **T_100640** (matching `T_100640/LOG.yaml`): *left FPF ∧ right continuous ∧ essential right
socle ⟹ stably finite.* -/
@[dart_ring_theorem]
theorem T_100640 : P_79.left R ∧ P_92.right R ∧ P_101.right R → P_42 R := by
  rintro ⟨h79, h92, h101⟩
  exact FPFBireg.P_42_of_P_79_of_P_92_of_P_101 (Or.inl h79) (Or.inr ⟨h92, h101⟩)

/-- **T_100640, mirror** (side codes `3:79 ∧ 2:92 ∧ 2:101 ⟹ 0:42`). -/
theorem T_100640_mirror : P_79.right R ∧ P_92.left R ∧ P_101.left R → P_42 R := by
  rintro ⟨h79, h92, h101⟩
  exact FPFBireg.P_42_of_P_79_of_P_92_of_P_101 (Or.inr h79) (Or.inl ⟨h92, h101⟩)

end DartLean
