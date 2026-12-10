module

public import DartLean.Slop.FPF.FPFExchangeHullRange

@[expose] public section

/-! # T_101993 — Exchange FPF rings have stable range one

The multiplier image in the injective hull quotient has bounded nilpotence index.
Its stable range follows from Yu's bounded-index argument for exchange rings.
The kernel of the multiplier representation is contained in the Jacobson radical,
so stable range one lifts to the ring.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- Left-handed formulation of T_101993. -/
theorem T_101993_left : P_47 R ∧ P_79.left R → P_27 R := by
  rintro ⟨hex, h79⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  obtain ⟨n, -, hn⟩ := FPFExchangeHull.exists_nilpotence_bound hι h79
  exact FPFExchangeHull.stableRange hι hex hn

/-- A right FPF exchange ring has stable range one. -/
@[dart_ring_theorem]
theorem T_101993 : P_47 R ∧ P_79.right R → P_27 R :=
  fun ⟨hex, h79⟩ => (P_27.symmetric_iff R).mpr (T_101993_left ⟨P_47.symmetric hex, h79⟩)

end DartLean
