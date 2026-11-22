module

public import DartLean.Slop.QuasiFrobenius.SemiprimaryINDualHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101036` — semiprimary ∧ IN (R) ⟹ dual (R)

**Proof.**  This project's own argument (a search of Camillo–Nicholson–Yousif, *Ikeda–Nakayama
rings* (2000), and of Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), found only the two-sided
form: a left and right IN ring that is Kasch on one side is dual on that side, N-Y Lemma 6.37).
The work is in `SemiprimaryINDualHelpers.lean`, stated left-handedly: a semiprimary left IN ring
has `Soc(R_R) ⊆ Soc(_R R)` (`SemiprimaryINDual.soc_right_le_soc_left`), and then
`l(r(T)) = T` for every left ideal `T` (`SemiprimaryINDual.P_91_left`).  DaRT's rule is the mirror,
on `Rᵐᵒᵖ`.  Only the stated side of IN is used.

This contains the local case "local ∧ nilpotent radical ∧ IN (R) ⟹ dual (R)". -/

variable {R : Type u} [Ring R]

/-- **T_101036**: a semiprimary right IN ring is right dual. -/
@[dart_ring_theorem]
theorem T_101036 : P_20 R ∧ P_106.right R → P_91.right R := fun ⟨h20, h106⟩ => by
  have : IsSemiprimaryRing Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_20).mp h20
  exact SemiprimaryINDual.P_91_left (R := Rᵐᵒᵖ) h106

/-- The mirror of `T_101036`: a semiprimary left IN ring is left dual. -/
theorem T_101036_left : P_20 R ∧ P_106.left R → P_91.left R := fun ⟨h20, h106⟩ => by
  have : IsSemiprimaryRing R := h20
  exact SemiprimaryINDual.P_91_left h106

end DartLean
