module

public import DartLean.Slop.Injectivity.InjectivityRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100430` — a right serial Abelian ring is right Ikeda–Nakayama

**Citation:** none (no published source identified; own proof).

**Generalization.**  The entry is *right serial ∧ (left or right) duo ⟹ right IN*.  The proof
only uses that the serial idempotents are central, so the theorem `T_100430` (and `LOG.yaml`)
assume *Abelian* (`P_40`, all idempotents central) instead of duo; one-sided duo rings are Abelian
(`InjectivityRules.P_40_of_duo`), and the entry's form is `T_100430_duo`.  The Abelian row is new relative to
DaRT's rules, with no ring-table clash.

Proof (`InjectivityRules.P_106_left_of_serial_abelian`, left-handed): the serial idempotents `xₗ`
(`∑ xₗ = 1`, submodules of `R xₗ` a chain) are central, so `B xₗ ⊆ B ⊓ R xₗ`, and comparing
`B ⊓ R xₗ` with `C ⊓ R xₗ` puts `xₗ a` in `r(B)` or `r(C)`.  Semiperfectness and locality of the
factors are not needed. -/

variable {R : Type u} [Ring R]

/-- **T_100430, generalized**: right serial ∧ Abelian ⟹ right Ikeda–Nakayama. -/
@[dart_ring_theorem]
theorem T_100430 :
    P_77.right R ∧ P_40 R → P_106.right R :=
  fun ⟨hc0, hc1⟩ => (show P_77.right R → P_40 R → P_106.right R from fun h77 h40 =>
  InjectivityRules.P_106_left_of_serial_abelian (R := Rᵐᵒᵖ) h77 (P_40.symmetric h40)) hc0 hc1

/-- **T_100430 as entered**: right serial ∧ (left or right) duo ⟹ right Ikeda–Nakayama. -/
theorem T_100430_duo : P_77.right R → P_84.left R ∨ P_84.right R → P_106.right R :=
  fun h77 hduo => T_100430 ⟨h77, (InjectivityRules.P_40_of_duo hduo)⟩

end DartLean
