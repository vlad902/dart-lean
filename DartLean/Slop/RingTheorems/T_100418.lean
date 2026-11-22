module

public import DartLean.Slop.Injectivity.PCIStructure

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is PCI ring on the right `===>` ring is Ikeda–Nakayama on the right AND ring is
simple-injective on the left and right."*

**Citation** (`T_100418/CITE.yaml`): C. Faith, *When are proper cyclics injective?*, Pacific J.
Math. **45** (1973), no. 1, 97–112, main theorem: a right PCI ring is semisimple Artinian or a
simple right semihereditary right Ore domain (in Lean: `Damiano.thm1` and `T_100011`).

**Proof** (`DartLean/Slop/Injectivity/PCIStructure.lean`, applied at `Rᵐᵒᵖ`).  Semisimple case: the ring is
QF, hence dual on both sides (`T_80`), hence IN on both sides (`T_201`), and self-injective on
both sides, hence simple-injective (`P_107_left_of_P_80_left`).  Otherwise `R` is a right Ore
domain (`T_100011`), hence right IN (`T_55`); a domain that is not a division ring has zero socle
on both sides (`socle_eq_bot_of_isDomain_of_not_isSemisimpleRing`), hence is simple-injective on
both sides (`LOG_000575`, `P_107_left_of_socle_eq_bot`).

**Over the entry.**  Same statement.  The left IN cell is not claimed (it would need left Ore). -/
@[dart_ring_theorem]
theorem T_100418 : P_147.right R → P_106.right R ∧ (P_107.left R ∧ P_107.right R) := by
  intro h
  exact ⟨p106_left_of_isLeftPCIRing (R := Rᵐᵒᵖ) h,
    (RingProperty.left_iff_right_op (P := P_107) R).mpr (p107_right_of_isLeftPCIRing (R := Rᵐᵒᵖ) h),
    p107_left_of_isLeftPCIRing (R := Rᵐᵒᵖ) h⟩

end DartLean
