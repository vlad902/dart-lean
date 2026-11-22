module

public import DartLean.RingTheorems.T_50
public import DartLean.RingTheorems.T_52
public import DartLean.Slop.RingTheorems.T_221

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000600`: *"ring is principal ideal domain on the right `<==>` ring is Bezout domain
on the right AND ring is ACC principal on the right."*

**Citation.** `CITE_000411` = `PUB_000011` (P. M. Cohn, *Free Ideal Rings and Localization in
General Rings*, Cambridge, 2006), Proposition 2.2.2, p. 111.

The rule is a consequence of DaRT's existing rules: a right PID is a domain that is a right PIR
(`T_50`), a right PIR is exactly a right Bezout ring with ACC on principal right ideals (`T_221`),
and a right Bezout domain is a right Bezout ring that is a domain (`T_52`).

**Sides.** Every chiral atom carries side `3`, so all three are `.right`. -/
@[dart_ring_theorem]
theorem T_600 : P_65.right R ↔ P_68.right R ∧ P_88.right R := by
  have h8 : P_8 Rᵐᵒᵖ ↔ P_8 R := (SymmetricRingProperty.symmetric_iff' R P_8).symm
  have h50 := T_50 (R := Rᵐᵒᵖ)
  have h221 := T_221 (R := Rᵐᵒᵖ)
  have h52 := T_52 (R := R)
  simp only [RingProperty.right_iff_left_op] at h52 ⊢
  rw [h50, h221, h52, h8]
  tauto

end DartLean
