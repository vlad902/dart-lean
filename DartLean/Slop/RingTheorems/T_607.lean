module

public import DartLean.Slop.RingTheorems.T_100182
public import DartLean.Slop.RingTheorems.T_100219
public import DartLean.Slop.RingTheorems.T_37
public import DartLean.Slop.RingTheorems.T_170

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000607`: *"ring is strongly regular AND ring is finitely pseudo-Frobenius on the left
and right `<==>` ring is strongly regular AND ring is self-injective on the left and right."*

**Citation.** `CITE_000716` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Corollary 3.9B, p. 3.13.

**Proof.** `⟹`: a strongly regular ring is von Neumann regular (`T_37`), and a regular FPF ring
is self-injective on the same side (`T_100219`).  `⟸`: a strongly regular ring is duo on both
sides (`T_170`), and a self-injective duo ring is FPF on that side (`T_100182`).

**Sides.** Every one-sided atom carries side `1`. -/
@[dart_ring_theorem]
theorem T_607 : P_12 R ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) ↔
    P_12 R ∧ (P_80.left R ∧ P_80.right R) := by
  refine and_congr_right_iff.mpr fun h12 => ?_
  have h12' : P_12 Rᵐᵒᵖ := P_12.symmetric h12
  constructor
  · rintro ⟨h79l, h79r⟩
    have h14 : P_14 R := (T_37.mp h12).2
    exact ⟨T_100219 ⟨h14, h79l⟩, T_100219 (R := Rᵐᵒᵖ) ⟨P_14.symmetric h14, h79r⟩⟩
  · rintro ⟨h80l, h80r⟩
    have h84l : P_84.left R := (RingProperty.left_iff_right_op R).2 (T_170.mp h12').1
    exact ⟨T_100182 ⟨h80l, h84l⟩, T_100182 (R := Rᵐᵒᵖ) ⟨h80r, (T_170.mp h12).1⟩⟩

end DartLean
