module

public import DartLean.Slop.RingTheorems.T_100375
public import DartLean.Slop.RingTheorems.T_29
public import DartLean.Slop.RingTheorems.T_30

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000606`: *"ring is prime AND ring is finitely pseudo-Frobenius on the right `===>`
ring is Goldie on the left and right."*

**Citation.** `CITE_000715` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Corollary 3.16B, pp. 3.20–3.21.

**Proof.** A prime ring is semiprime (`T_29`) and directly irreducible (`T_30`), so `T_100375`
(right FPF ∧ semiprime ∧ directly irreducible ⟹ prime and Goldie on both sides) applies.

**Sides.** DaRT's literal codes: hypothesis on side `3`, conclusion on side `1`. -/
@[dart_ring_theorem]
theorem T_606 : P_9 R ∧ P_79.{u}.right R → P_86.left R ∧ P_86.right R := fun ⟨h9, h79⟩ =>
  (T_100375 ⟨h79, T_29 h9, T_30 h9⟩).2

end DartLean
