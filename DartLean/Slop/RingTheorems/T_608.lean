module

public import DartLean.Slop.RingTheorems.T_100105
public import DartLean.RingTheorems.T_161

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000608`: *"ring is primitive on the right AND ring is finitely pseudo-Frobenius on
the right `===>` ring is semisimple."*

**Citation.** `CITE_000717` = `PUB_000027` (C. Faith and S. Page, *FPF Ring Theory: Faithful
Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge, 1984), Proposition 2.8, p. 2.9.

**Proof.** `T_100105` gives simple Artinian, which is semisimple (`T_161`).

**Sides.** Both hypotheses carry side `3`. -/
@[dart_ring_theorem]
theorem T_608 : P_74.right R ∧ P_79.{u}.right R → P_5 R := fun ⟨h74, h79⟩ =>
  T_161 (T_100105 ⟨h79, h74⟩)

end DartLean
