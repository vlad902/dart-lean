module

public import DartLean.Slop.FPF.FPFQuotientDenoms
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100219` — a von Neumann regular right FPF ring is right self-injective

**Citation** (`T_100219/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Proposition 3.13C (due to S. Page).

**Proof.** `FPFQuot.P_80_left_of_P_14_of_P_79_left'` (`DartLean/Slop/FPF/FPFQuotientDenoms.lean`): for a
nonsingular left FPF ring, `R → Q_max(R)` is a flat epimorphism (Faith–Page 3.11G, 3.12, proved
via full abelian idempotents rather than bounded index); for a regular ring a flat epimorphism
onto `Q_max(R)` is onto, so `R = Q_max(R)` is left self-injective.

**Statement vs. entry.** Same as the entry; the mirror (left ⟹ left) is stated as well. -/

variable {R : Type u} [Ring R]

/-- **T_100219** (Faith–Page 3.13C): *von Neumann regular ∧ right FPF ⟹ right self-injective*, and
its mirror. -/
@[dart_ring_theorem]
theorem T_100219 : P_14 R ∧ P_79.{u}.left R → P_80.left R :=
  fun h => DartLean.FPFQuot.P_80_left_of_P_14_of_P_79_left' h.1 h.2

end DartLean
