module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible

@[expose] public section

universe u

namespace DartLean

/-! # `T_100253` — a Noetherian prime FPF ring is hereditary on both sides

**Citation** (`T_100253/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Theorem 4.15 (4.15.1 ⟹ 4.15.2) with Theorems 4.6/4.10: a Noetherian prime FPF ring is a bounded
Dedekind prime ring, hence hereditary on both sides.

**Statement vs. source: FPF on BOTH sides.**  Faith–Page state 4.15 for a "right (left) FPF"
ring, i.e. one-sided FPF.  The one-sided statement is `T_101325`, whose proof does not follow the
printed one; see `docs/errata.md`. -/

variable {R : Type u} [Ring R]

/-- **T_100253**: *FPF (both sides) ∧ Noetherian (both sides) ∧ prime ⟹ hereditary (both sides).* -/
@[dart_ring_theorem]
theorem T_100253 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ P_64.left R ∧ P_64.right R ∧ P_9 R →
      P_70.left R ∧ P_70.right R := by
  rintro ⟨⟨hl, hr⟩, hNl, hNr, hprime⟩
  exact FPFNoetherianPrime.hereditary_of_fpf_noetherian_prime hl hr hNl hNr hprime

end DartLean
