module

public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.Injectivity.UtumiDedekindFinite
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

universe u

namespace DartLean

/-! # `T_100076` — a left and right CS ring is Dedekind-finite

**Citation** (`T_100076/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, Springer GTM 189
(1999), Theorem (6.48), p. 225 (Utumi): if both `R_R` and `_RR` are CS then `R` is
Dedekind-finite.

**Statement vs entry.**  Same as the entry (sides `1 ⟹ 0`).  One-sided CS does not suffice
(DaRT's `RING_000015` is right CS and not Dedekind-finite).  The proof is Utumi's matrix-unit
argument, `isDedekindFiniteMonoid_of_isCSRing`. -/

variable {R : Type u} [Ring R]

/-- **T_100076** (DaRT side codes `1 ⟹ 0`): *left and right CS ⟹ Dedekind-finite*. -/
@[dart_ring_theorem]
theorem T_100076 : P_110.left R ∧ P_110.right R → P_41 R := by
  rintro ⟨hl, hr⟩
  exact isDedekindFiniteMonoid_of_isCSRing (isCSRing_of_P_110 hl) (isCSRing_of_P_110 hr)

end DartLean
