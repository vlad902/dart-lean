module

public import DartLean.Slop.CSContinuous.QuasiContinuousIC
public import DartLean.RingProperties.P_41.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100240` — quasi-continuous + Dedekind finite ⟹ IC

**Citation** (`T_100240/CITE.yaml`): D. Khurana and T. Y. Lam, *Rings with internal
cancellation*, J. Algebra 284 (2005), Example 2.1(6), which attributes the result to
Müller–Rizvi via S. H. Mohamed and B. J. Müller, *Continuous and Discrete Modules*, LMS Lecture
Note Series 147 (1990), Theorem 2.33.  Khurana–Lam state it for *every* quasi-continuous ring,
which is false (`RING_15`, `End(V)` for an infinite-dimensional `V`, is self-injective but not
Dedekind finite); Mohamed–Müller 2.33 needs direct finiteness, which the entry keeps.

**Statement vs. entry.**  Same as the entry (right quasi-continuous ∧ Dedekind finite ⟹ IC);
`T_100240_left` is the left–right mirror, which also holds.  The module theory is in
`DartLean/Slop/CSContinuous/QuasiContinuousIC.lean` (`QuasiContIC.icMod_of_isQC`: every directly finite
quasi-continuous module has internal cancellation), proved along a streamlined version of
Mohamed–Müller's argument. -/

variable {R : Type u} [Ring R]

/-- **T_100240**, left mirror: left quasi-continuous ∧ Dedekind finite ⟹ IC. -/
theorem T_100240_left (h109 : P_109.left R) (h41 : P_41 R) : P_158 R :=
  QuasiContIC.ic_of_P_109 h109 h41

/-- **T_100240**: right quasi-continuous ∧ Dedekind finite ⟹ IC. -/
@[dart_ring_theorem]
theorem T_100240 :
    P_109.right R ∧ P_41 R → P_158 R :=
  fun ⟨h109, h41⟩ => (SymmetricRingProperty.symmetric_iff' R P_158).2
    (T_100240_left (R := Rᵐᵒᵖ) h109 ((SymmetricRingProperty.symmetric_iff' R P_41).1 h41))

end DartLean
