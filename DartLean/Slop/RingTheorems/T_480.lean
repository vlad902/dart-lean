module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.Dimension.GlobalDimension

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000480`: *"ring is semisimple `<==>` has global dimension 0 on the left."*

Side codes: the hypothesis `ring_deduced("has",0,5)` is two-sided (`P_5` is a
`SymmetricRingProperty`), the conclusion `ring_dim_deduced("0",2,4)` is `DIM_000004` (global
dimension) on the **left**, i.e. Mathlib's `globalDimension R` (`MathlibPRs.PR29558`), which is
defined for an arbitrary — possibly noncommutative — ring.

**Added hypothesis `[Nontrivial R]`.** The zero ring is semisimple but has `gl.dim = ⊥`
(`globalDimension_eq_bot_iff`), not `0`.

**Proof.** This is exactly `globalDimension_eq_zero_iff`: `gl.dim R ≤ 0` says every left
`R`-module is projective (`globalDimension_le_zero_iff`), which is equivalent to semisimplicity
(`isSemisimpleRing_of_forall_projective` / `Module.projective_of_isSemisimpleRing`), and
`0 ≤ gl.dim R` holds for any nontrivial ring (`zero_le_globalDimension`). -/
@[dart_ring_theorem]
theorem T_480 [Nontrivial R] : P_5 R ↔ globalDimension.{u} R = 0 :=
  (globalDimension_eq_zero_iff R).symm

end DartLean
