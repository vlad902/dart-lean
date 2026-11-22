module

public meta import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Simp.RegisterCommand

@[expose] public section

/-! # Simp set for the coproduct computations of `RING_000171`

`r171cop` collects the rewriting rules used to compute in a ring with compatible copies of
`M₃(k)²` and `M₂(k)` (`DartLean/Slop/Rings/R_171/Coproduct.lean`). -/

/-- Simp set for `R_171.Cop` computations. -/
register_simp_attr r171cop
