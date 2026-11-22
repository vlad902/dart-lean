module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import MathlibPRs.PR29699.RingTheory.RegularLocalRing.GlobalDimension

@[expose] public section

universe v u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left-handed half of **T_100053**: a regular ring's global dimension (in any module universe
`v` in which `R` is small) is its classical Krull dimension. -/
theorem T_100053_left_eq [Small.{v} R] (h : P_116 R) :
    globalDimension.{v} R = ringClassicalKrullDim R := by
  obtain ⟨hcomm, hreg⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsRegularRing R := hreg
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  exact IsRegularRing.globalDimension_eq_ringKrullDim.{u, v} R

/-- **T_100053** with the free value `X` eliminated: for a regular ring, both the left and the right
global dimension equal the classical Krull dimension. -/
theorem T_100053_eq [Small.{v} R] (h : P_116 R) :
    globalDimension.{v} R = ringClassicalKrullDim R ∧
      globalDimension.{v} Rᵐᵒᵖ = ringClassicalKrullDim R := by
  have : Small.{v} Rᵐᵒᵖ := small_map (MulOpposite.opEquiv (α := R)).symm
  refine ⟨T_100053_left_eq h, ?_⟩
  rw [T_100053_left_eq (P_116.symmetric h), ringClassicalKrullDim_op]

/-- *"ring is regular AND has Krull dimension (classical) `X` `===>` has global dimension `X` on
the left AND has global dimension `X` on the right."*

Both are `WithBot ℕ∞`-valued in this repo, so `X` is transported literally with no type conversion.

**Why it is worth adding.** No DaRT rule links `PROP_000116` (regular) to `DIM_000004`. Instantiated
per value it fills 10 blank cells (both sides on `RING_000006`, `RING_000061`, `RING_000092` at
`X = 2`, on `RING_000098`, `RING_000136` at `X = $n$`); on every one of DaRT's regular rings where
both dimensions are recorded they agree.

**Citation.** Lam, *Lectures on Modules and Rings* (GTM 189), Theorem (5.94), pp. 199–200 — DaRT's
own `PUB_000001`: for a commutative Noetherian ring whose localizations at primes are regular local
(exactly DaRT's `PROP_000116`), *"we have gl. dim R = dim R"*, proved as
`sup_𝔪 gl.dim R_𝔪 = sup_𝔪 dim R_𝔪` from Serre–Auslander–Buchsbaum (5.84), with no finiteness
assumption (Lam's (5.96) is Nagata's infinite-dimensional example, our `RING_000100`). In Lean the whole content is
`IsRegularRing.globalDimension_eq_ringKrullDim` (mathlib PR #29699, on top of PR #29534), which
already covers the zero ring and the infinite-dimensional case (`RING_000100`, `X = ∞`).

**Strengthening.** The zero ring has both dimensions `⊥`. The proposal is an implication for each value `X`; since `X` is free, it is
equivalent to the two equations below, which also give the converse (both global dimensions `X`
⟹ Krull dimension `X`). The right one is stated with the Krull dimension of `Rᵐᵒᵖ`, the same
value (`ringClassicalKrullDim_op`), so that each equation stays on one side.
`LOG.yaml` nevertheless keeps `variety: 0` — the reverse direction would, via the engine's
`logic_to_rulelist`, also re-derive regularity from dimension values, which is false. -/
@[dart_ring_theorem]
theorem T_100053 : P_116 R →
    globalDimension.{u} R = ringClassicalKrullDim R ∧
      globalDimension.{u} Rᵐᵒᵖ = ringClassicalKrullDim Rᵐᵒᵖ := fun h => by
  rw [ringClassicalKrullDim_op]
  exact T_100053_eq.{u} h

end DartLean
