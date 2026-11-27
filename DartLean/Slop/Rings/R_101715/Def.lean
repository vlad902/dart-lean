module

public import DartLean.Slop.Rings.R_101715.Union
public import DartLean.Slop.OreExtension.WeylDivisionRing

@[expose] public section

/-! # R_101715: the absorbing Weyl tower `ℚ + Σₙ A₁(Dₙ)yₙ`

`R_101715` is the generic tower `R_101715.Tower.R` (`Union.lean`) instantiated with the Weyl step
`R_101715.weylStep` (`DartLean/Slop/OreExtension/WeylDivisionRing.lean`): `D₀ = ℚ`,
`Bₙ = A₁(Dₙ) = Dₙ[yₙ][zₙ; d/dyₙ]`, `Dₙ₊₁ = Frac Bₙ`, `R₀ = ℚ`, `Rₙ₊₁ = Rₙ ⊕ Bₙyₙ`, `R = ⋃ Rₙ`.
Its opposite ring refutes H. Tsutsui, *On one-sided ideal structure of rings in which every proper
ideal is prime*, JP J. Algebra Number Theory Appl. 64 (2025) 1–10, Thms 6–8.
-/

namespace DartLean

/-- The absorbing Weyl tower `ℚ + Σₙ A₁(Dₙ)yₙ`. -/
abbrev R_101715 : Type := R_101715.Tower.R R_101715.weylStep

example : IsDomain R_101715 := inferInstance

end DartLean
