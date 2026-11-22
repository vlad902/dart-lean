module

public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.QuasiFrobenius.OsofskyPF
public import DartLean.Slop.Injectivity.FaithMixed

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000211`: *Noetherian* (`P_64`, **on the left or right**) **and** *cogenerator ring*
(`P_102`, **on the left and right**) `===>` *quasi-Frobenius* (`P_19`).

`P_19` is `IsNoetherianRing R ∧ Module.Injective R R`.

**The self-injectivity conjunct is Osofsky's theorem** (a cogenerator ring is self-injective),
which is available here as `injective_of_p102_of_p81_right` (`DartLean/Slop/QuasiFrobenius/OsofskyPF.lean`, the
Azumaya–Kato–Osofsky–Utumi implication (5) `⟹` (3) of Nicholson–Yousif, *Quasi-Frobenius Rings*,
Theorem 1.56): a **left cogenerator, right Kasch** ring is left self-injective.  DART's
side-code-`1` hypothesis supplies the cogenerator condition on *both* sides, and the right Kasch
condition is the mirror of `p81_left_of_p102` (`LOG_000202`: a cogenerator ring is Kasch) applied
to `Rᵐᵒᵖ`.  So both inputs are present.

**Sidedness .** `LOG_000211.yaml` reads
`hyps = ring_deduced("has",4,64) AND ring_deduced("has",1,102)`,
`concs = ring_deduced("has",0,19)`. Side code `4` is "left **or** right", side code `1` is "left
**and** right". The `P_64` disjunction must not be collapsed to `.left`, since assuming `P_64.left` is
**stronger** than assuming the disjunction.  `P_64.left R` is
`IsNoetherianRing R`, i.e. the *left* condition, so the left branch discharges `P_19`'s Noetherian
conjunct immediately. The right branch supplies only
`IsNoetherianRing Rᵐᵒᵖ`, which does **not** give `IsNoetherianRing R` on its own — recovering it
is part of the theorem, and is Faith's mixed-handed theorem (Lam, *Lectures on Modules and
Rings*, (15.1), (2) `⟹` (1)): once self-injectivity is in hand, a *right* Noetherian, *left*
self-injective ring is left Artinian by the double-annihilator argument, hence left Noetherian by
Hopkins–Levitzki (`isNoetherianRing_of_isNoetherianRing_op_of_injective`,
`DartLean/Slop/Injectivity/FaithMixed.lean`).

**Universe note.** `P_102`'s module quantifier is pinned to `R`'s own universe (`P_102.{u}`),
which is the weakest reading of the hypothesis and the one `P_102`'s own docstring justifies; it
is also what `injective_of_p102_of_p81_right` consumes. -/
@[dart_ring_theorem]
theorem T_211 : (P_64.left R ∨ P_64.right R) ∧ (P_102.{u}.left R ∧ P_102.{u}.right R) →
    P_19 R := by
  rintro ⟨hnoeth, ⟨hcogL, hcogR⟩⟩
  -- A right cogenerator ring is right Kasch (`LOG_000202` over `Rᵐᵒᵖ`) …
  have hkR : P_81.right R := p81_left_of_p102 (R := Rᵐᵒᵖ) hcogR
  -- … and left cogenerator + right Kasch is left self-injective (Osofsky).
  have hinj : Module.Injective R R := injective_of_p102_of_p81_right hcogL hkR
  refine ⟨?_, hinj⟩
  rcases hnoeth with hL | hR
  · -- Left branch: `P_64.left R` *is* `IsNoetherianRing R`.
    exact hL
  · -- Right branch: `IsNoetherianRing Rᵐᵒᵖ` plus left self-injectivity, via Faith (15.1).
    exact isNoetherianRing_of_isNoetherianRing_op_of_injective hR hinj

end DartLean
