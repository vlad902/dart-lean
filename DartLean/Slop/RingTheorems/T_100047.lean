module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.CommutativeAlgebra.NormalAscent

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-! # `T_100047`: `LOG_000366`'s `quasi-excellent` hypothesis weakened to `Grothendieck`
-/

/-- *"ring is local AND ring is normal AND ring is Grothendieck `===>` ring is analytically
normal."*

**What it strengthens.**  DART's `LOG_000366` reads *local ∧ normal ∧ quasi-excellent ⟹
analytically normal*.  `PROP_000135` (quasi-excellent) is, by DART's own `LOG_000356`,
`PROP_000133` (Grothendieck / G-ring) **and** `PROP_000134` (J-2), and the J-2 half is never used:
`T_366` (`DartLean/Slop/RingTheorems/T_366.lean`) already destructures only the Grothendieck
witness out of its `P_135` hypothesis and discards the `IsJ2` one.  This file is that proof with
`P_133` taken directly as the hypothesis, so that the rule is expressible in DART's vocabulary
without going through `PROP_000135`; `LOG_000366` is recovered by composing with `LOG_000356`.
Noetherianity is not an extra hypothesis: `IsGrothendieckRing` has `IsNoetherianRing` as its first
conjunct.  This is the normality analogue of `T_100044` (**T_100044**, `LOG_000365`), and a distinct
DART rule with its own citation location, not a corollary of it.

All four properties are `SymmetricRingProperty`s (side code `0` throughout), so no sidedness is
involved.

**Mathematical content.**  Unfolded, the goal is that the `m`-adic completion `R̂` of a normal
local G-ring `R` is normal.  All of it is packaged as `DartLean.isNormalRing_localCompletion`
(`DartLean/Slop/CommutativeAlgebra/NormalAscent.lean`), which consumes exactly
`hasGeometricallyRegularFormalFibers`, i.e. the `p = m` instance of the G-ring condition — not all
of `PROP_000133`, let alone `PROP_000135`.  The chain underneath is closed:
`IsNoetherianRing R̂`, flatness from `AdicCompletion.flat_of_isNoetherian`, "regular ⟹ normal"
from `IsRegularLocalRing.isIntegrallyClosed`, and the fibre criterion for normality (Stacks
[0C22](https://stacks.math.columbia.edu/tag/0C22)) from `DartLean/Slop/Excellence/NormalFiberCriterion.lean`.

**No further strengthening taken.**  `normal` cannot be dropped — `R ↪ R̂` faithfully flat means a
non-normal `R` that is already complete has a non-normal completion — and `local` cannot either,
since `PROP_000119` ("analytically normal") literally embeds `IsLocalRing` and that conjunct is
supplied verbatim by the hypothesis.  There is no free converse: `PROP_000119` is a statement about
`R̂` alone and says nothing about the formal fibres over the non-maximal primes, which is most of
`PROP_000133`.  As for `T_100044`, the hypothesis could be weakened further to "the formal fibres
of `R` itself are geometrically regular" — all `isNormalRing_localCompletion` uses — but that is
not a DART column.

**Citation.**  H. Matsumura, *Commutative Ring Theory* (DART's own `PUB_000062`, already reused by
`T_100036` and `T_100044`): **Corollary (ii) to Theorem 23.9, p. 184** — *"if both `A` and the
fibre rings of `A → B` are normal (or reduced) then so is `B`"*, for `A → B` a flat local
homomorphism of Noetherian local rings.  Applied to `A = R`, `B = R̂`: the fibre rings are the
formal fibres of `R`, geometrically regular hence regular hence normal by the G-ring condition.
Equivalently Matsumura's **Theorem 32.2 (i), p. 256** (*"`φ` faithfully flat and regular ⟹ `A` is
regular (or normal, reduced, CM, or Gorenstein) if and only if `B` has the same property"*), and
EGA IV 7.8.3 (v) / Stacks [0C23](https://stacks.math.columbia.edu/tag/0C23), all of which
hypothesise only that `R → R̂` is regular.  DART's `LOG_000366` itself carries `citation: []`, but
this is a real theorem rather than a definition unfolding, so it is cited here. -/
@[dart_ring_theorem]
theorem T_100047 : P_23 R ∧ P_118 R ∧ P_133 R → P_119 R := by
  dsimp [P_23, P_118, P_133, P_119]
  rintro ⟨hloc, ⟨hcomm, hnorm⟩, _, hG⟩
  refine ⟨hcomm, hloc, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have := hloc
  have := hG.1
  exact isNormalRing_localCompletion hnorm hG.hasGeometricallyRegularFormalFibers

end DartLean
