module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_133.Def
public import DartLean.Slop.Excellence.FormalFibers

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-! # `T_100044`: `LOG_000365`'s `quasi-excellent` hypothesis weakened to `Grothendieck`
-/

/-- *"ring is local AND ring is Grothendieck AND ring is reduced `===>` ring is analytically
unramified."*

**What it strengthens.**  DART's `LOG_000365` reads *local ∧ quasi-excellent ∧ reduced ⟹
analytically unramified*.  `PROP_000135` (quasi-excellent) is, by DART's own `LOG_000356`,
`PROP_000133` (Grothendieck / G-ring) **and** `PROP_000134` (J-2), and the J-2 half is never used:
`T_365` (`DartLean/Slop/RingTheorems/T_365.lean`) already destructures only the Grothendieck
witness out of its `P_135` hypothesis and discards the `IsJ2` one.  This file is that proof with
`P_133` taken directly as the hypothesis, so that the rule is expressible in DART's vocabulary
without going through `PROP_000135`; `LOG_000365` is recovered by composing with `LOG_000356`.
Noetherianity is not an extra hypothesis: `IsGrothendieckRing` has `IsNoetherianRing` as its first
conjunct.

All three properties are `SymmetricRingProperty`s (side code `0` throughout), so no sidedness is
involved.

**Mathematical content.**  Unfolded, the goal is that the `m`-adic completion `R̂` of a reduced
local G-ring `R` is reduced.  The work is done by `DartLean.isReduced_localCompletion`
(`DartLean/Slop/Excellence/FormalFibers.lean`), which consumes exactly
`hasGeometricallyRegularFormalFibers`, i.e. the `p = m` instance of the G-ring condition — not
all of `PROP_000133`, let alone `PROP_000135`.

**No further strengthening taken.**  `reduced` cannot be dropped — `R̂` is faithfully flat over
`R`, so `R ↪ R̂` and a non-reduced `R` (say `k[x]/(x²)`, already complete) has a non-reduced
completion — and `local` cannot either, since `PROP_000120` ("analytically unramified") literally
embeds `IsLocalRing` and that conjunct is supplied verbatim by the hypothesis.  There is no free
converse: `PROP_000120` is a statement about `R̂` alone and says nothing about the formal fibres
over the non-maximal primes, which is most of `PROP_000133`.  The hypothesis could in principle be
weakened
further, from `PROP_000133` to "the formal fibres of `R` itself are geometrically regular" (which
is all `isReduced_localCompletion` uses) — but that is not a DART column, so it is not statable
here; see the note in `T_365`'s docstring.

**Citation.**  H. Matsumura, *Commutative Ring Theory* (DART's own `PUB_000062`, already reused by
`T_100036`): **Theorem 32.2 (i), p. 256** — *"Let `φ : A → B` be a homomorphism of Noetherian
rings, and assume that `φ` is faithfully flat and regular.  Then `A` is regular (or normal,
reduced, CM, or Gorenstein) if and only if `B` has the same property."*  Applied to `A = R`,
`B = R̂`: `R → R̂` is faithfully flat for a Noetherian local ring, and regular exactly because the
formal fibres of `R` are geometrically regular, which is the G-ring condition at `p = m`.  Also
Matsumura's **Corollary (ii) to Theorem 23.9, p. 184** (*"if both `A` and the fibre rings of
`A → B` are normal (or reduced) then so is `B`"*), which is the fibre-criterion form of the same
statement and the route `isReduced_localCompletion` is modelled on; and EGA IV 7.8.3 (v) / Stacks
[07QK](https://stacks.math.columbia.edu/tag/07QK), which likewise hypothesise only that `R → R̂` is
regular.  DART's `LOG_000365` itself carries `citation: []`, but this is a real theorem rather
than a definition unfolding, so it is cited here. -/
@[dart_ring_theorem]
theorem T_100044 : P_23 R ∧ P_133 R ∧ P_10 R → P_120 R := by
  dsimp [P_23, P_133, P_120, P_10]
  rintro ⟨hloc, ⟨hcomm, hG⟩, hred⟩
  refine ⟨hcomm, hloc, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have := hloc
  have := hG.1
  have := hred
  exact isReduced_localCompletion hG.hasGeometricallyRegularFormalFibers

end DartLean
