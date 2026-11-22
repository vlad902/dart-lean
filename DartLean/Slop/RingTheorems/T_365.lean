module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_135.Def
public import DartLean.Slop.Excellence.FormalFibers

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The *local* half of `LOG_000365` is immediate: `P_120` ("analytically unramified") literally
embeds `IsLocalRing` (see `T_466`), and that conjunct is supplied verbatim by the hypothesis
`P_23`.  Only the reducedness of the completion is at issue. -/
theorem T_365_isLocalRing (h : P_23 R) : IsLocalRing R := h

/-- DART `LOG_000365`: *"ring is local AND ring is quasi-excellent AND ring is reduced
`===>` ring is analytically unramified."*

All four properties are `SymmetricRingProperty`s, so no sidedness is involved.  Note that
Noetherianity, which the classical statement assumes, is not an extra hypothesis here: it is
already part of `P_135` (quasi-excellent = Grothendieck ∧ J-2, and `IsGrothendieckRing` has
`IsNoetherianRing` as its first conjunct — cf. `T_465`).

**Mathematical content.** Unfolded, the goal is that the `m`-adic completion `R̂` of a reduced
quasi-excellent local ring `R` is reduced — the standard "quasi-excellent ⟹ analytically
unramified" implication (EGA IV 7.8.3 (v), Matsumura *Commutative Ring Theory* Thm 32.2, Stacks
[07QK](https://stacks.math.columbia.edu/tag/07QK)).

The work is done by `DartLean.isReduced_localCompletion` in `DartLean/Slop/Excellence/FormalFibers.lean`,
which sidesteps the classical route (regular ring maps + the fibre criterion of Matsumura's
Cor. to Thm 23.9, both of which would also need `IsNoetherianRing R̂`) in
favour of the direct argument: a reduced Noetherian `R` embeds into the finite product
`∏_{p ∈ Min R} κ(p)`, `R̂` is `R`-flat, so `R̂ ↪ R̂ ⊗_R ∏ κ(p) ≅ ∏ (R̂ ⊗_R κ(p))`, and each
factor is a formal fibre of `R`, hence regular (G-ring), hence reduced.

Note that `IsJ2` (the second conjunct of `P_135`) is not used: the Grothendieck half alone
suffices, and in fact only the formal fibres of `R` itself — not of all its localizations — are
needed. -/
@[dart_ring_theorem]
theorem T_365 : P_23 R ∧ P_135 R ∧ P_10 R → P_120 R := by
  dsimp [P_23, P_135, P_120, P_10]
  rintro ⟨hloc, ⟨hcomm, hG, _⟩, hred⟩
  refine ⟨hcomm, hloc, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  have := hloc
  have := hG.1
  have := hred
  exact isReduced_localCompletion hG.hasGeometricallyRegularFormalFibers

end DartLean
