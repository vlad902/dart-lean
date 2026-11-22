module

public import DartLean.Slop.Rings.R_100209.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.RingTheorems.T_227
public import DartLean.Slop.RingTheorems.T_492
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.PowerSeries.PowerSeriesUniserial
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_159` -/

namespace DartLean

section

universe u

/-! ### Power series (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000159`).

`PROP_000159` ("arithmetical") is formalized here as "the ideal lattice is distributive", which is
`P_104.left` verbatim, so the refutation of `MP_14 P_104`
(`DartLean/Slop/PowerSeries/PowerSeriesUniserial.lean`) applies unchanged.

**Witness: the DVR `PSDvrWitness = (ULift ℚ)⟦t⟧`.**  A chain lattice is distributive, so a DVR is
arithmetical.  In `S = k⟦t, X⟧` the failing instance of distributivity is
`(C t) ⊓ ((X) ⊔ (C t + X)) ≠ ((C t) ⊓ (X)) ⊔ ((C t) ⊓ (C t + X))`: the left side contains `C t`,
while both meets on the right lie in `(C t)·𝔪` (two coefficient comparisons), which does not
contain `C t` by cancellation in the domain `S`.

Structurally: `S⟦X⟧` is **local** whenever `S` is (`isLocalRing_powerSeries`), and a local
arithmetical ring is a chain ring (Jensen, *Arithmetical rings*, Acta Math. Acad. Sci. Hungar. 17
(1966) 115–123 — the equivalence this repo verifies in `DartLean/Slop/Distributive/Arithmetical.lean`), so
`MP_14 P_159` would force `PSDvrWitness⟦X⟧` to be uniserial, which
`not_P_76_psDvrPowerSeries` refutes.  A field is again not a witness (`k⟦X⟧` is a DVR).

`MP_12` is DART-recorded false for `PROP_000159` as well. -/

/-- A DVR is arithmetical: a chain lattice is distributive (`DartLean.T_74`). -/
theorem P_159_psDvrWitness : P_159.left PSDvrWitness.{u} :=
  ⟨inferInstance, P_104_psDvrWitness⟩

/-- **Power series (`MP_14`) — FALSE.** -/
@[dart_metaproperty]
theorem not_MP_14_P_159 : ¬ MP_14.{u} P_159 := fun h =>
  not_P_104_psDvrPowerSeries (h P_159_psDvrWitness).2

end

/-! ### Adic completion (`MP_13`) — **FALSE**

Witness: DART's `R_168` (eventually constant sequences in `ℤ`) completed at `(2)`
(`DartLean/Slop/Rings/R_100209/Def.lean`).  `R_168` is Bézout (coordinatewise gcd) and Rickart, hence
arithmetical (`T_227`, `T_492`).  Its completion is the ring of `2`-adically convergent sequences, where `F = (2^{2i+1})`,
`G = (2^{2i+2(i mod 2)})` admit no `r` with `r F ∈ (G)`, `(1 - r) G ∈ (F)` (valuations of `F`, `G`
alternate in order near `∞`), and `(P)` for `P = (2^i [i even])` is not projective. -/
@[dart_metaproperty]
theorem not_MP_13_P_159.{u} : ¬ MP_13.{u} P_159 :=
  not_MP_13_of_adicCompletion_equiv.{0, u} R_100209.I2 R_100209.I2_ne_top
    (RingEquiv.refl _)
    (T_492.mp ⟨by dsimp [P_1]; infer_instance,
      Or.inl (T_227 ⟨R_100209.isBezout_ulift, fun I _ _ hx r => I.mul_mem_right r hx⟩)⟩)
    (fun h => R_100209.not_P_104_ulift (by obtain ⟨_, hd⟩ := h; exact hd))

end DartLean
