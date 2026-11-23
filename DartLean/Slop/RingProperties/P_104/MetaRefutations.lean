module

public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.Rings.R_100209.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.RingTheorems.T_227
public import DartLean.Slop.Rings.R_100153.SkewTruncatedCenterP104
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.PowerSeries.PowerSeriesUniserial

@[expose] public section

/-! # Metaproperty refutations for `P_104`

Hand-written `not_MP_<k>_P_104` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-- **The centre (`MP_10`) — FALSE.**  DART-unrecorded (`METAPROP_000010` has no record for
`PROP_000104`).  *The centre of a left distributive ring need not be distributive.*

Witness: `W = ℂ[π; conj]/(π³)` (`DartLean/Slop/Rings/R_100153/SkewTruncatedCenter.lean`,
6-dimensional over `ℝ`).
Its left ideals form the chain `0 ⊊ Wπ² ⊊ Wπ ⊊ W`, so it is distributive
(`DartLean.T_74`).  Its centre is `ℝ ⊕ ℂπ²` (central elements have real constant term
since they commute with `π`), a local ring whose maximal ideal `ℂπ²` is a square-zero
two-dimensional `ℝ`-space; the lines `(π²)`, `(iπ²)`, `((1 - i)π²)` violate distributivity
(`R_100153.not_P_104_center`, `DartLean/Slop/Rings/R_100153/SkewTruncatedCenterP104.lean`).

(One might propose Bergman–Cohn's quasicommutative PID with centre `k[X, Y]` —
G. M. Bergman and P. M. Cohn, *The centres of 2-firs and hereditary rings*, Proc. LMS (3) 23
(1971) 83–98, Thm 8.1 — which also works but is far more expensive to formalize.) -/
@[dart_metaproperty]
theorem not_MP_10_P_104 : ¬ MP_10.{u} P_104 :=
  R_100153.not_MP_10_of_W R_100153.P_104_ulift_W
    R_100153.not_P_104_center_ulift

/-- **Power series rings — REFUTED.**  DART-unrecorded (`METAPROP_000014` has
no record for `PROP_000104`).

Again a field is useless (`k⟦X⟧` is a DVR, a chain ring, hence distributive).  Witness: the DVR
`S = PSDvrWitness = (ULift ℚ)⟦t⟧`, distributive because its ideals are totally ordered
(`DartLean.T_74`).  In `S⟦X⟧ ≅ k⟦t, X⟧` distributivity fails at

  `I = (C t)`,  `J = (X)`,  `K = (C t + X)`:

`C t = (C t + X) − X ∈ I ⊓ (J ⊔ K)`, while both `I ⊓ J` and `I ⊓ K` are contained in `I · 𝔪`
(two coefficient comparisons: an element `C t · f` of `I ⊓ J` has `t · constantCoeff f = 0`, and
one of `I ⊓ K` has `constantCoeff f = constantCoeff g ∈ (t)`), and `C t ∉ I · 𝔪` by cancellation
in the domain `S⟦X⟧` (`not_P_104_powerSeries`, `DartLean/Slop/PowerSeries/PowerSeriesUniserial.lean`).

Equivalently: `k⟦t, X⟧` is a two-dimensional regular local ring, and a distributive (= arithmetical)
local ring is a chain ring — Jensen, *Arithmetical rings*, Acta Math. Acad. Sci. Hungar. 17 (1966)
115–123.  Consistent with DART's own `METAPROP_000012` (`false`) for this property. -/
@[dart_metaproperty]
theorem not_MP_14_P_104 : ¬ MP_14.{u} P_104 := fun h =>
  not_P_104_psDvrPowerSeries (h (R := PSDvrWitness.{u}) P_104_psDvrWitness)

end

/-! ### Adic completion (`MP_13`) — **FALSE**

Witness: DART's `R_168` (eventually constant sequences in `ℤ`) completed at `(2)`
(`DartLean/Slop/Rings/R_100209/Def.lean`).  `R_168` is Bézout (coordinatewise gcd) and Rickart, hence
distributive (`T_227`).  Its completion is the ring of `2`-adically convergent sequences, where `F = (2^{2i+1})`,
`G = (2^{2i+2(i mod 2)})` admit no `r` with `r F ∈ (G)`, `(1 - r) G ∈ (F)` (valuations of `F`, `G`
alternate in order near `∞`), and `(P)` for `P = (2^i [i even])` is not projective. -/
@[dart_metaproperty]
theorem not_MP_13_P_104.{u} : ¬ MP_13.{u} P_104 :=
  not_MP_13_of_adicCompletion_equiv.{0, u} R_100209.I2 R_100209.I2_ne_top
    (RingEquiv.refl _)
    (T_227 ⟨R_100209.isBezout_ulift, fun I _ _ hx r => I.mul_mem_right r hx⟩)
    R_100209.not_P_104_ulift

end DartLean
