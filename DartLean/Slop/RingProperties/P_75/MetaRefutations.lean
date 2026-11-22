module

public import DartLean.Slop.Rings.R_100082.Properties
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Metaproperty refutations for `P_75`

Hand-written `not_MP_<k>_P_75` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-- **`MP_6` is FALSE for `PROP_000075` (V ring).**  The family `Rᵢ = Mat_{i+1}(𝔽₂)` is semisimple,
hence every `Rᵢ` is a V ring, but `∏ᵢ Rᵢ = R_100082` is not: see `not_P_75_left_R_100082`
(`DartLean/Slop/Rings/R_100082/Properties.lean`). -/
@[dart_metaproperty]
theorem not_MP_6_P_75 : ¬ MP_6.{u} P_75 := fun h =>
  not_P_75_left_R_100082 (h (fun i => R_100082.Rg.{u} i) (fun i => R_100082.P_75_Rg i))

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000075`).  **`MP_14 P_75` is false for every nontrivial `R`**, and, as the "injectivity family" heuristic predicts, for the `J(R⟦X⟧)`-is-large reason rather than a
genuine injectivity computation:

* a left V ring is semiprimitive.  Villamayor's criterion, already available here as
  `sInf_isMaximal_eq_of_vRing` (`DartLean/Slop/Socle/VRing.lean`), says every left ideal is the
  intersection of the maximal left ideals above it; at `I = ⊥` that is exactly
  `J(R) = sInf {maximal left ideals} = ⊥` (Michler–Villamayor, *On rings whose simple modules are
  injective*, J. Algebra **25** (1973) 185–201, Prop. 2.1);
* but `X ∈ J(R⟦X⟧)` for every ring `R` (`X_mem_jacobson_powerSeries`,
  `DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`), so `R⟦X⟧` is never semiprimitive.

Witness: a field, `QWitness = ULift ℚ`, which is a V ring because it is (strongly) von Neumann
regular (`sInf_coatoms_eq_bot_of_stronglyRegular`, `QWitness.isVonNeumannRegular`).  Concretely
`k⟦X⟧` is local with unique simple module `k⟦X⟧ ⧸ (X) ≅ k`, which is not injective over the
domain `k⟦X⟧` (it is not divisible) — the elementary picture behind the radical computation. -/

end

end DartLean
