module

public import DartLean.Slop.RingProperties.P_164.Meta
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Rings.R_10.ArtinianChainWitness
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.PowerSeries.PowerSeriesUniserial
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_164` -/

namespace DartLean

/-- A field is a maximal valuation ring: its ideal lattice `{⊥, ⊤}` is a chain, and congruence
systems over it are solvable (`CongruenceSolvable.of_ideal_eq_bot_or_top`). -/
theorem P_164_qWitness : P_164.left QWitness.{u} :=
  ⟨inferInstance, P_164_uniserial_qWitness,
    CongruenceSolvable.of_ideal_eq_bot_or_top fun I => I.eq_bot_or_top⟩

/-- **Finite products — REFUTED.**  `ℚ × ℚ` is a product of two maximal valuation rings whose
ideal lattice is not a chain.

`PROP_000164` is `P_76` (uniserial) *and* congruence-solvability, and the first conjunct already
fails: the coordinate idempotent `e = (1, 0)` makes the principal ideals `Ae` and `A(1 - e)`
incomparable (`not_chain_ideals_of_idempotent`, `DartLean/Slop/Products/PiBooleanProducts.lean`), which is
exactly how `not_MP_5_P_76` is proved. -/
@[dart_metaproperty]
theorem not_MP_5_P_164 : ¬ MP_5.{u} P_164 :=
  not_MP_5_of_qWitness_pair P_164_qWitness
    (fun ⟨_, huni, _⟩ => not_chain_ideals_of_idempotent pairIdem_isIdempotentElem
      pairIdem_ne_zero pairIdem_ne_one huni)

/-! ### Power series (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000164`).

`PROP_000164` ("maximal valuation ring") is `P_76` (uniserial) **and** congruence-solvability, and
the *first* conjunct already dies: `S⟦X⟧` is a chain ring only if `S` has no nonzero nonunit, i.e.
only if `S` is a field.  Indeed for a nonzero nonunit `a : S` the ideals `(C a)` and `(X)` of
`S⟦X⟧` are incomparable — `C a ∈ (X)` kills the constant coefficient, `X ∈ (C a)` makes `a` a unit
(`not_P_76_powerSeries`, `DartLean/Slop/PowerSeries/PowerSeriesUniserial.lean`).

**Witness: `Z4Witness = ULift (ℤ/4)`** (`Slop/Rings/R_10/ArtinianChainWitness.lean`).  A field is useless as a
witness (`k⟦X⟧` is a DVR, and a *complete* DVR is a maximal valuation ring), and the DVR
witness `(ULift ℚ)⟦t⟧` is awkward for the *maximality* half (it needs `IsAdicComplete`
machinery).  `ℤ/4` sidesteps both: it is finite, hence Artinian, and a chain ring by `decide`, and
over an Artinian chain ring a pairwise-solvable congruence system is solved by the centre of its
`≤`-least congruence (`congruenceSolvable_of_isArtinianRing_of_total`, `T_507`) — no completeness
argument at all.  `2 ∈ ℤ/4` is then the required nonzero nonunit.

Classically this is Kaplansky's observation that maximality is a *completeness* condition on a
chain ring, while `R⟦X⟧` is never a chain ring over a non-field: Kaplansky, *Modules over Dedekind
rings and valuation rings*, Trans. AMS **72** (1952) 327–340, §III.  `MP_12` is DART-recorded
false for the same first-conjunct reason. -/

/-- **`ℤ/4` is a maximal valuation ring**: a finite chain ring.  Its ideal lattice `⊥ ⊂ (2) ⊂ ⊤`
is a chain, and congruence-solvability is free from Artinian-ness (`T_507`). -/
theorem P_164_z4Witness : P_164.left Z4Witness.{u} :=
  ⟨inferInstance, Kaplansky.ideal_le_total Z4Witness.{u}, congruenceSolvable_z4Witness⟩

/-- **Power series (`MP_14`) — FALSE.** -/
@[dart_metaproperty]
theorem not_MP_14_P_164 : ¬ MP_14.{u} P_164 := by
  intro h
  exact not_P_76_powerSeries z4_two_ne_zero z4_two_not_isUnit (h P_164_z4Witness).2.1

/-- **`MP_11` ("is local") is FALSE for `P_164`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_164` (`P_164_of_isField`), but `∏_ℕ 𝔽₂` is not a valuation ring (`T_531`: maximal valuation ⟹
valuation). -/
@[dart_metaproperty]
theorem not_MP_11_P_164.{u} : ¬ MP_11.{u} P_164 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_164_of_isField hK)
    fun h => by obtain ⟨_, _, hv⟩ := T_531.mpr h; exact not_preValuationRing_booleanWitness hv

end DartLean
