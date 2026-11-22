module

public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Rings.R_10.ArtinianChainWitness
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.PowerSeries.PowerSeriesUniserial
public import DartLean.Slop.RingProperties.P_164.Meta
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_165` -/

namespace DartLean

/-! ### Products (`MP_5`/`MP_6`) — **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000165`). -/

/-- A field is an almost maximal valuation ring.  Its ideal lattice `{⊥, ⊤}` is a chain, and the
only nonzero ideal is `⊤`, whose quotient is the zero ring — where every ideal is `⊥` and
congruence systems are solvable for free
(`CongruenceSolvable.of_ideal_eq_bot_or_top`, `P_164/Meta.lean`). -/
theorem P_165_qWitness : P_165.left QWitness.{u} := by
  refine ⟨inferInstance, P_164_uniserial_qWitness, fun I hI => ?_⟩
  have hItop : I = ⊤ := (I.eq_bot_or_top).resolve_left hI
  have : Subsingleton (QWitness.{u} ⧸ I) := by
    rw [hItop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
  exact CongruenceSolvable.of_ideal_eq_bot_or_top fun J => Or.inl (Subsingleton.elim _ _)

/-- **Finite products — REFUTED.**  `ℚ × ℚ` is a product of two almost maximal valuation rings
whose ideal lattice is not a chain.

`IsAlmostMaximalValuation` is `P_76` (uniserial) *and* a condition on the proper quotients, and —
exactly as for `P_164` — the uniserial conjunct already fails for a product of two nontrivial
rings: the coordinate idempotent `e = (1, 0)` makes the principal ideals `Ae` and `A(1 - e)`
incomparable (`not_chain_ideals_of_idempotent`, `DartLean/Slop/Products/PiBooleanProducts.lean`).

So despite the "almost maximal" name suggesting a chain-condition-flavoured notion that only
infinite products could break, `PROP_000165` sits with `PROP_000076`/`PROP_000164` in the
indecomposability family and dies at `|ι| = 2`. -/
@[dart_metaproperty]
theorem not_MP_5_P_165 : ¬ MP_5.{u} P_165 :=
  not_MP_5_of_qWitness_pair P_165_qWitness
    (fun ⟨_, huni, _⟩ => not_chain_ideals_of_idempotent pairIdem_isIdempotentElem
      pairIdem_ne_zero pairIdem_ne_one huni)

/-! ### Power series (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000165`).

Same witness and same mechanism as `not_MP_14_P_164`: `IsAlmostMaximalValuation` has `P_76`
(uniserial) as its first conjunct, and `S⟦X⟧` is a chain ring only when `S` is a field
(`not_P_76_powerSeries` — `(C a)` and `(X)` are incomparable for any nonzero nonunit
`a`).

**Witness: `Z4Witness = ULift (ℤ/4)`.**  An Artinian chain ring is *almost* maximal for free,
because both hypotheses (Artinian, chain) pass to every quotient — the hypothesis `I ≠ ⊥` of
`IsAlmostMaximalValuation` is not even needed
(`isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing`,
`Slop/Rings/R_10/ArtinianChainWitness.lean`).  A field again fails as a witness, since `k⟦X⟧` is a complete
DVR and hence maximal, let alone almost maximal.

Note the contrast with `MP_4` (`MP_4_P_165`, true): quotients of `R` keep the chain lattice,
whereas `R⟦X⟧` adds the transcendental `X` *beside* every nonunit of `R` rather than above or
below it. -/

/-- **`ℤ/4` is an almost maximal valuation ring**: an Artinian chain ring, so every quotient is
Artinian and a chain ring, hence congruence-solvable. -/
theorem P_165_z4Witness : P_165.left Z4Witness.{u} :=
  ⟨inferInstance, isAlmostMaximalValuation_z4Witness⟩

/-- **Power series (`MP_14`) — FALSE.** -/
@[dart_metaproperty]
theorem not_MP_14_P_165 : ¬ MP_14.{u} P_165 := by
  intro h
  exact not_P_76_powerSeries z4_two_ne_zero z4_two_not_isUnit (h P_165_z4Witness).2.1

/-- **`MP_11` ("is local") is FALSE for `P_165`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_165` (`P_165_of_isField`), but `∏_ℕ 𝔽₂` is not a valuation ring (`T_532`). -/
@[dart_metaproperty]
theorem not_MP_11_P_165.{u} : ¬ MP_11.{u} P_165 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_165_of_isField hK)
    fun h => by obtain ⟨_, _, hv⟩ := T_532.mpr h; exact not_preValuationRing_booleanWitness hv

end DartLean
