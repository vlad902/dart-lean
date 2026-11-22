module

public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Matrix.CornerZero
public import DartLean.Slop.Products.PiCentralIdempotent
public import DartLean.Slop.RingProperties.P_28.Def
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Metaproperty refutations for `P_28`

Hand-written `not_MP_<k>_P_28` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-! # Metaproperties of `P_28` ("primary ring": semiprimary with `R ⧸ J(R)` simple)

DART records no positive metaproperty for `PROP_000028` that this file needs to carry; the one
result below is DART-unrecorded.
-/

theorem P_28_qWitness : P_28 QWitness.{u} := by dsimp [P_28]; exact ⟨inferInstance, QWitness.quotient_jacobson_isSimpleRing⟩

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000028`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `R ⧸ J(R)` is simple, which forces `R ⧸ J(R)` — hence `R` — to be nontrivial, so the zero
ring fails `P_28` and `MP_7 P_28` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_28 : ¬ MP_7 P_28 := by
  refine not_MP_7_of_fails_on_subsingleton (P := P_28) ?_ P_28_qWitness
  intro R _ hs h
  exact (not_subsingleton_iff_nontrivial.2 (@IsSimpleRing.instNontrivial _ _ h.2))
    (subsingleton_quotient_jacobson hs)

/-! ## Products (`MP_5`/`MP_6`) — **FALSE, already at `|ι| = 2`**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000028`). -/

/-- **`ℚ × ℚ` is not primary.**  `P_28`'s second conjunct is *literally* `P_29`'s predicate
("top simple"), and that already fails for the two-fold product: the central idempotent `(1,0)`
survives modulo `J` (which contains no nonzero idempotent), so `(ℚ×ℚ) ⧸ J` is not simple.  The
`IsSemiprimaryRing` conjunct is irrelevant — it is in fact *true* here. -/
theorem not_P_28_piPairWitness : ¬ P_28.left PiPairWitness.{u} :=
  fun h => not_isSimpleRing_quotient_jacobson_piPairWitness h.2

/-- **Finite products — REFUTED**, the same mechanism as `not_MP_5_P_29`. -/
@[dart_metaproperty]
theorem not_MP_5_P_28 : ¬ MP_5.{u} P_28 :=
  not_MP_5_of_qWitness_pair P_28_qWitness not_P_28_piPairWitness

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000028`).

Immediate from `¬ MP_14 P_20`: `P_28` contains the semiprimary conjunct `P_20` verbatim, and
`J(R⟦X⟧)` is never nilpotent (`not_isNilpotent_jacobson_powerSeries`, since `X ∈ J(R⟦X⟧)` always
and `X` is not nilpotent).  Witness: the field `QWitness`, primary by `P_28_qWitness`.

As with `P_20`, the *other* conjunct survives: `R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` stays simple.  It is
purely the nilpotency of the radical that power series destroy. -/

end

/-! ### `MP_11` (locality) is **FALSE** for `P_28` -/

/-- **`MP_11` is FALSE for `P_28` (primary).**  DART-unrecorded.  Every stalk of
`BooleanWitness = ∏ 𝔽₂` is a field, and fields are primary; but `BooleanWitness ⧸ J ≅
BooleanWitness` is not simple. -/
@[dart_metaproperty]
theorem not_MP_11_P_28 : ¬ MP_11.{u} P_28 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_
    (fun h => not_isSimpleRing_quot_jacobson_booleanWitness h.2)
  intro K _ hK
  let _ : Field K := hK.toField
  exact ⟨inferInstance, isSimpleRing_quot_jacobson_of_isField K hK⟩

end DartLean
