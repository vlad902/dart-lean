module

public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Products.PiDomainFamilyProducts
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

/-! # Hand-written refutations for `P_173` -/

namespace DartLean

section

universe u

/-! ### `MP_11` (locality) is **FALSE** for `P_173` -/

/-- **Being a valuation ring is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000173`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  Every field is a (pre)valuation ring, but in
`BooleanWitness` neither of `e₀`, `e₁` divides the other
(`not_preValuationRing_booleanWitness`).

Valuation rings are *by definition* local,
and `MP_11` cannot recover locality — the stalkwise condition "`R_𝔭` is a valuation ring for every
`𝔭`" is the definition of a **Prüfer** ring, strictly weaker than being a valuation ring.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_173 : ¬ MP_11 P_173 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, hval⟩
    exact not_preValuationRing_booleanWitness hval

/-! ### Products (`MP_5`/`MP_6`) — **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000173`). -/

/-- A field is a pre-valuation ring: for `a ≠ 0` take `c = a⁻¹b`, and for `a = 0` take `c = 0`
in the other disjunct. -/
theorem preValuationRing_qWitness : PreValuationRing QWitness.{u} := by
  refine ⟨fun a b => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, Or.inr (by simp)⟩
  · exact ⟨a⁻¹ * b, Or.inl (by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul])⟩

/-- A field satisfies `PROP_000173`. -/
theorem P_173_qWitness : P_173.left QWitness.{u} := ⟨inferInstance, preValuationRing_qWitness⟩

/-- **Finite products — REFUTED.**  `ℚ × ℚ` is a product of two valuation rings that is not one.

Unlike `P_160`/`P_161`, `PROP_000173`'s predicate is Mathlib's `PreValuationRing`, which does
**not** bake in `IsDomain`, so the "a product is never a domain" mechanism does not apply.  The
condition still fails elementwise: with `a = (1, 0)` and `b = (0, 1)`, `a * c = b` forces (after
multiplying on the left by `a`, which is idempotent) `b = a * b = 0`, and symmetrically
`b * c = a` forces `a = 0`.  Both are false, so no `c` works.

Engine: `PiDomainObstruction.not_preValuationRing_of_idempotent`
(`DartLean/Slop/Products/PiDomainFamilyProducts.lean`); no centrality is used, only idempotence. -/
@[dart_metaproperty]
theorem not_MP_5_P_173 : ¬ MP_5.{u} P_173 :=
  not_MP_5_of_qWitness_pair P_173_qWitness
    (fun ⟨_, hv⟩ => PiDomainObstruction.not_preValuationRing_piPairWitness hv)

/-! ### Power series (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000173`).  No Lean theorem asserts `MP_14 P_173`; the refutation is below.

**Witness: the DVR `PSDvrWitness = (ULift ℚ)⟦t⟧`** (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`).
A field is *not* a witness — `k⟦X⟧` is itself a DVR, hence a valuation ring — so, exactly as for
the principal/Bézout/uniserial families, the base ring must have Krull
dimension `≥ 1`.

In `S⟦X⟧` for `S` a commutative ring with a nonzero nonunit `a`, the two elements `C a` and `X`
are **incomparable for divisibility**: `C a = X · f` forces `a = 0` (constant coefficient), and
`X = C a · f` forces `1 = a · coeff 1 f`, i.e. `a` a unit.  So `S⟦X⟧` is never a
`PreValuationRing`.  Equivalently — and this is how it is packaged below — the ideals `(C a)` and
`(X)` are incomparable (`not_P_76_powerSeries`), and for a commutative ring `PreValuationRing` is
literally "the ideal lattice is a chain" (`PreValuationRing.iff_ideal_total`).

Same mechanism, same witness, as `not_MP_14_P_76`/`P_77`/`P_104`/`P_154` and
`not_MP_14_P_172` (valuation domain).  Note `MP_12` is DART-recorded **false** for `PROP_000173`
too, but for the different, much cruder reason that `S[X]` is not a chain ring for *any*
nontrivial `S` (`X` and any nonzero constant are already incomparable) — the power-series side
genuinely needs `dim S ≥ 1`. -/

/-- **A discrete valuation ring is a valuation ring.**  `PSDvrWitness = (ULift ℚ)⟦t⟧` has a
totally ordered ideal lattice (`P_76_psDvrWitness`), which for a commutative ring is exactly
`PreValuationRing` (`PreValuationRing.iff_ideal_total`). -/
theorem P_173_psDvrWitness : P_173.left PSDvrWitness.{u} :=
  ⟨inferInstance, PreValuationRing.iff_ideal_total.mpr ⟨P_76_psDvrWitness⟩⟩

/-- **`k⟦t, X⟧` is not a valuation ring**: `(t)` and `(X)` are incomparable. -/
theorem not_P_173_psDvrPowerSeries : ¬ P_173.left (PowerSeries PSDvrWitness.{u}) := by
  rintro ⟨_, hval⟩
  exact not_P_76_psDvrPowerSeries fun I J => (PreValuationRing.iff_ideal_total.mp hval).total I J

/-- **Power series (`MP_14`) — FALSE.** -/
@[dart_metaproperty]
theorem not_MP_14_P_173 : ¬ MP_14.{u} P_173 := fun h =>
  not_P_173_psDvrPowerSeries (h P_173_psDvrWitness)

end

end DartLean
