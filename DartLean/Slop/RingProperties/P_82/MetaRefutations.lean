module

public import DartLean.Slop.Rings.R_100198.PerfectAdicWitness
public import DartLean.Slop.RingProperties.P_24.Meta
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Metaproperty refutations for `P_82`

Hand-written `not_MP_<k>_P_82` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ### `MP_11` (locality) is **FALSE** for `P_82` -/

/-- **Being strongly π-regular modulo the radical (semiprimary with T-nilpotent radical) is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000082`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A Boolean ring is semiprimitive (`jacobson_eq_bot_of_boolean`: `x ∈ J` gives `1 - x` a unit and
`(1 - x) * x = x - x² = 0`), so `BooleanWitness ⧸ J ≅ BooleanWitness`
(`booleanWitnessQuotJacobsonEquiv`) and the quotient inherits every failure of the ring itself.  A field satisfies both conjuncts
(the second vacuously, since `J(K) = ⊥`), while `BooleanWitness ⧸ J ≅ BooleanWitness` fails the
Artinian one.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_82 : ¬ MP_11 P_82 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    refine ⟨inferInstance, ?_⟩
    intro f hf
    refine ⟨0, ?_⟩
    have hj : Ring.jacobson K = ⊥ := IsSemisimpleModule.jacobson_eq_bot K K
    have : f 0 = 0 := by simpa [hj] using hf 0
    simp [this]
  · exact fun h => not_isArtinianRing_quot_jacobson_booleanWitness h.1

/-- A field is perfect: `J = 0`, so the quotient is the field itself and every product of elements
of `J` is already `0`. -/
theorem P_82_f2Witness : P_82.left F2Witness.{u} := by
  refine ⟨P_24_f2Witness, fun f hf => ⟨0, ?_⟩⟩
  have hj : Ring.jacobson F2Witness.{u} = ⊥ := IsSemisimpleRing.jacobson_eq_bot F2Witness.{u}
  have h0 : f 0 = 0 := by
    have := hf 0
    rw [hj] at this
    simpa using this
  simp [h0]

/-- **`∏_{n ∈ ℕ} 𝔽₂` is not perfect** — it is not even semilocal. -/
theorem not_P_82_booleanWitness : ¬ P_82.left BooleanWitness.{u} := fun h =>
  not_isArtinianRing_quot_jacobson_booleanWitness.{u} h.1

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_82 : ¬ MP_6.{u} P_82 :=
  not_MP_6_of_booleanWitness P_82_f2Witness not_P_82_booleanWitness

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000082`).

`R⟦X⟧` is **never** left perfect, for any nontrivial `R`, so the witness may be taken to be a
field (`F2Witness`, perfect by `P_82_f2Witness`).  Exactly as for `P_97` (T-nilpotent radical, see
`¬ MP_14 P_97`): `X ∈ J(R⟦X⟧)` for every ring `R` (`X_mem_jacobson_powerSeries`), so the
*constant* sequence `f i = X` lies in `J(R⟦X⟧)` with partial products `X^(n+1) ≠ 0`, and the
T-nilpotence conjunct of `P_82` fails.

The semilocal conjunct `P_24` is untouched (`MP_14_P_24` is **true**), so `P_82` splits under
`MP_14` in the same place as `P_20` (semiprimary) does — the radical of a power series ring is
simply too big.  This is the power-series counterpart of Bass's theorem-P conjunct analysis:
`R⟦X⟧` is semilocal and even semiperfect (`MP_14_P_25`), but never perfect. -/

/-- `PROP_000082` (perfect) does not pass to adic completions (`METAPROP_000013`).
Witness (`DartLean/Slop/Rings/R_100198/PerfectAdicWitness.lean`): `R = ℚ[x₀, x₁, …] ⧸ (xᵢxⱼ (i ≠ j), xᵢ^{i(i+1)+1})`
is local with T-nilpotent maximal ideal `𝔪`, but in the `𝔪`-adic completion the limit
`z = ∑ᵢ xᵢ^{i+1}` lies in the radical and is not nilpotent. -/
@[dart_metaproperty]
theorem not_MP_13_P_82.{u} : ¬ MP_13.{u} P_82 := fun h =>
  R_100198.not_P_82_left_completion.{u}
    (h R_100198.m R_100198.m_ne_top R_100198.P_82_left_R)

end DartLean
