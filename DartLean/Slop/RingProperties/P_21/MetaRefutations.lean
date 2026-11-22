module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.Rings.R_100194.TruncatedSeqWitness
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_21` (nilpotent radical) -/

namespace DartLean

/-- `PROP_000021` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = ℤ_(2) ⊆ ℚ`: `J(R) = 0` is nilpotent while `J(ℤ_(2)) ∋ 2` is not. -/
@[dart_metaproperty]
theorem not_MP_10_P_21.{u} : ¬ MP_10.{u} P_21 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.Z2
    (P_21.ulift_iff.mpr (KaplanskyCenter.P_21_kap KaplanskyCenter.Z2))
    (fun h => KaplanskyCenter.not_P_21_Z2 (P_21.ulift_iff.mp h))

section

universe u

/-- Each `ℤ/2^{i+1}` is finite, hence Artinian, hence has nilpotent Jacobson radical. -/
theorem P_21_nilFactor (i : PiNilIndex.NilIdx.{u}) : P_21.left (PiNilIndex.NilFactor.{u} i) :=
  IsArtinianRing.isNilpotent_jacobson _

/-- **`∏_{i ∈ ℕ} ℤ/2^{i+1}` has non-nilpotent radical.**  The constant tuple `(2)ᵢ` lies in the
radical but is not a nilpotent element, so no power of the radical can vanish. -/
theorem not_P_21_nilProd : ¬ P_21.left PiNilIndex.NilProd.{u} := fun h =>
  PiNilIndex.not_isNilpotent_twoElt
    (PiNilIndex.isNilpotent_of_mem h PiNilIndex.twoElt_mem_jacobson)

/-- **Arbitrary products — REFUTED** (DART's recorded `METAPROP_000006` value, now proved).
The nilpotency indices `i + 1` of the factors are unbounded, so the product has no uniform one. -/
@[dart_metaproperty]
theorem not_MP_6_P_21 : ¬ MP_6.{u} P_21 := fun h =>
  not_P_21_nilProd (h PiNilIndex.NilFactor.{u} P_21_nilFactor)

/-! ### Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000021`).  `MP_14 P_21` is **false** for every nontrivial base: `X ∈ J(R⟦X⟧)` always
(`X_mem_jacobson_powerSeries`; `1 + gX` is a unit because its constant coefficient is), so
`J(R⟦X⟧)^k ∋ X^k ≠ 0` for every `k`, and the radical of a power series ring is never nilpotent.
A field — whose radical is `⊥`, trivially nilpotent — is the witness. -/

/-- A field has nilpotent (indeed zero) Jacobson radical. -/
theorem P_21_qWitness : P_21.left QWitness.{u} := by
  dsimp [P_21, RingProperty.left]
  rw [QWitness.jacobson_eq_bot]
  exact ⟨1, by simp [Submodule.zero_eq_bot]⟩

end

/-! ### `MP_13` (adic completion) is **FALSE** for `P_21` -/

/-- **`MP_11` fails for `P_21` (nilpotent Jacobson radical).**  DART-unrecorded.  Witness
`A = ℚ·1 + ⨁ᵢ ℚ[t]/(t^{(i+1)²})` (`DartLean/Slop/Rings/R_100194/TruncatedSeqWitness.lean`): every stalk has
nilpotent Jacobson radical (`R_100194.P_21_stalk`), but `J(A) ∋ t eᵢ` with `(t eᵢ)^i ≠ 0`, so
`J(A)` is not nilpotent (`R_100194.not_P_21`). -/
@[dart_metaproperty]
theorem not_MP_11_P_21.{u} : ¬ MP_11.{u} P_21 := fun h =>
  R_100194.not_P_21 (K := ULift.{u} ℚ) (h fun 𝔭 _ => R_100194.P_21_stalk 𝔭)

end DartLean
