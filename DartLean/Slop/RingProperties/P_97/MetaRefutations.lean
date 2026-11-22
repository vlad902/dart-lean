module

public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_97` (T-nilpotent radical) -/

namespace DartLean

/-- `PROP_000097` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = ℤ_(2) ⊆ ℚ`: `J(R) = 0` is T-nilpotent while the constant sequence `2 ∈
J(ℤ_(2))` never multiplies to `0`. -/
@[dart_metaproperty]
theorem not_MP_10_P_97.{u} : ¬ MP_10.{u} P_97 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.Z2
    (P_97.ulift_iff.mpr (KaplanskyCenter.P_97_left KaplanskyCenter.Z2))
    (fun h => KaplanskyCenter.not_P_97_Z2 (P_97.ulift_iff.mp h))

section

universe u

/-- A *nilpotent* radical is in particular left T-nilpotent, so each finite `ℤ/2^{i+1}` qualifies. -/
theorem P_97_nilFactor (i : PiNilIndex.NilIdx.{u}) : P_97.left (PiNilIndex.NilFactor.{u} i) :=
  PiNilIndex.exists_listProd_eq_zero_of_isNilpotent_jacobson
    (IsArtinianRing.isNilpotent_jacobson _)

/-- **`∏_{i ∈ ℕ} ℤ/2^{i+1}` does not have T-nilpotent radical**: for the *constant* sequence
`(2)ᵢ, (2)ᵢ, …` the initial products are the powers of `(2)ᵢ`, none of which vanish. -/
theorem not_P_97_nilProd : ¬ P_97.left PiNilIndex.NilProd.{u} := by
  intro h
  obtain ⟨n, hn⟩ := h (fun _ => PiNilIndex.twoElt.{u}) (fun _ => PiNilIndex.twoElt_mem_jacobson)
  refine PiNilIndex.not_isNilpotent_twoElt ⟨n + 1, ?_⟩
  have hconst : (List.ofFn (fun _ : Fin (n + 1) => PiNilIndex.twoElt.{u})).prod
      = PiNilIndex.twoElt.{u} ^ (n + 1) := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [← hconst]
  exact hn

/-- **Arbitrary products — REFUTED** (DART's recorded `METAPROP_000006` value, now proved). -/
@[dart_metaproperty]
theorem not_MP_6_P_97 : ¬ MP_6.{u} P_97 := fun h =>
  not_P_97_nilProd (h PiNilIndex.NilFactor.{u} P_97_nilFactor)

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

/-- `ℚ` (lifted to `Type u`) has T-nilpotent radical for the cheapest possible reason: `J(ℚ) = ⊥`,
so every sequence in it is identically zero and already the one-term product vanishes. -/
theorem P_97_qWitness : P_97.left QWitness.{u} := by
  dsimp [P_97, RingProperty.left]
  intro f hf
  refine ⟨0, ?_⟩
  have h0 : f 0 = 0 := by
    have h := hf 0
    rw [QWitness.jacobson_eq_bot, Ideal.mem_bot] at h
    exact h
  simp [h0]

end

section

universe u

end

end DartLean
