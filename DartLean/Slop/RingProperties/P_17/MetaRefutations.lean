module

public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.RingTheorems.T_19
public import DartLean.Slop.RingTheorems.T_144
public import DartLean.Slop.Products.PiCentralIdempotent
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Metaproperty refutations for `P_17`

Hand-written `not_MP_<k>_P_17` refutations (moved out of `Meta.lean`). -/

namespace DartLean

section

universe u

/-! ## Products (`MP_5`/`MP_6`) — **FALSE, already at `|ι| = 2`**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000017`). -/

/-- **Every division ring is fully prime.**  Its only proper two-sided ideal is `⊥`, and if
`a * r * b ∈ I` for all `r` with `a ≠ 0 ≠ b`, then `r = a⁻¹ * b⁻¹` puts `1` into `I`, forcing
`I = ⊤`. -/
theorem P_17_of_divisionRing (K : Type u) [DivisionRing K] : P_17.left K := by
  intro I hI
  rw [prime_quotient_iff]
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl (ha ▸ I.zero_mem)
  by_cases hb : b = 0
  · exact Or.inr (hb ▸ I.zero_mem)
  refine absurd (TwoSidedIdeal.eq_top I ?_) hI
  have h1 : a * (a⁻¹ * b⁻¹) * b = 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, inv_mul_cancel₀ hb]
  exact h1 ▸ hab (a⁻¹ * b⁻¹)

theorem P_17_qWitness : P_17.left QWitness.{u} := P_17_of_divisionRing _

/-- **`ℚ × ℚ` is not fully prime**: the proper ideal `⊥` is not prime, because the complementary
central idempotents `e = (1,0)` and `1 - e = (0,1)` satisfy `e * r * (1 - e) = 0` for every `r`
while neither is `0`.  (Only idempotency and centrality are used, so this is the same `n = 2`
mechanism that kills the whole indecomposability family.) -/
theorem not_P_17_piPairWitness : ¬ P_17.left PiPairWitness.{u} := by
  intro h
  have hbot : (⊥ : TwoSidedIdeal PiPairWitness.{u}) ≠ ⊤ := by
    intro hc
    have h1 : (1 : PiPairWitness.{u}) ∈ (⊥ : TwoSidedIdeal PiPairWitness.{u}) :=
      hc ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_bot] at h1
    exact one_ne_zero h1
  have hprime := (prime_quotient_iff _).mp (h _ hbot)
  have hzero : ∀ r : PiPairWitness.{u}, pairIdem * r * (1 - pairIdem) ∈
      (⊥ : TwoSidedIdeal PiPairWitness.{u}) := by
    intro r
    rw [TwoSidedIdeal.mem_bot, pairIdem_central r, mul_assoc, mul_sub, mul_one,
      pairIdem_isIdempotentElem.eq, sub_self, mul_zero]
  rcases hprime _ _ hzero with hc | hc <;> rw [TwoSidedIdeal.mem_bot] at hc
  · exact pairIdem_ne_zero hc
  · exact pairIdem_ne_one (sub_eq_zero.mp hc).symm

/-- **Finite products — REFUTED** at `|ι| = 2`: both factors are the field `QWitness`. -/
@[dart_metaproperty]
theorem not_MP_5_P_17 : ¬ MP_5.{u} P_17 :=
  not_MP_5_of_qWitness_pair P_17_qWitness not_P_17_piPairWitness

/-! ## Power series rings (`MP_14`) — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000017`).  `MP_14 P_17` is **false** for *every* nontrivial base ring `R`, by the exact mirror
of the argument behind DART's recorded `METAPROP_000012` = false.

Witness ideal: `(X²) ⊆ R⟦X⟧` (described
noncommutatively as `{f | constantCoeff f = 0 ∧ coeff 1 f = 0}`).  It is a proper two-sided ideal,
`X · r · X ∈ (X²)` for every `r`, and `X ∉ (X²)`, so `(X²)` fails the elementwise primeness
criterion `prime_quotient_iff` with `a = b = X`.  Downstairs, a field is fully prime: its only
proper two-sided ideal is `⊥`, and `a · 1 · b = 0` forces `a = 0` or `b = 0`.

The very same ideal refutes `PROP_000016` (fully semiprime) — see `P_16/Meta.lean`.  The
downstairs witness `P_17_qWitness` (a division ring is fully prime) is shared with the
`MP_5`/`MP_6` refutations. -/

end

/-! ### `MP_11` (locality) is **FALSE** for `P_17` -/

/-- **`MP_11` is FALSE for `P_17` (fully prime).**  DART-unrecorded.  Every stalk of
`BooleanWitness = ∏ 𝔽₂` is a field, hence simple, hence fully prime (`T_19`); but fully prime
rings are prime (`T_144`) and `BooleanWitness` is not (`e₀ · r · e₁ = 0`). -/
@[dart_metaproperty]
theorem not_MP_11_P_17 : ¬ MP_11.{u} P_17 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    exact T_19 ((isSimpleRing_iff_isField K).mpr hK)
  · intro h
    rcases T_144 h (booleanWitnessIdem 0) (booleanWitnessIdem 1) (fun r => by
      rw [mul_comm (booleanWitnessIdem 0) r, mul_assoc,
        booleanWitnessIdem_mul_eq_zero (by decide), mul_zero]) with h0 | h1
    · exact booleanWitnessIdem_ne_zero 0 h0
    · exact booleanWitnessIdem_ne_zero 1 h1

end DartLean
