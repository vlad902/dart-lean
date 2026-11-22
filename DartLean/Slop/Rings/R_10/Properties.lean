module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_10.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.Distributive.PreValuationDistributive

@[expose] public section

/-! # `R_10`: ring-property facts

Proofs of `P_m` facts about `R_10` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") holds for `RING_000010`.** -/
@[dart_ring_property]
theorem P_1_R_10 (prm : R_10.Param) : P_1 (R_10 prm) := by
  dsimp [P_1]
  infer_instance

end

section

/-- `R_10 = ZMod (p ^ k)` is **not** reduced (`PROP_000010`): `p` is a nonzero nilpotent
element, since `p ^ k = 0` but `p < p ^ k` (as `k > 1`), so `p ≠ 0`. -/
@[dart_ring_property]
theorem not_P_10_R_10 (prm : R_10.Param) : ¬ P_10 (R_10 prm) := by
  have hne : NeZero (prm.p ^ prm.k) := ⟨pow_ne_zero prm.k prm.prime.pos.ne'⟩
  intro hred
  have hnilp : ((prm.p : R_10 prm)) ^ prm.k = 0 := by
    change ((prm.p : ℕ) : ZMod (prm.p ^ prm.k)) ^ prm.k = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hz : ((prm.p : ℕ) : R_10 prm) = 0 := hred.eq_zero _ ⟨prm.k, hnilp⟩
  have hdvd : prm.p ^ prm.k ∣ prm.p := by
    change (prm.p : ZMod (prm.p ^ prm.k)) = 0 at hz
    exact (ZMod.natCast_eq_zero_iff prm.p (prm.p ^ prm.k)).mp hz
  have hlt : prm.p < prm.p ^ prm.k := by
    calc prm.p = prm.p ^ 1 := (pow_one _).symm
    _ < prm.p ^ prm.k := Nat.pow_lt_pow_right prm.prime.one_lt prm.one_lt_k
  exact absurd (Nat.le_of_dvd prm.prime.pos hdvd) (not_le.mpr hlt)

end

section

/-- **`RING_000010` is finite (`PROP_000043`).**  `ℤ/(pᵏ)` for a prime `p` and `k > 1`. -/
@[dart_ring_property]
theorem P_43_R_10 (prm : R_10.Param) : P_43 (R_10 prm) := by
  dsimp [P_43, R_10]
  infer_instance

end

section

/-! ## `R_10 = ZMod (p ^ k)` is uniserial (`PROP_000076`)

DaRT records `PROP_000076` for `RING_000010` as `has_on_left = true` and `has_on_right = true`,
both `origin = input`.  `R_10` is commutative, so the right cell is transported from the left one
by `RingProperty.right_of_isMulCommutative`; both are still stated and named as separate
theorems/cells, per convention.

The left cell reuses `DartLean/Slop/Distributive/PreValuationDistributive.lean`, which already supplies
`preValuationRing_zmod_pow` (`ZMod (p ^ k)` is a chain ring) and `P_76_left_of_preValuationRing`
(a commutative `PreValuationRing` satisfies `PROP_000076`) for exactly this family. -/

@[dart_ring_property]
theorem P_76_left_R_10 (prm : R_10.Param) : P_76.left (R_10 prm) := by
  have : PreValuationRing (R_10 prm) := preValuationRing_zmod_pow prm.prime prm.k
  exact P_76_left_of_preValuationRing (R_10 prm)

@[dart_ring_property]
theorem P_76_right_R_10 (prm : R_10.Param) : P_76.right (R_10 prm) :=
  RingProperty.right_of_isMulCommutative inferInstance (P_76_left_R_10 prm)

end

end DartLean
