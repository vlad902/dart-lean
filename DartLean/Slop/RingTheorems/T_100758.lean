module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.TorchJacobsonHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100758` — torch ∧ rad-nil ∧ Krull dimension 1 ⟹ Jacobson

**Proof.**  This project's own proof (no published source states the rule).  A torch has a unique minimal prime `P`.  In dimension `≤ 1` every prime other
than `P` is maximal, hence its own Jacobson radical, and `P = Nil(R) = J(R)` (rad-nil) is the
intersection of all maximal ideals.  The Lean proof goes through the general
`isJacobsonRing_of_krullDimLE_one` (finitely many minimal primes ∧ `dim ≤ 1` ∧ `J = Nil` ⟹
Jacobson).

**Hypotheses.**  Rad-nil is exactly what makes `P` Jacobson (`J(R) ⊋ P` whenever `R ⧸ P` is
semilocal).  The dimension bound is necessary for the conclusion: a non-maximal prime `Q ≠ P` of
a torch lies in a unique maximal ideal `M ≠ Q`, so `Q.jacobson = M ≠ Q`; and with T_100757 the
converse holds (Jacobson torch ⟹ dimension 1, and Jacobson ⟹ rad-nil).  The torch hypothesis is used only for
"finitely many minimal primes": the ring of eventually constant sequences in `ℚ` with eventual
value in `ℤ_(2)` is commutative, rad-nil and one-dimensional but not Jacobson.

The `= 1` row is the only one needed: a torch never has dimension 0 (`LOG_000535`). -/

/-- **T_100758**, uniform form: *commutative ∧ torch ∧ rad-nil ∧ Krull dimension `≤ 1` ⟹ Jacobson.* -/
theorem T_100758_le_one {R : Type u} [Ring R] (h167 : P_167 R) (h128 : P_128 R)
    (hdim : ringClassicalKrullDim R ≤ 1) : P_125 R := by
  obtain ⟨hc, htorch⟩ := h167
  obtain ⟨hc', hset⟩ := h128
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  exact ⟨hc, isJacobsonRing_of_krullDimLE_one (Torch.minimalPrimes_finite htorch)
    fun x hx => (Set.ext_iff.mp hset x).mp hx⟩

/-- **T_100758** (matching `T_100758/LOG.yaml`, side codes `0:167 ∧ 0:128 ∧ DIM_000001 = 1 ⟹
0:125`): *ring is torch AND ring is rad-nil AND has Krull dimension (classical) 1 ===> ring is
Jacobson.* -/
@[dart_ring_theorem]
theorem T_100758 {R : Type u} [Ring R] :
    P_167 R ∧ P_128 R ∧ ringClassicalKrullDim R = 1 → P_125 R :=
  fun ⟨h167, h128, hdim⟩ => T_100758_le_one h167 h128 hdim.le

end DartLean
