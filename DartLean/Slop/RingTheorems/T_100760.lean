module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_128.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.TorchJacobsonHelpers
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100760` — principal ideal ring ∧ rad-nil ⟹ Jacobson (commutative)

`T_100760/LOG.yaml`: "ring is principal ideal ring on the left AND ring is rad-nil ===> ring is
Jacobson" (rad-nil is commutative-only, so `R` is commutative, `T_101289_6`).

**Proof.**  This project's own proof (no published source states the rule; the structure theorem for principal ideal rings, Zariski–Samuel, *Commutative
Algebra* I, Ch. IV §15 Theorem 33, gives another route).  A commutative principal ideal ring is
Noetherian of dimension `≤ 1`, so it suffices that a commutative ring with finitely many minimal
primes, dimension `≤ 1` and `J(R) = Nil(R)` is Jacobson (`isJacobsonRing_of_krullDimLE_one`).
Maximal primes are their own Jacobson radical.  For a minimal prime `p` and `y ∈ p.jacobson ∖ p`,
pick `x ∉ p` in all other minimal primes: every maximal ideal contains `x` or `y`, so `x * y` is
in `J(R) = Nil(R) ⊆ p`, a contradiction.

**Strengthening.**  `LOG_2.yaml` replaces "principal ideal ring" by "Noetherian ∧ Krull
dimension 1" (the dimension-0 case is already covered, a zero-dimensional commutative ring being
Jacobson).  DaRT's engine cannot derive `dim ≤ 1` from "principal ideal ring", so the PIR row is
kept as well.  Finiteness of the minimal primes cannot be dropped: the ring of eventually constant
sequences in `ℚ` with eventual value in `ℤ_(2)` is reduced, one-dimensional and semiprimitive but
not Jacobson. -/

/-- **A commutative Noetherian ring of Krull dimension `≤ 1` with `J(R) = Nil(R)` is Jacobson.** -/
theorem isJacobsonRing_of_isNoetherianRing_of_krullDimLE_one {R : Type u} [CommRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    (hJ : ∀ x : R, x ∈ Ring.jacobson R → IsNilpotent x) : IsJacobsonRing R :=
  isJacobsonRing_of_krullDimLE_one (minimalPrimes.finite_of_isNoetherianRing R) hJ

/-- **T_100760** (matching `T_100760/LOG.yaml`, side codes `2:66 ∧ 0:128 ⟹ 0:125`):
*principal ideal ring (left) ∧ rad-nil ⟹ Jacobson.* -/
@[dart_ring_theorem]
theorem T_100760 {R : Type u} [Ring R] : P_66.left R ∧ P_128 R → P_125 R := by
  rintro ⟨h66, ⟨hc, hset⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsPrincipalIdealRing R := h66
  exact ⟨hc, isJacobsonRing_of_isNoetherianRing_of_krullDimLE_one
    fun x hx => (Set.ext_iff.mp hset x).mp hx⟩

/-- **T_100760, generalized row** (matching `T_100760/LOG_2.yaml`, side codes
`2:64 ∧ 0:128 ∧ DIM_000001 = 1 ⟹ 0:125`): *Noetherian (left) ∧ rad-nil ∧ Krull dimension
(classical) 1 ⟹ Jacobson.*  Proved for dimension `≤ 1`. -/
theorem T_100760_2_le_one {R : Type u} [Ring R] (h64 : P_64.left R) (h128 : P_128 R)
    (hdim : ringClassicalKrullDim R ≤ 1) : P_125 R := by
  obtain ⟨hc, hset⟩ := h128
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := h64
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  exact ⟨hc, isJacobsonRing_of_isNoetherianRing_of_krullDimLE_one
    fun x hx => (Set.ext_iff.mp hset x).mp hx⟩

/-- **T_100760, generalized row** (`T_100760/LOG_2.yaml`): "ring is Noetherian on the left AND
ring is rad-nil AND has Krull dimension (classical) 1 ===> ring is Jacobson". -/
@[dart_ring_theorem]
theorem T_100760_2 {R : Type u} [Ring R] :
    P_64.left R ∧ P_128 R ∧ ringClassicalKrullDim R = 1 → P_125 R :=
  fun ⟨h64, h128, hdim⟩ => T_100760_2_le_one h64 h128 hdim.le

end DartLean
