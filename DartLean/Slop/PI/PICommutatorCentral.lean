module

public import DartLean.Slop.RingProperties.P_51.Def
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

namespace P51

open MonoidAlgebra

/-! # The nested-commutator identity `[[x₀, x₁], x₂]`

A **Lie nilpotent ring of index `2`** — one in which every commutator is central — is a PI ring,
by the degree-`3` identity

  `[[x₀, x₁], x₂] = x₀x₁x₂ - x₁x₀x₂ - x₂x₀x₁ + x₂x₁x₀`.

The polynomial is monic in the sense of `P_51`: all four of its words have length `3`, and the
coefficient at `x₀x₁x₂` is `1`.

This is the companion of `P51.P_51_of_commutator_listProd` (a vanishing *product* of commutators);
neither implies the other.  The archetype for the nested version is the Grassmann algebra
(`RING_000159`), whose DART reason reads *"It satisfies the commutator identity `[X, [Y, Z]] = 0`
for all `X, Y, Z`"*. -/

/-- The nested commutator `[[x₀, x₁], x₂]` as an element of `ℤ⟨x₀, x₁, x₂⟩`. -/
noncomputable def nestedComm : FreeIntAlgebra 3 :=
  single (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2) (1 : ℤ)
    - single (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 2) (1 : ℤ)
    - single (FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1) (1 : ℤ)
    + single (FreeMonoid.of 2 * FreeMonoid.of 1 * FreeMonoid.of 0) (1 : ℤ)

theorem coeff_nestedComm :
    nestedComm.coeff (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2) = 1 := by
  have h1 : (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 2 : FreeMonoid (Fin 3))
      ≠ FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 :=
    fun h => absurd (congrArg FreeMonoid.toList h) (by decide)
  have h2 : (FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1 : FreeMonoid (Fin 3))
      ≠ FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 :=
    fun h => absurd (congrArg FreeMonoid.toList h) (by decide)
  have h3 : (FreeMonoid.of 2 * FreeMonoid.of 1 * FreeMonoid.of 0 : FreeMonoid (Fin 3))
      ≠ FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 :=
    fun h => absurd (congrArg FreeMonoid.toList h) (by decide)
  simp [nestedComm, MonoidAlgebra.coeff_single, h1, h2, h3]

theorem nestedComm_monic :
    ∀ v ∈ nestedComm.coeff.support,
      v.toList.length ≤ (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 :
        FreeMonoid (Fin 3)).toList.length := by
  intro v hv
  rw [Finsupp.mem_support_iff] at hv
  by_cases ha : v = FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2
  · subst ha; exact le_rfl
  by_cases hb : v = FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 2
  · subst hb; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  by_cases hc : v = FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1
  · subst hc; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  by_cases hd : v = FreeMonoid.of 2 * FreeMonoid.of 1 * FreeMonoid.of 0
  · subst hd; simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  · exact absurd (by simp [nestedComm, MonoidAlgebra.coeff_single, Ne.symm ha, Ne.symm hb,
      Ne.symm hc, Ne.symm hd]) hv

theorem evalPI_nestedComm {R : Type u} [Ring R] (r : Fin 3 → R) :
    evalPI r nestedComm
      = r 0 * r 1 * r 2 - r 1 * r 0 * r 2 - r 2 * r 0 * r 1 + r 2 * r 1 * r 0 := by
  simp [nestedComm, evalPI, MonoidAlgebra.lift_single, FreeMonoid.lift_apply, mul_assoc]

/-- **A ring in which every commutator is central is a PI ring**, via `[[x₀, x₁], x₂]`. -/
theorem P_51_of_commutator_central {R : Type u} [Ring R]
    (h : ∀ x y z : R, (x * y - y * x) * z = z * (x * y - y * x)) : P_51 R := by
  refine ⟨3, nestedComm, ⟨_, coeff_nestedComm, nestedComm_monic⟩, fun r => ?_⟩
  rw [evalPI_nestedComm]
  have hc := h (r 0) (r 1) (r 2)
  have hL : (r 0 * r 1 - r 1 * r 0) * r 2 = r 0 * r 1 * r 2 - r 1 * r 0 * r 2 := by noncomm_ring
  have hR : r 2 * (r 0 * r 1 - r 1 * r 0) = r 2 * r 0 * r 1 - r 2 * r 1 * r 0 := by noncomm_ring
  rw [hL, hR] at hc
  have h0 : (r 0 * r 1 * r 2 - r 1 * r 0 * r 2) - (r 2 * r 0 * r 1 - r 2 * r 1 * r 0) = 0 :=
    sub_eq_zero.mpr hc
  rw [show r 0 * r 1 * r 2 - r 1 * r 0 * r 2 - r 2 * r 0 * r 1 + r 2 * r 1 * r 0
      = (r 0 * r 1 * r 2 - r 1 * r 0 * r 2) - (r 2 * r 0 * r 1 - r 2 * r 1 * r 0) from by abel,
    h0]

end P51

end DartLean
