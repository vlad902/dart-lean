module

public import DartLean.Slop.RingTheorems.T_102199.LocalCases
public import DartLean.Slop.RingTheorems.T_102199.ResidualFinish

@[expose] public section

/-! # Semicommutative left self-injective rings with essential left socle

Injective hulls of simple left ideals yield a family of central local factors.
In each factor, left duality and the two duo properties follow from locality,
semicommutativity, and left self-injectivity. A unit commutator forces a
chain of ideals and hence right self-injectivity. A zero commutator ideal
gives commutativity. For a nonzero proper commutator ideal, it suffices to
establish discrete linear compactness of the left regular module.
-/

namespace DartLean

open T102199

universe u

variable {R : Type u} [Ring R]

private theorem leftLinearlyCompact_of_proper_commutator [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hinj : P_80.left R) (hdual : P_91.left R)
    (hs : IsSimpleModule R (Ring.socle R)) (hsoc : P_101.left R)
    (hH0 : commutatorIdeal R ≠ ⊥) (hH1 : commutatorIdeal R ≠ ⊤) :
    P_170.left R :=
  leftLinearlyCompact_of_proper_commutator_of_residual hl hr hinj hdual hs hsoc hH0 hH1
    fun A => leftLinearlyCompact_of_residual_data hl hr A hinj hdual hs hsoc hH1

private theorem localCase [IsLocalRing R] (hsc : P_32 R) (hinj : P_80.left R)
    (hsoc : P_101.left R) : P_80.right R := by
  obtain ⟨hdual, hl, hr⟩ := dual_duo_of_local hsc hinj hsoc
  by_cases hH0 : commutatorIdeal R = ⊥
  · refine RingProperty.right_of_isMulCommutative ⟨⟨fun a b => sub_eq_zero.mp ?_⟩⟩ hinj
    have h := sub_mul_comm_mem_commutatorIdeal a b
    rwa [hH0, Ideal.mem_bot] at h
  by_cases hH1 : commutatorIdeal R = ⊤
  · have hunit : ∃ a b : R, IsUnit (a * b - b * a) := by
      by_contra! h
      exact (commutatorIdeal_ne_top_iff.mpr h) hH1
    obtain ⟨a, b, hab⟩ := hunit
    exact rightSelfInjective_of_isUnit_commutator hl hinj hdual hab
  · exact rightSelfInjective_of_leftLinearlyCompact hinj hdual
      (leftLinearlyCompact_of_proper_commutator hl hr hinj hdual
        (simple_socle_of_local hinj hsoc) hsoc hH0 hH1)

/-- A semicommutative left self-injective ring with essential left socle is
right self-injective. -/
@[dart_ring_theorem]
theorem T_102199 : P_32 R ∧ P_80.left R ∧ P_101.left R → P_80.right R :=
  fun ⟨hsc, hinj, hsoc⟩ =>
    rightSelfInjective_of_local (fun _ _ _ => localCase) hsc hinj hsoc

end DartLean
