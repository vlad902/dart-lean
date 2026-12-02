module

public import DartLean.Slop.Radicals.HereditaryRadical
public import DartLean.Slop.RingTheorems.T_100029
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

/-! # A hereditary semiprime ring with nil radical is semiprimitive

In a left hereditary ring the nil Jacobson radical is contained in the prime radical, which
vanishes by semiprimeness. No published source for this implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101823 : P_70.left R ∧ P_11 R ∧ P_22 R → P_6 R := by
  rintro ⟨hhered, hsemiprime, hnil⟩
  apply le_antisymm _ bot_le
  intro x hx
  have hp := HereditaryRadical.mem_primeRadical_of_forall_isNilpotent_mul hhered
    (fun r => hnil (x * r) (Ideal.mul_mem_right _ _ hx))
  rw [(primeRadical_eq_bot_iff_P_11).mpr hsemiprime] at hp
  simpa using hp

/-- The right hereditary form. -/
theorem T_101823_mirror : P_70.right R ∧ P_11 R ∧ P_22 R → P_6 R :=
  fun ⟨hhered, hsemiprime, hnil⟩ => (P_6.symmetric_iff R).mpr
    (T_101823 (R := Rᵐᵒᵖ) ⟨hhered, (P_11.symmetric_iff R).mp hsemiprime,
      (P_22.symmetric_iff R).mp hnil⟩)

end DartLean
