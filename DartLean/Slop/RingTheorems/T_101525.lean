module

public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.Excellence.J2NilradicalNilpotent

@[expose] public section

/-! # A J-2 ring with nil Jacobson radical has nilpotent Jacobson radical

J-2 (`P_134`) is a property of commutative rings.  Every commutative J-2 ring has nilpotent
nilradical (`J2Nilpotent.isNilpotent_nilradical`), and a nil Jacobson radical lies in the
nilradical, so it is nilpotent.

Citation: none.  No Noetherian hypothesis is assumed; standard references on J-2 rings work
over Noetherian rings, where the conclusion is immediate. -/

universe u

namespace DartLean

/-- **`T_101525`**: *ring is J-2 AND ring is nil radical ===> ring is nilpotent radical.* -/
@[dart_ring_theorem]
theorem T_101525 {R : Type u} [Ring R] : P_134 R ∧ P_22 R → P_21 R := by
  rintro ⟨⟨hc, hJ⟩, hnil⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨n, hn⟩ := J2Nilpotent.isNilpotent_nilradical hJ
  refine ⟨n, le_bot_iff.mp ?_⟩
  rw [← Ideal.zero_eq_bot, ← hn]
  exact Ideal.pow_right_mono (fun x hx => mem_nilradical.mpr (hnil x hx)) n

end DartLean
