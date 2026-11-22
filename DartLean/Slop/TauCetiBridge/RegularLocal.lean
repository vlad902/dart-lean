module

public import DartLean.Slop.RingProperties.P_118.Def
public import TauCeti.RingTheory.SerreCondition.Normal
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Bridges between TauCeti and DART/vendored-PR notions of normality

* `P_118_iff_serre`: for a Noetherian commutative ring, `P_118` (normal) is Serre's `(R₁) + (S₂)`.
-/

universe u

namespace DartLean

/-- **Serre's criterion for normality** (Stacks 031S), stated for `P_118`. -/
theorem P_118_iff_serre (R : Type u) [CommRing R] [IsNoetherianRing R] :
    P_118 R ↔ Ring.SatisfiesSerreR 1 R ∧ Module.SatisfiesSerreS 2 R R := by
  rw [← TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨inferInstance, h⟩⟩

end DartLean
