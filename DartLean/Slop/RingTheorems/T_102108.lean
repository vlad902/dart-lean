module

public import DartLean.Slop.RingTheorems.T_102107

@[expose] public section

/-! # Catenary dual rings are universally catenary

In a commutative dual ring annihilation is an order-reversing involution.
It takes continuity for increasing chains of ideals to lower continuity,
so the universally catenary criterion for lower-continuous ideal lattices
applies. See Ánh, Herbera and Menini, *Baer duality for commutative rings*,
§1, for the duality and lower-continuity background. No published source is known for the
implication.
-/

namespace DartLean

universe u

/-- A catenary left dual ring is universally catenary. -/
@[dart_ring_theorem]
theorem T_102108 {R : Type u} [Ring R] : P_91.left R ∧ P_131 R → P_132 R := by
  rintro ⟨hd, hc, hcat⟩
  let : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, CompactCatenary.uc_of_catenary_of_local_cases
    (fun _ _ _ _ => CompactCatenary.uc_of_finiteDim_of_isAB5Star)
    (AB5Ring.isAB5Star_of_P91 hd) hcat⟩

/-- The right-handed formulation follows from commutativity. -/
theorem T_102108_right {R : Type u} [Ring R] : P_91.right R ∧ P_131 R → P_132 R := by
  rintro ⟨hd, hcat⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcat.1
  exact T_102108 ⟨P_91.well_defined (RingEquiv.toOpposite R).symm hd, hcat⟩

end DartLean
