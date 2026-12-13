module

public import DartLean.Slop.Completion.CompactCatenary

@[expose] public section

/-! # Catenary linearly compact rings are universally catenary

Linear compactness gives lower continuity of the ideal lattice. Passing to
minimal-prime quotients and then an attained separation chart reduces the
local problem to smaller dimension, or to the analytically irreducible
Noetherian case. In dimension one, power traces bound the union of the power
idealizers, which supplies the denominator bound in the argument for
algebraic valuation residues.

The valuation criterion and the separation chart transfer are related to
Bouvier, Dobbs and Fontana, *Universally catenarian integral domains*,
Corollary 6.3, and Jarboui and Jerbi, *Pullbacks and universal catenarity*,
Corollary 2.6. For lower continuity see Ánh, Herbera and Menini,
*Baer duality for commutative rings*, §1. The full argument combines the
dimension reduction and power-idealizer bound.
-/

namespace DartLean

open IsLocalRing

universe u

namespace CompactCatenary

private theorem uc_of_dimLEOne_of_isAB5Star {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [Ring.DimensionLEOne A] (hab : IsAB5Star A A) :
    IsUniversallyCatenaryRing A := by
  by_cases hn : IsNoetherianRing A
  · exact uc_of_noetherian hab
  have hm : maximalIdeal A ≠ ⊥ := fun h =>
    let _ := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h).toField
    hn (inferInstanceAs (IsNoetherianRing A))
  have hres := hasAlgebraicValuationResidues_of_isAB5Star A hab hm
  exact uc_of_algebraicValuationResidues hres fun p hp =>
    or_iff_not_imp_left.mpr fun h => IsLocalRing.eq_maximalIdeal (hp.isMaximal h)

/-- The common lower-continuous finite-dimensional form. -/
theorem uc_of_finiteDim_of_isAB5Star {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    (hab : IsAB5Star A A) (hn : ∃ n, MaximalRing.DimLE A n) : IsUniversallyCatenaryRing A :=
  uc_of_finiteDim_of_separation_transfer (fun _ _ _ _ _ => uc_of_dimLEOne_of_isAB5Star)
    (fun _ _ _ _ => uc_of_separationChart) hab hn

end CompactCatenary

/-- A catenary left linearly compact ring is universally catenary. -/
@[dart_ring_theorem]
theorem T_102107 {R : Type u} [Ring R] : P_170.left R ∧ P_131 R → P_132 R := by
  rintro ⟨hlc, hc, hcat⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hc, CompactCatenary.uc_of_catenary_of_local_cases
    (fun _ _ _ _ => CompactCatenary.uc_of_finiteDim_of_isAB5Star) ?_ hcat⟩
  exact ((p170_left_iff_isLinearlyCompact R).mp hlc).isAB5Star

/-- The right-handed formulation follows from commutativity. -/
theorem T_102107_right {R : Type u} [Ring R] : P_170.right R ∧ P_131 R → P_132 R := by
  rintro ⟨hlc, hcat⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcat.1
  exact T_102107 ⟨P_170.well_defined (RingEquiv.toOpposite R).symm hlc, hcat⟩

end DartLean
