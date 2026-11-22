module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

open ExcellenceRulesBasic

/-- **T_100384** (not a DaRT `LOG` id; the proposed row is `T_100384/LOG.yaml`): *"ring is
commutative AND ring is von Neumann regular `===>` ring is J-1."*

No published source (`citation: []`).  Every `R_p` is a field
(`isField_localization_of_isVonNeumannRegular`: `x/1 ∈ 𝔪` and `x = x y x` give
`x (1 - y x) = 0` with `1 - y x` a unit), hence a regular local ring, so the regular locus is all
of `Spec R`.  Statement identical to the entry. -/
@[dart_ring_theorem]
theorem T_100384 {R : Type u} [Ring R] (h : P_1 R ∧ P_14 R) : P_141 R := by
  obtain ⟨hc, hvnr⟩ := h
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc', isOpen_regularLocus_of_forall R fun p _ =>
    isRegularLocalRing_of_isField (isField_localization_of_isVonNeumannRegular hvnr p)⟩

end DartLean
