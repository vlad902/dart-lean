module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Dimension.GlazGlobalDimTwo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100295` — a commutative domain of global dimension `2` is coherent

**Citation** (`T_100295/CITE.yaml`): S. Glaz, *Commutative Coherent Rings*, LNM 1371, Springer
(1989), Theorem 6.3.4 (a domain of global dimension at most two is coherent).

**Statement vs entry:** generalized.  Only the **left** global dimension is used, and only
`≤ 2` (`T_100295_le`; the values `0`, `1` are already in DaRT).  The LOG row therefore carries
`DIM_000004` on side 2 with `symmetric: false` (the mirror, right global dimension, is
`T_100295_right`; for a commutative ring the two agree).

**Proof** (`GlazDimTwo.coherent_of_globalDimension_le_two`; not the book's route through
Vasconcelos' finite-rank theorem): for a f.g. ideal `I` and `π : Rⁿ ↠ I`, `ker π` is projective
since `pd I ≤ 1`; a projective submodule of `Rⁿ` over a domain is finitely generated (dual basis
plus a finite maximal independent subset), so `I` is finitely presented. -/

variable {R : Type u} [Ring R]

/-- **T_100295, uniform form**: commutative ∧ domain ∧ left global dimension `≤ 2` ⟹ coherent (both
sides). -/
theorem T_100295_le (hcomm : P_1 R) (hdom : P_8 R) (hgl : globalDimension.{u} R ≤ 2) :
    P_87.left R ∧ P_87.right R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsDomain R := hdom
  have h : P_87.left R := GlazDimTwo.coherent_of_globalDimension_le_two hgl
  exact ⟨h, P_87.well_defined (RingEquiv.toOpposite R) h⟩

/-- **T_100295**: commutative ∧ global dimension `2` (left) ∧ domain ⟹ coherent (both sides). -/
@[dart_ring_theorem]
theorem T_100295 : P_1 R ∧ globalDimension.{u} R = 2 ∧ P_8 R → P_87.left R ∧ P_87.right R :=
  fun ⟨hcomm, hgl, hdom⟩ ↦ T_100295_le hcomm hdom hgl.le

/-- The mirror of `T_100295`: **right** global dimension `2`. -/
theorem T_100295_right :
    P_1 R ∧ globalDimension.{u} Rᵐᵒᵖ = 2 ∧ P_8 R → P_87.left R ∧ P_87.right R := by
  rintro ⟨hcomm, hgl, hdom⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine T_100295 ⟨hcomm, ?_, hdom⟩
  rw [globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite R), hgl]

end DartLean
