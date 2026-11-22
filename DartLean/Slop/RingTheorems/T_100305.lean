module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_137.Def
public import DartLean.Slop.CommutativeAlgebra.AnalyticallyUnramified

@[expose] public section

universe u

namespace DartLean

/-! # `T_100305` — a Noetherian analytically unramified local domain is N-1 (Rees)

**Citation** (`T_100305/CITE.yaml`): The Stacks Project, Algebra, Lemma 10.162.10(5)
([032Y](https://stacks.math.columbia.edu/tag/032Y)), due to Rees: a Noetherian local domain with
reduced completion is N-1.

**Statement vs entry:** same row (`local` is redundant, `P_120` contains it; only left Noetherian
is used).  The mathematics is `finite_integralClosure_of_isReduced_localCompletion`
(`DartLean/Slop/CommutativeAlgebra/AnalyticallyUnramified.lean`); this file only unfolds the properties. -/

variable {R : Type u} [Ring R]

/-- **T_100305**: Noetherian (both sides) ∧ local ∧ domain ∧ analytically unramified ⟹ N-1. -/
@[dart_ring_theorem]
theorem T_100305 : (P_64.left R ∧ P_64.right R) ∧ P_23 R ∧ P_8 R ∧ P_120 R → P_137 R := by
  rintro ⟨⟨hnoeth, -⟩, -, hdom, hcomm, hloc, hred⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hnoeth
  have : IsDomain R := hdom
  exact ⟨hcomm, hdom, finite_integralClosure_of_isReduced_localCompletion hred _⟩

end DartLean
