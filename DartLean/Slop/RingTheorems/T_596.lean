module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

open ExcellenceRulesBasic

/-- DART `LOG_000596`: *"ring is regular `===>` ring is J-1."*

No citation (`citation: []`).  By definition every `R_p` of a regular ring is a regular local
ring, so the regular locus is all of `Spec R`, which is open. -/
@[dart_ring_theorem]
theorem T_596 {R : Type u} [Ring R] : P_116 R → P_141 R := by
  rintro ⟨hc, hreg⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, isOpen_regularLocus_of_isRegularRing R⟩

end DartLean
