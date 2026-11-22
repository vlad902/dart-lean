module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Modules.CoherentRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100408` — an arithmetical reduced ring is normal

**Citation:** none (`citation: []`); no published source was identified.  It is the weakest form
of the weak-global-dimension-one case of S. Glaz, *Commutative Coherent Rings*, LNM 1371,
Springer (1989), Cor. 4.2.6.

**Proof** (`CoherentRules.valuationRing_localization_of_distrib`): the ideal lattice of every
`R_𝔭` is distributive, so `R_𝔭` (local) is a chain ring; a reduced chain ring is a domain (if
`ab = 0` and `a = rb` then `a² = r·ab = 0`), hence a valuation domain, hence integrally closed.

**Statement vs entry:** identical. -/

variable {R : Type u} [Ring R]

/-- **T_100408**: arithmetical ∧ reduced ⟹ normal. -/
@[dart_ring_theorem]
theorem T_100408 : P_159 R ∧ P_10 R → P_118 R := by
  rintro ⟨⟨hcomm, hd⟩, hred⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsReduced R := hred
  refine ⟨hcomm, fun p _ ↦ ?_⟩
  obtain ⟨_, _⟩ := CoherentRules.valuationRing_localization_of_distrib hd p
  exact ⟨inferInstance, inferInstance⟩

end DartLean
