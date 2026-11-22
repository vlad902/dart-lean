module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.Divisibility.PIRFGC

@[expose] public section

universe u

namespace DartLean

/-! # `T_100143` — a commutative principal ideal ring is FGC

**Citation** (`T_100143/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS (1999), 5.1B "Classical PIR Theorem", p. 106.

**Statement vs entry.**  Same rule; only one side of `P_66` is used (the two coincide for a
commutative ring anyway).  The proof (`isFGCRing_of_isPrincipalIdealRing`,
`DartLean/Slop/Divisibility/PIRFGC.lean`) proves the needed part of the Zariski–Samuel structure theorem:
distinct minimal primes are comaximal, `R ≅ ∏ R ⧸ pᵢ^(k+1)`, and each factor is a PID (FGC by
`T_507` + `T_503`) or an Artinian local chain ring (FGC by Kaplansky, `T_505`). -/

variable {R : Type u} [Ring R]

/-- **T_100143**: *commutative ∧ principal ideal ring (both sides) ⟹ FGC*. -/
@[dart_ring_theorem]
theorem T_100143 : P_1 R ∧ P_66.left R ∧ P_66.right R → P_168 R := by
  rintro ⟨hcomm, hpir, -⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsPrincipalIdealRing R := hpir
  exact isFGCRing_of_isPrincipalIdealRing R

end DartLean
