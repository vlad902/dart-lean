module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.Socle.Socle

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000490`: *"ring is semisimple `<==>` has Left socle $R$."* -/
@[dart_ring_theorem]
theorem T_490 : P_5 R ↔ Ring.socle R = ⊤ :=
  (socle_eq_top_iff_isSemisimpleRing R).symm

end DartLean
