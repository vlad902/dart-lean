module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.RegularRepresentation
public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Rings.R_24.Basis

@[expose] public section

namespace DartLean


/-- `RINGRELATION_000070`: `RING_000024` (reversible non-symmetric ring) `SUBRING_OF` `RING_000011` (`Mₙ(F₂)`).
DaRT's `RING_000011` is the family `Mₙ(F₂)`; the regular representation embeds `R_24` in
`Mₙ(F₂)` for `n = dim_{F₂} R_24 = 13`, the concrete member it is stated for. Cardinality rules
out every `n` with `n² < 13`; whether a smaller `n` works depends on the ring.
The embedding is the left regular representation (`RegularRepresentation`). -/
@[dart_ring_rel]
theorem RR_70 : SubringOf R_24 (R_11 ⟨13, by norm_num⟩) :=
  RegularRepresentation.exists_injective_matrix_of_natCard (K := ZMod 2) (A := R_24) (n := 13)
    (by rw [← Nat.card_congr R_24.basisEquiv]; simp)

end DartLean
