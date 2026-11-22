module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.RegularRepresentation
public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Rings.R_157.Dimension

@[expose] public section

namespace DartLean


/-- `RINGRELATION_000068`: `RING_000157` (`𝔽₂[S₄]`) `SUBRING_OF` `RING_000011` (`Mₙ(F₂)`).
DaRT's `RING_000011` is the family `Mₙ(F₂)`; the regular representation embeds `R_157` in
`Mₙ(F₂)` for `n = dim_{F₂} R_157 = 24`, the concrete member it is stated for. Cardinality rules
out every `n` with `n² < 24`; whether a smaller `n` works depends on the ring.
The embedding is the left regular representation (`RegularRepresentation`). -/
@[dart_ring_rel]
theorem RR_68 : SubringOf R_157 (R_11 ⟨24, by norm_num⟩) :=
  RegularRepresentation.exists_injective_matrix_of_natCard (K := ZMod 2) (A := R_157) (n := 24)
    (by rw [Nat.card, R_157_card_eq]; norm_num)

end DartLean
