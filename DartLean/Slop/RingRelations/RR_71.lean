module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.RegularRepresentation
public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Rings.R_25.Dimension

@[expose] public section

namespace DartLean

noncomputable instance RR_71.algebra : Algebra (ZMod 2) R_25 :=
  inferInstanceAs (Algebra (ZMod 2) (MonoidAlgebra (ZMod 2) (QuaternionGroup 2)))

/-- `RINGRELATION_000071`: `RING_000025` (`𝔽₂[Q₈]`) `SUBRING_OF` `RING_000011` (`Mₙ(F₂)`).
DaRT's `RING_000011` is the family `Mₙ(F₂)`; the regular representation embeds `R_25` in
`Mₙ(F₂)` for `n = dim_{F₂} R_25 = 8`, the concrete member it is stated for. Cardinality rules
out every `n` with `n² < 8`; whether a smaller `n` works depends on the ring.
The embedding is the left regular representation (`RegularRepresentation`). -/
@[dart_ring_rel]
theorem RR_71 : SubringOf R_25 (R_11 ⟨8, by norm_num⟩) :=
  RegularRepresentation.exists_injective_matrix_of_natCard (K := ZMod 2) (A := R_25) (n := 8)
    (by rw [Nat.card, R_25_card_eq]; norm_num)

end DartLean
