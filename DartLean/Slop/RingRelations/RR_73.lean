module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.RegularRepresentation
public import DartLean.Slop.Rings.R_11.Def
public import DartLean.Slop.Rings.R_23.Def

@[expose] public section

namespace DartLean

noncomputable instance RR_73.algebra : Algebra (ZMod 2) R_23 :=
  inferInstanceAs (Algebra (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ I_23))

instance RR_73.finite : Finite R_23 := Finite.of_equiv _ coordEquiv_23

/-- `RINGRELATION_000073`: `RING_000023` (`𝔽₂[x,y]/(x,y)²`) `SUBRING_OF` `RING_000011` (`Mₙ(F₂)`).
DaRT's `RING_000011` is the family `Mₙ(F₂)`; the regular representation embeds `R_23` in
`Mₙ(F₂)` for `n = dim_{F₂} R_23 = 3`, the concrete member it is stated for. Cardinality rules
out every `n` with `n² < 3`; whether a smaller `n` works depends on the ring.
The embedding is the left regular representation (`RegularRepresentation`). -/
@[dart_ring_rel]
theorem RR_73 : SubringOf R_23 (R_11 ⟨3, by norm_num⟩) :=
  RegularRepresentation.exists_injective_matrix_of_natCard (K := ZMod 2) (A := R_23) (n := 3)
    (by rw [← Nat.card_congr coordEquiv_23]; simp)

end DartLean
