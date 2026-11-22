module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_37.Def

import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000098`: a local ring is "strongly connected", i.e. its only idempotents are `0` and `1`
(`P_23 ⟹ P_37`).

Mathlib has `Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing`
(idempotent *ideals* of a Noetherian commutative local ring), but nothing about idempotent
*elements* of a general local ring; TauCeti supplies that noncommutative case directly
(`IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`).

This holds for an arbitrary, possibly noncommutative, local
ring. -/
@[dart_ring_theorem]
theorem T_98 : P_23 R → P_37 R := by
  dsimp [P_23, P_37]
  intro h e he
  have _ : IsLocalRing R := h
  exact IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he

end DartLean
