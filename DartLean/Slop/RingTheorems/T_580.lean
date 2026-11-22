module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_178.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000580`: "ring is simple ===> ring is subdirectly irreducible".

`P_3` is `IsSimpleRing R`, i.e. `IsSimpleOrder (TwoSidedIdeal R)`: `⊥ ≠ ⊤` and every two-sided
ideal is one of the two. `P_178` asks for a *monolith* — a nonzero two-sided ideal contained in
every nonzero two-sided ideal. Take the monolith to be `⊤` itself: it is nonzero because a simple
order is nontrivial, and every nonzero two-sided ideal `J` equals `⊤` by
`IsSimpleOrder.eq_bot_or_eq_top`, so `⊤ ≤ J` trivially.

Both properties are symmetric (`SymmetricRingProperty`), so no handedness question arises.

`P_178` is an independently stated
existential, though the content is thin: in a simple ring the lattice of two-sided ideals has
exactly two elements, so the "intersection of all nonzero ideals" is `⊤`. In the degenerate case `R = 0`,
`IsSimpleRing` already forces `⊥ ≠ ⊤`, matching `P_178`'s convention
that the zero ring is *not* subdirectly irreducible. -/
@[dart_ring_theorem]
theorem T_580 : P_3 R → P_178 R := by
  dsimp [P_3, P_178]
  intro h
  have hs := h.simple
  refine ⟨⊤, top_ne_bot, fun J hJ ↦ ?_⟩
  rcases eq_bot_or_eq_top J with rfl | rfl
  · exact absurd rfl hJ
  · exact le_rfl

end DartLean
