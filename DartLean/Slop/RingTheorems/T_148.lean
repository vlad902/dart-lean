module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000148`: "ring is strongly connected ===> ring is orthogonally finite".

If the only idempotents of `R` are `0` and `1` (`P_37`), then any family of *nonzero* orthogonal
idempotents is constantly `1`; but distinct members must multiply to `0`, forcing `1 = 0` and
hence contradicting nonzero-ness. So `R` admits no infinite orthogonal family of nonzero
idempotents (`P_39`). -/
@[dart_ring_theorem]
theorem T_148 : P_37 R → P_39 R := by
  dsimp [P_37, P_39]
  rintro h ⟨e, he, hne⟩
  have h0 : e 0 = 1 := (h _ (he.idem 0)).resolve_left (hne 0)
  have h1 : e 1 = 1 := (h _ (he.idem 1)).resolve_left (hne 1)
  have hz : e 0 * e 1 = 0 := he.ortho (by decide)
  rw [h0, h1, one_mul] at hz
  exact hne 0 (h0.trans hz)

end DartLean
