module

public import DartLean.Slop.Completion.LinearCompact

@[expose] public section

universe u

namespace DartLean

/-!
# Linear compactness passes to direct ring factors

Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90, Prop. 2:
a homomorphic image of a linearly compact module is linearly compact.  For a *ring* direct
product `R × S` the projection `RingHom.fst` is such a homomorphic image, but the conclusion
has to be re-read over `R` itself (the module-level `IsLinearlyCompact.of_surjective` would
only give `IsLinearlyCompact (R × S) R`).  That re-reading is what the two theorems below do,
and it is completely elementary: a system of congruences over `R` is inflated to one over
`R × S` by pulling the moduli back along `RingHom.fst`, i.e. by the ideals `I i ×ˢ ⊤`.

This is the general fact behind DART's recorded reason for `RING_000147` (`= R_145 × R_145`)
lacking `PROP_000170`: *"the ring it is a square of is not linearly compact, and l.c. is
inherited by [direct factors]"*.  (DART says "submodules"; a direct factor of a ring is not a
subring-with-1, but it *is* a quotient ring, which is the correct hypothesis — see
`IsLinearlyCompact.of_surjective` and `IsLinearlyCompact.ofRingHom_surjective`.)
-/

/-- **A direct factor of a linearly compact ring is linearly compact** (left factor). -/
theorem IsLinearlyCompact.of_prodRing_left {R S : Type u} [Ring R] [Ring S]
    (h : IsLinearlyCompact (R × S) (R × S)) : IsLinearlyCompact R R := by
  intro ι I c hfin
  obtain ⟨x, hx⟩ := h.system (fun i => Ideal.comap (RingHom.fst R S) (I i))
    (fun i => ((c i : R), (0 : S))) (fun s => by
      obtain ⟨y, hy⟩ := hfin s
      exact ⟨(y, 0), fun i hi => by simpa using hy i hi⟩)
  exact ⟨x.1, fun i => by simpa using hx i⟩

/-- **A direct factor of a linearly compact ring is linearly compact** (right factor). -/
theorem IsLinearlyCompact.of_prodRing_right {R S : Type u} [Ring R] [Ring S]
    (h : IsLinearlyCompact (R × S) (R × S)) : IsLinearlyCompact S S := by
  intro ι I c hfin
  obtain ⟨x, hx⟩ := h.system (fun i => Ideal.comap (RingHom.snd R S) (I i))
    (fun i => ((0 : R), (c i : S))) (fun s => by
      obtain ⟨y, hy⟩ := hfin s
      exact ⟨(0, y), fun i hi => by simpa using hy i hi⟩)
  exact ⟨x.2, fun i => by simpa using hx i⟩

end DartLean
