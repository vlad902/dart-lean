module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.ZMod.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

-- `RING_000179` is $\prod_{i=1}^\infty \mathbb Z/(2^i)$, i.e. componentwise `ZMod 2, ZMod 4,
-- ZMod 8, ...` (using `0`-indexing: coordinate `i` is `ZMod (2^(i+1))`).
@[implicit_reducible]
def R_179 := (∀ i : ℕ, ZMod (2 ^ (i + 1)))

instance : CommRing R_179 := by unfold R_179; infer_instance

instance : Nontrivial R_179 :=
  haveI : Fact (1 < 2 ^ (0 + 1)) := ⟨by decide⟩
  (Pi.evalRingHom (fun i : ℕ => ZMod (2 ^ (i + 1))) 0).domain_nontrivial

-- DART records no dimensions/subsets for `RING_000179` that map onto this repo's helper
-- `abbrev`s (`units`/`zeroDivisors`/`idempotents`/`nilpotents`) — only "Right/Left socle", which
-- has no counterpart here — so no `R_179_card_eq`/`R_179_krullDim_eq`/etc. lemmas are added.

attribute [dart_ring] R_179

end DartLean
