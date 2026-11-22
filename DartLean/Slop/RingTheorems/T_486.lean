module

public import DartLean.RingProperties.P_37.Def
public import DartLean.Ring
public import Mathlib.Algebra.GroupWithZero.Idempotent

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000486`: *"ring is strongly connected `<==>` has Idempotents $\{0,1\}$."* -/
@[dart_ring_theorem]
theorem T_486 : P_37 R ↔ idempotents R = {0, 1} := by
  constructor
  · intro h
    ext x
    simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨h x, ?_⟩
    rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
  · intro h x hx
    have : x ∈ idempotents R := hx
    rwa [h, Set.mem_insert_iff, Set.mem_singleton_iff] at this

end DartLean
