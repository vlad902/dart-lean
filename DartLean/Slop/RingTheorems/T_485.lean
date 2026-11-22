module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Ring

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000485`: *"ring is reduced `<==>` has Nilpotents $\{0\}$."* -/
@[dart_ring_theorem]
theorem T_485 : P_10 R ↔ nilpotents R = {0} := by
  constructor
  · intro h
    ext x
    simp only [nilpotents, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨h.eq_zero x, fun hx => hx ▸ IsNilpotent.zero⟩
  · intro h
    refine ⟨fun x hx => ?_⟩
    have : x ∈ nilpotents R := hx
    rwa [h, Set.mem_singleton_iff] at this

end DartLean
