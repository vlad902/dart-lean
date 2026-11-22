module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_172.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_524 : P_173 R ∧ P_8 R ↔ P_172 R := by
  dsimp [P_8, P_172, P_173]
  constructor
  · rintro ⟨⟨hcomm, hval⟩, hdom⟩
    exact ⟨hcomm, ⟨hcomm, hval⟩, hdom⟩
  · rintro ⟨hcomm, ⟨_, hval⟩, hdom⟩
    exact ⟨⟨hcomm, hval⟩, hdom⟩

end DartLean
