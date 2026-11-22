module

public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_57.Def
public import DartLean.RingProperties.P_152.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100570` — Boolean ∧ field ⟹ quadratically closed field

**Proof.**  In a Boolean ring `x = x * x` for every `x`, so every element is a square.  (The only
Boolean field is `𝔽₂`; DaRT already derives `Boolean ∧ field ⟹ finite`, `⟹ perfect field`, so no
stronger conclusion is new.)  Elementary.
-/

variable {R : Type u} [Ring R]

/-- **T_100570**: *Boolean ∧ field ⟹ quadratically closed field.* -/
@[dart_ring_theorem]
theorem T_100570 : P_152 R ∧ P_54 R → P_57 R := by
  rintro ⟨h152, hf⟩
  exact ⟨hf, fun x => ⟨x, (h152 x).symm⟩⟩

end DartLean
