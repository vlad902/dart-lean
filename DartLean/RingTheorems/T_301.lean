module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_54.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_301 : P_54 R ↔ P_1 R ∧ P_2 R := by
  dsimp [P_1, P_2, P_54]
  refine ⟨fun h ↦ ?_, fun ⟨hmul, hdiv⟩ ↦ ?_⟩
  · refine ⟨⟨⟨h.mul_comm⟩⟩, h.nontrivial, fun a ha ↦ ?_⟩
    simpa [isUnit_iff_exists, h.mul_comm] using h.mul_inv_cancel ha
  · exact {
      exists_pair_ne := nontrivial_iff.mp hdiv.nontrivial,
      mul_comm x y := mul_comm' x y,
      mul_inv_cancel ha := isUnit_iff_exists_inv.mp (hdiv.forall_isUnit _ ha)
    }

end DartLean
