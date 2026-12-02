module

public import DartLean.Slop.RingTheorems.T_101750

/-! # Right FI-injective, left semi-Artinian rings are semiregular and right max

The cyclic separation and interpolation argument also applies when the FI-injectivity
and semi-Artinian hypotheses are on opposite sides. The side of the latter hypothesis
determines which max condition lifts through the Jacobson radical. No published statement of this
implication is known.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Right FI-injectivity and left semi-Artinianness imply semiregularity and right max. -/
@[dart_ring_theorem]
theorem T_101751 : P_108.right R ∧ P_177.left R → P_50 R ∧ P_148.right R := by
  rintro ⟨hfi, hsa⟩
  obtain ⟨h50, hmax⟩ := FISemiArtinian.leftFI_rightSA hfi
    (P_177.well_defined (RingEquiv.opOp R) hsa)
  exact ⟨(SymmetricRingProperty.symmetric_iff R P_50).mpr h50, hmax⟩

/-- Left FI-injectivity and right semi-Artinianness imply semiregularity and left max. -/
theorem T_101751_mirror : P_108.left R ∧ P_177.right R → P_50 R ∧ P_148.left R :=
  fun ⟨hfi, hsa⟩ => FISemiArtinian.leftFI_rightSA hfi hsa

end DartLean
