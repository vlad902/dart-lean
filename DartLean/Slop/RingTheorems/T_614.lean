module

public import DartLean.Slop.RingTheorems.T_492
public import DartLean.Slop.RingTheorems.T_616

@[expose] public section

universe u

namespace DartLean

/-- DART `LOG_000614`: *"ring is arithmetical AND ring is local ===> ring is uniserial ring on
the right"* (no citation; `symmetric: true`).

An arithmetical ring is commutative with distributive ideal lattice (`T_492`), so this is the
commutative case of `T_616`.  Commutativity makes the side code immaterial. -/
@[dart_ring_theorem]
theorem T_614 {R : Type u} [Ring R] : P_159 R ∧ P_23 R → P_76.right R := fun ⟨h159, h23⟩ =>
  have ⟨hc, hd⟩ := T_492.mpr h159
  T_616 ⟨h23, hd.elim (RingProperty.left_iff_right_of_isMulCommutative hc).mp id⟩

end DartLean
