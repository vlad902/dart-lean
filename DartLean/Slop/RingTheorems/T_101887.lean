module

public import DartLean.Slop.Injectivity.ReversibleMininjective
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

open RevMin

variable {R : Type u} [Ring R]

/-! # `T_101887`: a reversible ring with simple left socle is right mininjective

*"ring is reversible AND ring is simple socle on the left ===> ring is mininjective on the
right"* (`T_101887/LOG.yaml`, side codes `0:35 ∧ 2:98 ⟹ 3:179`).

**Proof.**  If `R` is not right mininjective, `RevMin.exists_setup` gives simple left ideals
`Rk ≠ Ry`.  Both lie in the left socle, which is simple, so both equal it: `Rk = Ry`,
contradicting `y ∉ Rk`. -/

@[dart_ring_theorem]
theorem T_101887 : P_35 R ∧ P_98.left R → P_179.right R := by
  rintro ⟨h35, h98⟩
  by_contra hn
  obtain ⟨k, y, h⟩ := exists_setup h35 hn
  have hsoc : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp h98
  rw [socle_eq_sSup_atoms] at hsoc
  exact false_of_atom_ge h hsoc (le_sSup (atom_k h)) (le_sSup (atom_y h))

end DartLean
