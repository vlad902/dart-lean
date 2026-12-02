module

public import DartLean.Slop.RingTheorems.T_101746

@[expose] public section

universe u

namespace DartLean

/-! # Simple injectivity and semi-Artinianity give opposite-side semi-Noetherianity

Simple injectivity implies mininjectivity. The proof uses the extension criterion in
Nicholson and Yousif, *Mininjective rings* (1997), Lemma 1.1, to extract a simple quotient
of each nonzero right ideal from a simple layer above its left annihilator. The literature
search found the criterion but no source giving the semi-Noetherianity conclusion.
-/

variable {R : Type u} [Ring R]

/-- A left simple-injective left semi-Artinian ring is right semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_101747 : P_107.left R ∧ P_177.left R → P_176.right R :=
  fun ⟨hs, hsa⟩ => MinInjKasch.semiNoetherian_right (MinInjKasch.minInjective_of_P_107 hs) hsa

/-- The opposite-ring form of `T_101747`. -/
theorem T_101747_mirror : P_107.right R ∧ P_177.right R → P_176.left R :=
  fun ⟨hs, hsa⟩ => (RingProperty.left_iff_right_op R).mpr (T_101747 ⟨hs, hsa⟩)

end DartLean
