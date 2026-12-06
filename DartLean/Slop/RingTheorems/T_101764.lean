module

public import DartLean.Slop.ChainConditions.BezoutGoldiePrimeRadicalQuotient
public import DartLean.Slop.RingProperties.P_94.Meta
public import DartLean.Slop.Divisibility.SemiperfectBezoutOre

@[expose] public section

/-! # Left Ore from left Goldie, left Bézout and right ACCP

Each semiprime left Goldie factor is left Ore by Goldie's theorem. Each
semiperfect factor is left Ore by the crossed Bézout and ACCP theorem.
Their product inherits the Ore condition.

No published source for this full implication is known. The block
reduction uses Robson, *Rings in which finitely generated right ideals are
principal*, Proc. London Math. Soc. (3) 17 (1967), 617–628, Theorems 4.1
and 4.3, with sides interchanged.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101764 : P_86.left R ∧ P_67.left R ∧ P_88.right R → P_94.left R := by
  rintro ⟨hg, hb, hacc⟩
  obtain ⟨n, A, _, e, hA⟩ := BezoutGoldieNilKernel.exists_ringEquiv_pi_of_leftGoldie hb hacc hg
  by_cases hn : Nonempty (Fin n)
  · let : Nonempty (Fin n) := hn
    refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_94 A e fun i => ?_
    obtain ⟨hb', hacc', hcases⟩ := hA i
    rcases hcases with ⟨h11, hg', _⟩ | h25
    · exact ⟨GoldieSemiprime.oreSet h11 hg'⟩
    · exact SemiperfectBezoutOre.leftOre h25 hb' hacc'
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have : Subsingleton R := e.injective.subsingleton
    exact ⟨GoldieSemiprime.oreSet (fun _ _ => Subsingleton.elim _ _)
      (T_10 (show IsNoetherianRing R from inferInstance))⟩

theorem T_101764_mirror :
    P_86.right R ∧ P_67.right R ∧ P_88.left R → P_94.right R := by
  rintro ⟨hg, hb, hacc⟩
  exact T_101764 (R := Rᵐᵒᵖ) ⟨hg, hb, RingProperty.right_op_of_left R hacc⟩

end DartLean
