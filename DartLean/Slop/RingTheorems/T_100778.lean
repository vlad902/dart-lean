module

public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100778` — left principal ideal ring ∧ left co-Hopfian ⟹ left Artinian

**Citation.**  None; own proof.

**Proof** (`PIRBlocks.isArtinianRing_of_P_83`).  `P_83.left` says: every `x` with zero left
annihilator is a unit.  Let `N` be the prime radical: nilpotent (Levitzki), and `B = R ⧸ N` is a
semiprime left Noetherian ring.  Let `ā` be regular in `B` and write `R a + N = R c` (left PIR),
`c = s a + n`, `a = t c`.
1. `t̄ s̄ ā = ā` gives `t̄ s̄ = 1`; `x ↦ x s̄` is then a surjective endomorphism of the Noetherian
   module `B`, hence injective, so `x̄ c̄ = 0` forces `x ∈ N`.
2. `y ↦ y c` is a surjective endomorphism of the Noetherian module `N` (`N ⊆ R c`), hence
   injective; with step 1 the left annihilator of `c` is zero, so `c` is a unit.
3. Then `R a + N = R`, `r̄ ā = 1`, and regularity of `ā` gives `ā r̄ = 1`.
So every regular element of `B` is a unit, and `B` is semisimple (Goldie's theorem in the case
`Q = B`).  `R` is semiprimary and left Noetherian, hence left Artinian (Hopkins–Levitzki).

Left Noetherian alone does not suffice: `ℚ[x,y]_(x,y) ⧸ (x², xy)` is Noetherian and co-Hopfian
but not Artinian; only "`R a + N` is principal for every `a`" is used beyond left Noetherian.  The
converse (left Artinian ⟹ left co-Hopfian) holds in general, so under left PIR the two coincide. -/

variable {R : Type u} [Ring R]

/-- **T_100778** (matching `T_100778/LOG.yaml`, side codes `2:66 ∧ 2:83 ⟹ 2:63`): *a left principal
ideal ring that is left co-Hopfian is left Artinian.* -/
@[dart_ring_theorem]
theorem T_100778 : P_66.left R ∧ P_83.left R → P_63.left R := fun ⟨h66, h83⟩ =>
  have : IsPrincipalIdealRing R := h66
  PIRBlocks.isArtinianRing_of_P_83 h83

/-- **T_100778, mirror** (side codes `3:66 ∧ 3:83 ⟹ 3:63`): `T_100778` at `Rᵐᵒᵖ`. -/
theorem T_100778_right : P_66.right R ∧ P_83.right R → P_63.right R :=
  T_100778 (R := Rᵐᵒᵖ)

end DartLean
