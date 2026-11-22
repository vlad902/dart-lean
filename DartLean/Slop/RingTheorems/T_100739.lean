module

public import DartLean.Slop.FPF.FPFSameSideOre
public import DartLean.Slop.RingTheorems.T_100737

@[expose] public section

universe u

namespace DartLean

/-! # `T_100739` — a semiprime PI right FPF ring is Ore on both sides

**Sources.**  D. Herbera, P. Menal, *On rings whose finitely generated faithful modules are
generators*, J. Algebra 122 (1989) 425–438, **Proposition 1.8** (`T_100739/CITE.yaml`): for a
semiprime right FPF PI ring, `Q = Q^r_max(R)` is the central localization `R_C` (`C` = regular
central elements), so every element of `Q` is `r c⁻¹ = c⁻¹ r` and the regular elements (units of
the regular ring `Q`) satisfy the Ore condition on both sides.  Also W. D. Burgess, *On nonsingular
right FPF rings*, Comm. Algebra 12 (14) (1984) 1729–1750, **Proposition 1.9** (`CITE_2.yaml`):
the Pierce stalks are prime PI rings, so `Q^l_cl(R_x) = Q^r_cl(R_x)`.

**Proof here** (`DartLean/Slop/FPF/FPFSameSideOre.lean`; neither Posner's theorem nor central
localization).  The side "right FPF ⟹ left Ore" is `T_100737`.  For the same side, work
left-handed (`B` left FPF, `Q = Qˡ_max(B)`): by `FPFSameSideOre.P_94_left_of_stalkOre` it suffices
that the image `A` of `B` in each Pierce stalk `S = Q / I_𝔪` (a semisimple ring) satisfies the left
Ore condition for denominators that are units of `S`.  `A` is semiprime (Burgess, Lemma 1.1) and PI
(a quotient of `B`); being a subring of the Noetherian ring `S` it has the ACC on left
annihilators; a semiprime PI ring with ACC on annihilators has finite left uniform dimension
(`PIRules.P_85_left_of_accAnn`); so `A` is left Goldie and Goldie's theorem gives the Ore
condition (`FPFSameSideOre.stalkOre_of_P_51`).  The left fractions on the stalks are glued over the
Pierce spectrum.
-/

variable {R : Type u} [Ring R]

/-- Left-handed core of **T_100739**: a semiprime PI left FPF ring is left Ore. -/
theorem P_94_left_of_P_11_of_P_51_of_P_79_left (h11 : P_11 R) (h51 : P_51 R)
    (h79 : P_79.{u}.left R) : P_94.left R :=
  FPFSameSideOre.P_94_left_of_stalkOre h11 h79 fun 𝔪 h𝔪 =>
    have := h𝔪.isPrime
    FPFSameSideOre.stalkOre_of_P_51 𝔪 h11 h79 h51

/-- **T_100739**: semiprime ∧ PI ∧ right FPF ⟹ Ore on both sides. -/
@[dart_ring_theorem]
theorem T_100739 : P_79.{u}.right R ∧ P_11 R ∧ P_51 R → P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h11, h51⟩ =>
    ⟨T_100737 ⟨h79, h11⟩, P_94_left_of_P_11_of_P_51_of_P_79_left (R := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11)
      ((SymmetricRingProperty.symmetric_iff' R P_51).mp h51) h79⟩

/-- Mirror of **T_100739**: semiprime ∧ PI ∧ left FPF ⟹ Ore on both sides. -/
theorem T_100739_left : P_79.{u}.left R ∧ P_11 R ∧ P_51 R → P_94.left R ∧ P_94.right R :=
  fun ⟨h79, h11, h51⟩ =>
    ⟨P_94_left_of_P_11_of_P_51_of_P_79_left h11 h51 h79, T_100737_right ⟨h79, h11⟩⟩

end DartLean
