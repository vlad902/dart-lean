module

public import DartLean.Slop.INAnnihilatorStructureHelpers

/-!
# `T_101917` — ACC on left and right annihilators ∧ right IN ⟹ left mininjective

**Proof.**  The work is in `DartLean/Slop/INAnnihilatorStructureHelpers.lean`, stated for the
mirror ring: a left IN ring with ACC on left and on right annihilators is right mininjective
(`INAnnStructure.P_179_right_of`).  In the original orientation:

1. ACC on right annihilators makes `Z(R_R)` nilpotent (Mewborn–Winton; Chatters–Hajarnavis,
   *Rings with Chain Conditions*, Theorem 1.6).  The ring is right quasi-continuous
   (Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000), Theorem 5), so
   `1 = e₁ + ⋯ + eₙ` with orthogonal primitive `eᵢ`, every `eᵢR` uniform, and the summands are
   relatively injective.
2. A primitive `e` with `eR(1 - e) ≠ 0` has `eRe` local with radical `eRe ∩ Z(R_R)`; a primitive
   `e` with `eR(1 - e) = 0` is central (this step needs ACC on left annihilators too); a central
   primitive `e` with a minimal left ideal inside `Re` again has `eRe` local with radical
   `eRe ∩ Z(R_R)`.
3. The sum `g` of the `eᵢ` with such local corners is central, every minimal left ideal lies in
   `Rg`, and `gRg` is semiprimary (semiperfect, with radical inside `Z(R_R)`).  By `T_101036`,
   `gRg` is right dual, hence `r(l(k)) = kR` for every minimal left ideal `Rk`, which is left
   mininjectivity.

This project's own argument.  ACC on left annihilators cannot
be dropped: `R_100922` has ACC on right annihilators and is right IN but not left mininjective.
-/

@[expose] public section

namespace DartLean

/-- **T_101917**: a right IN ring with ACC on left and on right annihilators is left mininjective. -/
@[dart_ring_theorem]
theorem T_101917 {R : Type*} [Ring R] :
    P_89.left R ∧ P_89.right R ∧ P_106.right R → P_179.left R := by
  rintro ⟨hl, hr, hIN⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (INAnnStructure.P_179_right_of (R := Rᵐᵒᵖ) hIN hr (RingProperty.right_op_of_left R hl))

/-- The mirror of `T_101917`: a left IN ring with ACC on left and on right annihilators is right
mininjective. -/
theorem T_101917_right {R : Type*} [Ring R] :
    P_89.left R ∧ P_89.right R ∧ P_106.left R → P_179.right R :=
  fun ⟨hl, hr, hIN⟩ => INAnnStructure.P_179_right_of hIN hl hr

end DartLean
