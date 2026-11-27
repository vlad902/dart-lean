module

public import DartLean.Slop.RingTheorems.T_101081.DuoINSmall

@[expose] public section

universe u

namespace DartLean

/-! # `T_101081` — right Noetherian ∧ left duo ∧ right uniform ∧ left IN ⟹ right IN

**Proof** (this project's own; no source is known; compare Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000) 1001–1010).
1. *`N = Z(R_R)`* (`DuoIN.zd`) is a two-sided ideal (right uniform), nilpotent by Mewborn–Winton
   (right Noetherian ⟹ ACC on right annihilators), and every `x ∉ N` is regular
   (`DuoIN.regR_of_dichotomy`).
2. *Ore* (`DuoIN.rOre_of_small`): `C = R ∖ N` is left Ore (left duo) and right Ore by Small's
   theorem (McConnell–Robson, *Noncommutative Noetherian Rings*, 4.1.4; `PIROre.P_94_left_of_regMod`
   applied to `Rᵐᵒᵖ`, with `R / N` a domain).
3. *`Q = C⁻¹R` is QF* (`DuoIN.QL.P_19`): `Q` is local with nilpotent radical, right Noetherian
   (contraction of right ideals), hence right Artinian; right uniform; left IN (left IN of `R`
   through right fractions).  Then `T_158`, `T_100823`, `T_7`, `T_100155`.
4. *Pull-back* (`DuoIN.QL.P_106_right_of_left`): for right ideals `T, T'` and `x (T ∩ T') = 0`,
   `x` kills `TQ ∩ T'Q`, so right IN of `Q` gives `x = ξ + η` with `ξ ∈ X = l_Q(TQ)`,
   `η ∈ Y = l_Q(T'Q)`; `X`, `Y` are two-sided (`Q` left duo).  Left IN of `R` for the left ideals
   `l_Q(X) ∩ R`, `l_Q(Y) ∩ R` splits `x = b + c`, and the right duality `r_Q(l_Q(X)) = X` of `Q`
   (left fractions) puts `b ∈ X`, `c ∈ Y`, i.e. `b T = 0 = c T'`.
-/

variable {R : Type u} [Ring R]

/-- **T_101081** (matching `T_101081/LOG.yaml`, side codes `2:84 ∧ 2:106 ∧ 3:64 ∧ 3:105 ⟹ 3:106`):
*a right Noetherian, right uniform, left duo, left IN ring is right IN.* -/
@[dart_ring_theorem]
theorem T_101081 : P_84.left R ∧ P_106.left R ∧ P_64.right R ∧ P_105.right R → P_106.right R :=
  fun ⟨h84, h106, h64, h105⟩ => DuoIN.P_106_right_of_P_64_right h84 h106 h64 h105

/-- **T_101081, mirror** (`3:84 ∧ 3:106 ∧ 2:64 ∧ 2:105 ⟹ 2:106`), applied to `Rᵐᵒᵖ`. -/
theorem T_101081_mirror :
    P_84.right R ∧ P_106.right R ∧ P_64.left R ∧ P_105.left R → P_106.left R :=
  fun ⟨h84, h106, h64, h105⟩ => (RingProperty.left_iff_right_op (P := P_106) R).mpr
    (T_101081 (R := Rᵐᵒᵖ) ⟨h84, h106, (RingProperty.left_iff_right_op (P := P_64) R).mp h64,
      (RingProperty.left_iff_right_op (P := P_105) R).mp h105⟩)

end DartLean
