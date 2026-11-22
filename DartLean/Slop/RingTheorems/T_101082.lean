module

public import DartLean.Slop.Duo.DuoINAnn

@[expose] public section

universe u

namespace DartLean

/-! # `T_101082` — ACC on right annihilators ∧ left duo ∧ right IN ⟹ left IN

**Proof** (this project's own; no source known.  Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*,
J. Algebra 226 (2000) 1001–1010, supplies Cor. 4 and Lemma 9 used below but not this statement).
0. *Indecomposable factors* (`DuoIN.P_106_left_of_P_89_right`): for orthogonal nonzero idempotents
   with partial sums `sₙ`, the right annihilators `r(1 - sₙ)` ascend strictly, so ACC on right
   annihilators splits `1` into finitely many primitive idempotents; left duo makes them central,
   so `R ≅ ∏ eᵢReᵢ` with indecomposable corners, each left duo, right IN, with ACC on right
   annihilators; left IN is closed under finite products.
1. *Uniform* (`DuoIN.inf_ne_bot_of_indecomposable`, CNY Cor. 4): right IN makes a pair of
   mutual complements of right ideals `eR`, `(1 - e)R`, and `e ∈ {0, 1}`.
2. *`N = Z(R_R) = {a | r(a) ≠ 0}`* (`DuoIN.zd`) is a two-sided ideal (uniformity), nilpotent
   by Mewborn–Winton (Lam, *Lectures on Modules and Rings*, 7.15) applied to `Rᵐᵒᵖ`.
3. *Lemma B* (`DuoIN.regR_of_dichotomy`): `x ∉ N` is regular.  For `w x^{m+1} = 0`, left duo gives
   `w x = a w`, hence `w x^m = a^m w = 0` (`a ∈ N`) or `w = 0` (`a ∉ N`); then
   `Rx^m ∩ l(x) = 0` and uniformity give `l(x) = 0`.
4. *Theorem Q* (`DuoIN.QS.P_106_left`): the classical quotient ring `Q = (R ∖ N)⁻¹R` is local,
   left duo, right IN with nilpotent radical, hence QF (`T_101080`, `T_101079`), and left IN of
   `Q` contracts to left IN of `R`.
-/

variable {R : Type u} [Ring R]

/-- **T_101082** (matching `T_101082/LOG.yaml`, side codes `2:84 ∧ 3:106 ∧ 3:89 ⟹ 2:106`):
*a left duo, right IN ring with ACC on right annihilators is left IN.* -/
@[dart_ring_theorem]
theorem T_101082 : P_84.left R ∧ P_106.right R ∧ P_89.right R → P_106.left R :=
  fun ⟨h84, h106, h89⟩ => DuoIN.P_106_left_of_P_89_right h84 h106 h89

/-- **T_101082, mirror** (`3:84 ∧ 2:106 ∧ 2:89 ⟹ 3:106`), applied to `Rᵐᵒᵖ`. -/
theorem T_101082_right : P_84.right R ∧ P_106.left R ∧ P_89.left R → P_106.right R :=
  fun ⟨h84, h106, h89⟩ => T_101082 (R := Rᵐᵒᵖ)
    ⟨h84, (RingProperty.left_iff_right_op (P := P_106) R).mp h106,
      (RingProperty.left_iff_right_op (P := P_89) R).mp h89⟩

end DartLean
