module

public import DartLean.Slop.QuasiFrobenius.DualKaschSocleHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100909` — left Kasch ∧ right dual ⟹ essential left socle

**Citation** (`T_100909/CITE.yaml`): M. F. Yousif, Y. Zhou, *Pseudo-Frobenius rings:
characterizations and questions*, Comm. Algebra 31 (2003) 4473–4484, Corollary 11(2):
for a left Kasch, right dual ring, `S = Sl = Sr = r(J) = l(J)` is essential in `_RR` and `R_R`.

Stated exactly as the rule.  Proof (`DualKaschSocle.P_101_left_of_P_91_right_of_P_81_left`), a
shortening of YZ's argument that avoids right continuity:
1. `R` is semilocal (`T_100168`, YZ Thm 10), so `Sl = r(J)` and `Sr = l(J)`.
2. Right dual ⟹ `l(J)` essential as a left ideal (Zhou 2002, Thm 3.2(2)): if `l(aJ) = l(a)` then
   `a ∈ rl(aJ) = aJ`, so `a = 0` by Nakayama.
3. Right dual ∧ left Kasch ⟹ `J ⊆ Z_r`: if `yR ∩ r(j) = 0`, then `L = Rj + l(y)` has
   `r(L) = r(j) ∩ yR = 0`, so `L = R` by left Kasch, and `y = 0` since `j ∈ J`.
4. Hence `J · l(J) = J · Sr = 0` (essential right ideals contain `Sr`), i.e. `l(J) ⊆ r(J) = Sl`,
   and `Sl` is essential by 2. -/

open MulOpposite

variable {R : Type u} [Ring R]

/-- **T_100909**: a left Kasch, right dual ring has essential left socle. -/
@[dart_ring_theorem]
theorem T_100909 : P_81.left R ∧ P_91.right R → P_101.left R := fun ⟨h81, h91⟩ =>
  DualKaschSocle.P_101_left_of_P_91_right_of_P_81_left h91 h81

/-- Mirror of `T_100909`: a right Kasch, left dual ring has essential right socle. -/
theorem T_100909_right : P_81.right R ∧ P_91.left R → P_101.right R := fun ⟨h81, h91⟩ =>
  T_100909 (R := Rᵐᵒᵖ) ⟨h81, (RingProperty.left_iff_right_op R).mp h91⟩

end DartLean
