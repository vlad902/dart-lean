module

public import DartLean.Slop.QuasiFrobenius.DualKaschSocleHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100910` — semilocal ∧ right dual ∧ right P-injective ⟹ left Kasch

**Citation** (`T_100910/CITE.yaml`): M. F. Yousif, Y. Zhou, *Pseudo-Frobenius rings:
characterizations and questions*, Comm. Algebra 31 (2003) 4473–4484, Corollary 17(2): a semilocal,
right dual, right mininjective ring is left Kasch (right P-injective ⟹ right mininjective).  YZ's
proof uses W. K. Nicholson, M. F. Yousif, *Mininjective rings*, J. Algebra 187 (1997) 548–578,
Theorem 1.14.

Stated exactly as the rule.  Proof
(`DualKaschSocle.P_81_left_of_P_24_of_P_91_right_of_P_95_right`):
1. Right dual ⟹ left P-injective (`T_475_mirror`) ⟹ left mininjective.
2. Right dual: every maximal right ideal `T` has `l(T) ≠ 0`; for `0 ≠ k ∈ l(T)`, `r(k) = T`, and
   right mininjectivity makes `Rk` a minimal left ideal.
3. The annihilator count of N-Y Thm 3.12(1) (`P_81_left_of_P_24_of_rightAnn`): the map
   `type(Rk) ↦ type(kR)` is well defined by left mininjectivity and, by 2, onto the finite set of
   maximal two-sided ideals, so every simple left module type is realized by a minimal left
   ideal. -/

variable {R : Type u} [Ring R]

/-- **T_100910**: a semilocal, right dual, right P-injective ring is left Kasch. -/
@[dart_ring_theorem]
theorem T_100910 : P_24 R ∧ P_91.right R ∧ P_95.right R → P_81.left R := fun ⟨h24, h91, h95⟩ =>
  DualKaschSocle.P_81_left_of_P_24_of_P_91_right_of_P_95_right h24 h91 h95

/-- Mirror of `T_100910`: a semilocal, left dual, left P-injective ring is right Kasch. -/
theorem T_100910_right : P_24 R ∧ P_91.left R ∧ P_95.left R → P_81.right R :=
  fun ⟨h24, h91, h95⟩ => T_100910 (R := Rᵐᵒᵖ)
    ⟨P_24.symmetric h24, (RingProperty.left_iff_right_op R).mp h91,
      (RingProperty.left_iff_right_op R).mp h95⟩

end DartLean
