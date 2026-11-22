module

public import DartLean.Slop.Duo.DuoINHelpers
public import DartLean.RingProperties.P_23.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101079` — local ∧ left duo ∧ right IN ∧ nonzero right socle ⟹ right dual (and right duo)

**Proof.**  Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings*, J. Algebra 226 (2000), Lemma 9,
whose three hypotheses hold here:
* *right Kasch*: a minimal right ideal `sR` has `s J = 0` (else `s = s j a` with `1 - j a` a unit),
  so `l(J) ≠ 0` (`DuoIN.exists_ne_zero_mul_nonunit_eq_zero`);
* *`Rx ⊆ess l(r(x))`*: a local right IN ring is right uniform (`1 = b + c` with `b T = 0`,
  `c T' = 0` is impossible for nonunits `b`, `c`), and left ideals are two-sided, so `R` is left
  uniform (`DuoIN.exists_mul_eq_mul_ne_zero`);
* *`l(T ∩ xR) = l(T) + l(x)`*: right IN.
Lemma 9's argument (`DuoIN.rightDual_of_isLocalRing`): for `y ∈ r(l(T)) ∖ T`, `K = {k : y k ∈ T}`
is a proper right ideal, so `K ⊆ J`; right IN gives `l(yK) = l(y)`; left uniformity gives
`0 ≠ p y = q s` with `s J = 0`, so `p y K = 0`, `p ∈ l(y)`: a contradiction.  Finally every right
ideal `T = r(l(T))` is two-sided, as `l(T)` is (left duo), so `R` is also right duo
(`DuoIN.rightDuo_of_rightDual`).

The conclusion is strengthened from DaRT-shaped `3:91` alone to `3:91 ∧ 3:84`.  The rule itself is
this project's (no source states it; Camillo–Nicholson–Yousif's Lemma 9 is the only ingredient
beyond elementary arguments).
-/

variable {R : Type u} [Ring R]

/-- **T_101079** (matching `T_101079/LOG.yaml`, side codes `0:23 ∧ 2:84 ∧ 3:106 ∧ 3:100 ⟹ 3:91 ∧ 3:84`):
*a local, left duo, right IN ring with nonzero right socle is right dual and right duo.* -/
@[dart_ring_theorem]
theorem T_101079 : P_23 R ∧ P_84.left R ∧ P_106.right R ∧ P_100.right R →
    P_91.right R ∧ P_84.right R := by
  rintro ⟨h23, h84, h106, h100⟩
  have : IsLocalRing R := h23
  have h91 := DuoIN.rightDual_of_isLocalRing h84 h106 h100
  exact ⟨h91, DuoIN.rightDuo_of_rightDual h84 h91⟩

/-- **T_101079, mirror** (`0:23 ∧ 3:84 ∧ 2:106 ∧ 2:100 ⟹ 2:91 ∧ 2:84`), applied to `Rᵐᵒᵖ`. -/
theorem T_101079_left : P_23 R ∧ P_84.right R ∧ P_106.left R ∧ P_100.left R →
    P_91.left R ∧ P_84.left R := fun ⟨h23, h84, h106, h100⟩ => by
  have := T_101079 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_23).mp h23, h84,
    (RingProperty.left_iff_right_op (P := P_106) R).mp h106,
    (RingProperty.left_iff_right_op (P := P_100) R).mp h100⟩
  exact ⟨(RingProperty.left_iff_right_op (P := P_91) R).mpr this.1,
    (RingProperty.left_iff_right_op (P := P_84) R).mpr this.2⟩

end DartLean
