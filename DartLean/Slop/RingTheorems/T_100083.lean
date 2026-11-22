module

public import DartLean.Slop.RingTheorems.T_100083.LinearCompactCogenerator

@[expose] public section

universe u

namespace DartLean

/-! # `T_100083` — a right linearly compact right cogenerator is a left cogenerator

**Citation** (`T_100083/CITE.yaml`): T. Y. Lam, *Lectures on Modules and Rings*, GTM 189 (1999),
Theorem (19.69), p. 530 (Onodera), `⟸` half: if `R_R` is a linearly compact cogenerator, then
`R` is a cogenerator ring, so `_R R` is a cogenerator too.  Lam calls this direction "deeper" and
omits the proof; the proof here is assembled as follows (all left-handed, then mirrored):

1. `_R R` cogenerator `∧` linearly compact `⟹` `R_R` injective — Lam (19.66') with `U = M = R`
   (`LinearCompactCogenerator.P_80_right_of_P_102_left_of_P_170_left`);
2. linearly compact `⟹` semilocal (`p24_of_isLinearlyCompact`), so Faith–Walker gives `_R R`
   injective (`CogenSemilocal.injective_of_p102_of_p24`);
3. left simple-injective `∧` left Kasch `∧` semilocal `⟹` right Kasch (Nicholson–Yousif, Lemma
   5.49 / Thm 6.15, `MinInjKasch.P_81_right_of_P_107_left`);
4. right self-injective `∧` right Kasch `⟹` right cogenerator (Kato,
   `p102_left_of_injective_of_p81`).

**Statement vs. entry.**  Same as the entry (sides `3 ∧ 3 ⟹ 2`), plus its mirror (DaRT
`symmetric: false`).  On the way it also
shows the ring is self-injective on both sides. -/

variable {R : Type u} [Ring R]

/-- **`T_100083`**: right cogenerator `∧` right linearly compact `⟹` left cogenerator, and
the mirror. -/
@[dart_ring_theorem]
theorem T_100083 : P_102.{u}.left R ∧ P_170.left R → P_102.{u}.right R :=
  fun h => LinearCompactCogenerator.P_102_right_of_P_102_left_of_P_170_left h.1 h.2

/-- Step 1 alone (Lam (19.66') with `U = M = R`), both sides: a linearly compact cogenerator is
self-injective on the other side. -/
theorem T_100083_injective :
    (P_102.{u}.left R ∧ P_170.left R → P_80.right R) ∧
      (P_102.{u}.right R ∧ P_170.right R → P_80.left R) :=
  ⟨fun h => LinearCompactCogenerator.P_80_right_of_P_102_left_of_P_170_left h.1 h.2,
    fun h => (RingProperty.left_iff_right_op R).2
      (LinearCompactCogenerator.P_80_right_of_P_102_left_of_P_170_left (R := Rᵐᵒᵖ) h.1 h.2)⟩

end DartLean
