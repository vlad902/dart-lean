module

public import DartLean.Slop.Divisibility.HereditaryACCPHelpers
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100786` — left hereditary ∧ orthogonally finite ∧ IC ⟹ left ACCP

**Citation.**  None; own proof, built on
G. M. Bergman and P. M. Cohn, *The centres of 2-firs and hereditary rings*, Proc. London Math.
Soc. (3) 23 (1971) 83–98, Lemma 1.1, L. W. Small, *Semihereditary rings*, Bull. Amer. Math. Soc.
73 (1967) 656–658, Theorem 1, and D. Khurana and T. Y. Lam, *Rings with internal cancellation*,
J. Algebra 284 (2005) 203–235 (IC ⟺ every regular element is unit-regular).

**Proof** (`HereditaryACCP`).  Steps 1–3 of `T_100785` (Mittag-Leffler, Small, split
surjections, Bergman–Cohn) give idempotents `vₙ`, `uₙ = zₙ wₙ ≤ vₙ₊₁` with `uₙ` equivalent to
`vₙ` (`wₙ zₙ = vₙ`) and `vₙ₊₁ ≠ uₙ` infinitely often.
4. *IC.*  Every regular element is unit-regular (Khurana–Lam), so equivalent idempotents are
   conjugate: `uₙ = Uₙ vₙ Uₙ⁻¹`.  (This is the cancellation `Yₙ ≅ Kₙ ⊕ Yₙ₊₁` in
   `R_R ≅ Eₙ ⊕ Yₙ`.)
5. *Infinite orthogonal set.*  With `Qₙ₊₁ = Uₙ Qₙ`, the idempotents `ωₙ = Qₙ⁻¹ vₙ Qₙ` increase,
   so the `ωₙ₊₁ - ωₙ = Qₙ₊₁⁻¹ (vₙ₊₁ - uₙ) Qₙ₊₁` are orthogonal idempotents, nonzero infinitely
   often: against orthogonal finiteness.

**Tightness.**  Each hypothesis is needed: the Boolean ring of finite/cofinite subsets of `ℕ` is
hereditary and commutative (so IC) but has `R e₁ ⊊ R (e₁ + e₂) ⊊ ⋯`; a valuation domain with value
group `ℚ` is semihereditary, local (so IC and orthogonally finite) and lacks ACCP; and a left
hereditary, orthogonally finite ring can lack left ACCP (it is then not IC). -/

variable {R : Type u} [Ring R]

/-- **T_100786** (matching `T_100786/LOG.yaml`, side codes `2:70 ∧ 0:39 ∧ 0:158 ⟹ 2:88`): *a left
hereditary, orthogonally finite IC ring has ACC on principal left ideals.* -/
@[dart_ring_theorem]
theorem T_100786 : P_70.left R ∧ P_39 R ∧ P_158 R → P_88.left R := fun ⟨h70, h39, h158⟩ =>
  HereditaryACCP.p88_left_of_tower h70 h39 fun _ _ _ hT hinf =>
    HereditaryACCP.false_of_tower_of_regUReg (HereditaryACCP.regUReg_of_ic h158) h39 hT hinf

/-- **T_100786, mirror** (side codes `3:70 ∧ 0:39 ∧ 0:158 ⟹ 3:88`): `T_100786` at `Rᵐᵒᵖ`. -/
theorem T_100786_right : P_70.right R ∧ P_39 R ∧ P_158 R → P_88.right R :=
  fun ⟨h70, h39, h158⟩ =>
    T_100786 (R := Rᵐᵒᵖ) ⟨h70, (P_39.symmetric_iff' R).1 h39, (P_158.symmetric_iff' R).1 h158⟩

end DartLean
