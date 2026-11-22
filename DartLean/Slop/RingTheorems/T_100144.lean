module

public import DartLean.Slop.Injectivity.SemiperfectMininjective
public import DartLean.Slop.RingTheorems.T_100195
public import DartLean.Slop.QuasiFrobenius.MininjectiveKaschSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100144` — a right GPF ring is two-sided Kasch, has two-sided essential socle and is left
finitely cogenerated

**Citation** (`T_100144/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 5.31(1)–(3), p. 107: a right GPF ring (right
P-injective, semiperfect, `Sr ⊆ess R_R`) is right and left Kasch, `Sr = Sl` is essential on both
sides, and `R` is left finitely cogenerated.

**Statement vs entry.**  Exactly the entry.  The proof does not go through N-Y's Theorem 3.24
(min-PF rings, `Sr = Sl`); it never needs `Sr = Sl`.  Left-handed (the mirror of the book), for
a left P-injective, semiperfect ring with essential left socle:

* left and right Kasch: N-Y Theorem 3.12(1) (`MinInjKasch.P_81_left_of_P_25`,
  `MinInjKasch.P_81_right_of_P_25`), which only uses left mininjectivity;
* right socle essential: N-Y Proposition 5.19(1) (`P_101_right_of_P_95_left`, from `T_100195`);
* right finitely cogenerated: `r(J)` lies in a finite sum `S'` of minimal right ideals
  (`MinInjKasch.exists_finset_rightAnn_jacobson`, N-Y 5.50), and `r(J)` is essential as a right
  ideal by N-Y Proposition 5.19(2) (`isEssential_iSup_of_ext`: each `b ≠ 0` has `0 ≠ bc` with
  `R(bc)` minimal, hence `J(bc) = 0`).  So `S'` is an essential finite sum of minimal right ideals,
  hence `R_R` is finitely cogenerated (`MinInjKasch.P_103_left_of_le_iSup`).

The same proof gives the simple-injective sibling `T_100144_simpleInjective` (not part of the
entry, no `LOG` row): right simple-injective ∧ semiperfect ∧ essential right socle ⟹ the same
conclusions. -/

open MulOpposite MinInjKasch

variable {R : Type u} [Ring R]

/-- **N-Y Proposition 5.19(2) with Proposition 5.50 (mirrored)**: in a semilocal, left
mininjective, left Kasch ring in which `l(b) ⊆ l(k) ⟹ k ∈ bR` for minimal left ideals `Rk`
(left P-injective or left simple-injective), the right ideal `R_R` is finitely cogenerated:
`r(J)` sits inside a finite sum of minimal right ideals and is essential as a right ideal. -/
theorem P_103_right_of_ext (hmi : MinInjective R)
    (hext : ∀ b k : R, IsAtom (Ideal.span ({k} : Set R)) →
      (∀ x : R, x * b = 0 → x * k = 0) → ∃ c : R, k = b * c)
    (h81 : P_81.left R) (h24 : P_24 R) : P_103.right R := by
  classical
  obtain ⟨s, hs, hmem⟩ := exists_finset_rightAnn_jacobson hmi h81 h24
  refine P_103_left_of_le_iSup (R := Rᵐᵒᵖ) s hs ?_
  intro K hK hbot
  obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨c, hc⟩ := exists_isAtom_mul hext h81 (b := y.unop) (by simpa using hy0)
  have hc0 : y.unop * c ≠ 0 := fun h => hc.1 (by rw [h]; simp)
  have h1 : op (y.unop * c) ∈ (⨆ A ∈ s, A) ⊓ K := by
    refine ⟨hmem _ fun j hj => jacobson_mul_eq_zero_of_isAtom hj hc, ?_⟩
    rw [op_mul, op_unop]
    exact Ideal.mul_mem_left K _ hyK
  rw [hbot, Submodule.mem_bot] at h1
  exact hc0 (op_injective (h1.trans op_zero.symm))

/-- **Left-handed core of `T_100144`** (any `hext`-type injectivity): semiperfect, left
mininjective with the extension property, essential left socle ⟹ Kasch on both sides, essential
right socle, right finitely cogenerated. -/
theorem gpf_left_of_ext (hmi : MinInjective R)
    (hext : ∀ b k : R, IsAtom (Ideal.span ({k} : Set R)) →
      (∀ x : R, x * b = 0 → x * k = 0) → ∃ c : R, k = b * c)
    (h25 : P_25 R) (h101 : P_101.left R) :
    P_81.left R ∧ P_81.right R ∧ P_101.right R ∧ P_103.right R := by
  have h81 := P_81_left_of_P_25 h25 hmi h101
  exact ⟨h81, P_81_right_of_P_25 h25 hmi h101, P_101_right_of_ext hmi hext h81,
    P_103_right_of_ext hmi hext h81 h25.1⟩

/-- Mirror `gpf_left_of_ext` to the right-handed hypotheses of the book. -/
theorem gpf_right_of_left_op (h : P_81.left Rᵐᵒᵖ ∧ P_81.right Rᵐᵒᵖ ∧
      P_101.right Rᵐᵒᵖ ∧ P_103.right Rᵐᵒᵖ) (h101 : P_101.right R) :
    (P_81.left R ∧ P_81.right R) ∧ (P_101.left R ∧ P_101.right R) ∧
      P_103.left R :=
  ⟨⟨(RingProperty.left_iff_right_op R).2 h.2.1, h.1⟩,
    ⟨(RingProperty.left_iff_right_op R).2 h.2.2.1, h101⟩,
    (RingProperty.left_iff_right_op R).2 h.2.2.2⟩

/-- **T_100144** (DaRT side codes `3, 0, 3 ⟹ 1, 1, 2`; N-Y Theorem 5.31(1)–(3)): *a right
principally injective, semiperfect ring with essential right socle is Kasch on both sides, has
essential socle on both sides, and is left finitely cogenerated.* -/
@[dart_ring_theorem]
theorem T_100144 : P_95.right R ∧ P_25 R ∧ P_101.right R →
    (P_81.left R ∧ P_81.right R) ∧ (P_101.left R ∧ P_101.right R) ∧
      P_103.left R := fun ⟨h95, h25, h101⟩ =>
  gpf_right_of_left_op (gpf_left_of_ext (R := Rᵐᵒᵖ) (minInjective_of_P_95 h95)
    (fun b k _ hl => (P_95_iff Rᵐᵒᵖ).1 h95 b k hl) (P_25.symmetric h25) h101) h101

/-- **Sibling rule of T_100144, not part of the entry** (DaRT side codes `3, 0, 3 ⟹ 1, 1, 2`): the
same conclusions for a right *simple-injective*, semiperfect ring with essential right socle
(N-Y Theorem 3.12 with Propositions 6.14(5) and 5.50).  No `LOG` row. -/
theorem T_100144_simpleInjective : P_107.right R ∧ P_25 R ∧ P_101.right R →
    (P_81.left R ∧ P_81.right R) ∧ (P_101.left R ∧ P_101.right R) ∧
      P_103.left R := fun ⟨h107, h25, h101⟩ =>
  gpf_right_of_left_op (gpf_left_of_ext (R := Rᵐᵒᵖ) (minInjective_of_P_107 h107)
    (fun _ _ hk hl => exists_eq_mul_of_P_107 h107 hk hl) (P_25.symmetric h25) h101) h101

end DartLean
