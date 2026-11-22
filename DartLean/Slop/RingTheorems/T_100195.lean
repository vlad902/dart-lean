module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100195` — right P-injective and right Kasch ⟹ essential left socle

**Citation** (`T_100195/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Proposition 5.19(1), p. 101: in a right P-injective, right
Kasch ring every nonzero principal left ideal `Ra` contains a simple left ideal, so
`Sl ⊆ess _R R`.

**Statement vs entry.**  Exactly the entry; the file also proves the simple-injective sibling
`T_100195_2` (not part of the entry).  Proof (left-handed,
`P_101_right_of_P_95_left`): for
`a ≠ 0` take a maximal left ideal `m ⊇ l(a)` and, by Kasch, `k` with `l(k) = m` and `Rk` minimal.
Then `l(a) ⊆ l(k)`, so P-injectivity gives `k ∈ aR`, and `kR` is a minimal right ideal
(N-Y Theorem 2.21(a), `MinInjKasch.isAtom_op`).  So every nonzero right ideal meets the right
socle. -/

open MulOpposite MinInjKasch

variable {R : Type u} [Ring R]

/-- If every `b` has `l(b) ⊆ l(k) ⟹ k ∈ bR` for minimal left ideals `Rk` (true for left P-injective
and for left simple-injective rings), and `R` is left Kasch, then the right socle is essential as
a right ideal: each nonzero `bR` contains a minimal right ideal `kR`
(`MinInjKasch.exists_isAtom_mul`, then N-Y Theorem 2.21(a)). -/
theorem P_101_right_of_ext (hmi : MinInjective R)
    (hext : ∀ b k : R, IsAtom (Ideal.span ({k} : Set R)) →
      (∀ x : R, x * b = 0 → x * k = 0) → ∃ c : R, k = b * c)
    (h81 : P_81.left R) : P_101.right R := by
  intro K hK
  obtain ⟨y, hyK, hy0⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨c, hk⟩ := exists_isAtom_mul hext h81 (b := y.unop) (by simpa using hy0)
  have hatom := isAtom_op hmi hk
  have hkK : op (y.unop * c) ∈ K := by
    rw [op_mul, op_unop]
    exact Ideal.mul_mem_left K _ hyK
  have hk0 : op (y.unop * c) ≠ 0 := fun h => hatom.1 (by rw [h]; simp)
  intro hbot
  have hmem : op (y.unop * c) ∈ Ring.socle Rᵐᵒᵖ ⊓ K :=
    ⟨(TauCeti.le_socle (isSimpleModule_iff_isAtom.2 hatom))
      (Ideal.mem_span_singleton_self _), hkK⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hk0 hmem

/-- **Left-handed core of `T_100195`**: left P-injective ∧ left Kasch ⟹ the right socle is
essential as a right ideal. -/
theorem P_101_right_of_P_95_left (h95 : P_95.left R) (h81 : P_81.left R) :
    P_101.right R :=
  P_101_right_of_ext (minInjective_of_P_95 h95) (fun b k _ hl => (P_95_iff R).1 h95 b k hl) h81

/-- The simple-injective sibling (N-Y Proposition 6.14(5) with Theorem 2.21), left-handed: left
simple-injective ∧ left Kasch ⟹ the right socle is essential as a right ideal. -/
theorem P_101_right_of_P_107_left (h107 : P_107.left R) (h81 : P_81.left R) :
    P_101.right R :=
  P_101_right_of_ext (minInjective_of_P_107 h107)
    (fun _ _ hk hl => exists_eq_mul_of_P_107 h107 hk hl) h81

/-- **T_100195** (DaRT side codes `3, 3 ⟹ 2`): *right P-injective ∧ right Kasch ⟹ the left socle is
essential*. -/
@[dart_ring_theorem]
theorem T_100195 : P_95.right R ∧ P_81.right R → P_101.left R :=
  fun ⟨h95, h81⟩ => (RingProperty.left_iff_right_op R).2
    (P_101_right_of_P_95_left (R := Rᵐᵒᵖ) h95 h81)

/-- **Sibling rule of `T_100195`, not part of its statement** (DaRT side codes `3, 3 ⟹ 2`): *right
simple-injective ∧ right Kasch ⟹ the left socle is essential* (N-Y Proposition 6.14(5): for
`b ≠ 0`, `0 ≠ cb ∈ Rb` with `cbR` simple, and right mininjectivity puts `cb` in the left socle).
New relative to DaRT's rules, with no ring-table clash.  Not given a `LOG` row here. -/
@[dart_ring_theorem]
theorem T_100195_2 : P_107.right R ∧ P_81.right R → P_101.left R :=
  fun ⟨h107, h81⟩ => (RingProperty.left_iff_right_op R).2
    (P_101_right_of_P_107_left (R := Rᵐᵒᵖ) h107 h81)

end DartLean
