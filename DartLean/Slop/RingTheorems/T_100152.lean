module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

namespace DartLean

/-! # `T_100152` — right simple-injective, right Kasch and semilocal ⟹ left Kasch

**Citation** (`T_100152/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 6.15(2), p. 140 (via Proposition 6.14(2) and
Lemma 5.49): a right simple-injective, right Kasch, semilocal ring is left Kasch.

**Statement vs entry.**  Exactly the entry; no strengthening.  The proof is
`MinInjKasch.P_81_right_of_P_107_left` (the left–right mirror) applied to `Rᵐᵒᵖ`.  Instead of N-Y's
count of isomorphism classes of simple modules, it counts their annihilators, which over a
semilocal ring are finitely many maximal two-sided ideals. -/

variable {R : Type u} [Ring R]

/-- **T_100152** (DaRT side codes `3, 3, 0 ⟹ 2`): *right simple-injective ∧ right Kasch ∧ semilocal
⟹ left Kasch*. -/
@[dart_ring_theorem]
theorem T_100152 : P_107.right R ∧ P_81.right R ∧ P_24 R → P_81.left R :=
  fun ⟨h107, h81, h24⟩ => (RingProperty.left_iff_right_op R).2
    (MinInjKasch.P_81_right_of_P_107_left (R := Rᵐᵒᵖ) h107 h81 (P_24.symmetric h24))

end DartLean
