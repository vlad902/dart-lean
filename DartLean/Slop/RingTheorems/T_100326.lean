module

public import DartLean.Slop.Socle.Brauer
public import DartLean.Slop.Injectivity.OsofskySmith
public import DartLean.Slop.RingProperties.P_146.Def
public import DartLean.Slop.RingTheorems.T_100315
public import DartLean.Slop.RingTheorems.T_152
public import DartLean.Slop.RingTheorems.T_377

@[expose] public section

universe u

namespace DartLean

/-! # `T_100326` — a semiprime ring with essential left socle is potent (an I-ring)

**Citation** (`T_100326/CITE.yaml`): W. K. Nicholson, *I-rings*, Trans. Amer. Math. Soc. 207
(1975), 361–373, p. 362, remark after Definition 1.2: every semiprime ring with essential socle is
an I-ring.

The statement is exactly the entry; the mirror (essential right socle) is `T_100326_right`.  No
generalization: dropping semiprimeness is refuted by DaRT's `RING_000063`, and weakening
"essential" to "nonzero" is false (`ℤ × 𝔽₂`).

Proof: `J(R) = 0` (`T_100315`), so idempotents lift modulo `J` trivially (`T_152`).  A nonzero
left ideal `I` meets the socle in a nonzero, hence semisimple, left ideal, which contains a minimal
left ideal `U ≤ I`; by Brauer's lemma (semiprime) `U = R e` with `e ≠ 0` idempotent, and
`e ∈ I`.  `T_377` assembles `P_48 ∧ P_26` into `P_146`. -/

variable {R : Type u} [Ring R]

/-- **T_100326** (DaRT side codes `0 ∧ 2 ⟹ 0`): *semiprime ∧ essential left socle ⟹ potent*. -/
@[dart_ring_theorem]
theorem T_100326 : P_11 R ∧ P_101.left R → P_146 R := by
  rintro ⟨hs, he⟩
  have hJ : Ring.jacobson R = ⊥ := T_100315 ⟨hs, he⟩
  have h26 : P_26 R := T_152 (by
    intro x hx
    rw [hJ, Ideal.mem_bot] at hx
    exact ⟨1, by simp [hx]⟩)
  refine T_377.mpr ⟨fun I hI => ?_, h26⟩
  have hI0 : I ≠ ⊥ := fun h => hI (h ▸ bot_le)
  have hmeet : Ring.socle R ⊓ I ≠ ⊥ := he I hI0
  obtain ⟨U, hU, hUs⟩ := exists_isSimpleModule_le_of_le_isSemisimpleModule
    (isSemisimpleModule_socle R) (inf_le_left : Ring.socle R ⊓ I ≤ Ring.socle R) hmeet
  obtain ⟨e, hide, he0, hUe⟩ :=
    exists_isIdempotentElem_of_isAtom hs (isSimpleModule_iff_isAtom.mp hUs)
  exact ⟨e, (hU.trans inf_le_right) (hUe ▸ Ideal.mem_span_singleton_self e), hide, he0⟩

/-- Mirror of `T_100326`: *semiprime ∧ essential right socle ⟹ potent*. -/
theorem T_100326_right : P_11 R ∧ P_101.right R → P_146 R := fun ⟨hs, he⟩ =>
  (P_146.symmetric_iff R).mpr (T_100326 ⟨(P_11.symmetric_iff R).mp hs, he⟩)

end DartLean
