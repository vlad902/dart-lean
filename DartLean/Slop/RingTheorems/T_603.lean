module

public import DartLean.Slop.Injectivity.InjectivityRules

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000603`: *"ring is finitely pseudo-Frobenius on the right AND ring is semiperfect
`===>` ring is finite uniform dimension on the right."*

**Citation.** `CITE_000712` = `PUB_000395` (H. Yoshimura, *Finitely
pseudo-Frobenius rings*, International Symposium on Ring Theory, 2001), Lemma 2.4, pp. 411–412.
The same fact is C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture
Note Ser. 88 (1984), Thm 2.1A: every prindec of a semiperfect right FPF ring is uniform.

**Proof** (`InjectivityRules.uniform_of_fpf`, left-handed): if `I, K ⊆ R e` meet in `0`, the
module `R/(I + R(1-e)) × R/(K + R(1-e)) × R f`, with `f` the sum of the primitive idempotents
`εⱼ` with `R εⱼ ≇ R e`, is faithful and finitely generated, so `R e` splits off one factor; each
possibility forces `I = 0`, `K = 0`, or a forbidden isomorphism `R e ≅ R εⱼ`.  No semiprimeness
is needed.

**Sides.** Both one-sided atoms carry side `3`, so the statement uses `.right` throughout; the
mirror `DartLean.InjectivityRules.P_85_left_of_semiperfect_fpf` is also proved. -/
@[dart_ring_theorem]
theorem T_603 : P_79.{u}.right R ∧ P_25 R → P_85.right R := fun ⟨h79, h25⟩ =>
  InjectivityRules.P_85_left_of_semiperfect_fpf (R := Rᵐᵒᵖ) (P_25.symmetric h25) h79

end DartLean
