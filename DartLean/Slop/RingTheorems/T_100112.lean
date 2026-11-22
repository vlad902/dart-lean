module

public import DartLean.Slop.CSContinuous.CSKaschSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100112` — a CS, Kasch ring has finitely generated essential socle

**Citation** (`T_100112/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Corollary 7.32, p. 182: *"Let `R` be a right CS, right Kasch
ring. Then `R` has finitely generated, essential right socle."*  (Due to Gómez Pardo and Guil
Asensio; it extends Osofsky's theorem from self-injective to CS rings.)

**Statement vs entry.**  Exactly the entry (DaRT side codes `3 ∧ 3 ⟹ 3 ∧ 3`), plus its mirror
`T_100112_left` (the row is `symmetric: false`, i.e. DaRT adds the mirror).  No strengthening:
the conclusion "finitely generated essential socle" is already equivalent to finite cogeneration.

**Proof.**  All the work is in `DartLean/Slop/CSContinuous/CSKaschSocle.lean`
(`CSKasch.p99_p101_left_of_cs_kasch`), which proves the left-handed statement for every ring; the
right-handed one is that statement for `Rᵐᵒᵖ`.  It follows N&Y's Lemmas 7.27–7.28 for `P = R`,
but replaces the tensor-product bookkeeping by two elementary lemmas about `End_R(E(R))` and
Tarski's almost-disjoint family lemma by ultrafilters (`DartLean/Slop/Socle/BooleanCentralIdempotents.lean`).
-/

variable {R : Type u} [Ring R]

/-- **T_100112, left-handed mirror**: left CS ∧ left Kasch ⟹ finitely generated, essential left
socle. -/
theorem T_100112_left : P_110.left R ∧ P_81.left R → P_99.left R ∧ P_101.left R :=
  fun ⟨hcs, hk⟩ => CSKasch.p99_p101_left_of_cs_kasch hcs hk

/-- **T_100112** (DaRT side codes `3 ∧ 3 ⟹ 3 ∧ 3`): right CS ∧ right Kasch ⟹ finitely generated,
essential right socle (Nicholson–Yousif, *Quasi-Frobenius Rings*, Corollary 7.32). -/
@[dart_ring_theorem]
theorem T_100112 : P_110.right R ∧ P_81.right R → P_99.right R ∧ P_101.right R :=
  fun ⟨hcs, hk⟩ => CSKasch.p99_p101_left_of_cs_kasch (R := Rᵐᵒᵖ) hcs hk

end DartLean
