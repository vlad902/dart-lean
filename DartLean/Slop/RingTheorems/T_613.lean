module

public import DartLean.Slop.RingTheorems.T_100312
public import DartLean.Slop.RingTheorems.T_74

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000613`: *"ring is Noetherian on the right AND ring is uniserial ring on the right
`===>` ring is duo on the right."*

**Citation.** `CITE_000722` = `PUB_000396` (H. H. Brungs, *Generalized discrete valuation
rings*, Canad. J. Math. 21 (1969)), Lemma 1, p. 1404.

**Proof.** A right uniserial ring is a right chain ring (`T_74`), and a right Noetherian right
chain ring is right duo (`T_100312`).

**Sides.** Every one-sided atom carries side `3`. -/
@[dart_ring_theorem]
theorem T_613 : P_64.right R ∧ P_76.right R → P_84.right R := fun ⟨h64, h76⟩ =>
  T_100312 ⟨h64, T_74 (R := Rᵐᵒᵖ) h76⟩

end DartLean
