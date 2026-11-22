module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_147.Def
public import DartLean.Slop.Injectivity.PCIStructure

@[expose] public section

universe u

namespace DartLean

/-! # `T_100576` — left PCI ∧ nonzero left socle ⟺ semisimple

**Citation** (`T_100576/CITE.yaml`): C. Faith, *When are proper cyclics injective?*, Pacific J.
Math. 45 (1973), no. 1, 97–112, Theorem 14 (a right PCI ring is semisimple or a right
semihereditary simple domain) — a domain that is not a division ring has zero socle.  The step is
also explicit in the proof of Proposition 12, case (2), and Proposition 13, case (2) ("since every
simple module is injective, `R` has zero right socle").

**Proof** (`isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot` in `DartLean/Slop/Injectivity/PCI.lean`,
Faith's Proposition 12 case (2) argument): if `R` is left PCI and not semisimple, its nonzero
socle is isotypic and not finitely generated, and a simple left ideal `V ⊆ socle` is injective,
so `R ⧸ K ≅ R` for a suitable `K ⊆ socle` makes `R` itself injective, whence semisimple
(Osofsky).  The converse needs only `Nontrivial` (free in DaRT): a semisimple ring is PCI on
both sides and its socle is `⊤ ≠ ⊥`.

**Strengthening.**  This is an equivalence, not just an implication (the reverse
direction under `Nontrivial`, which DaRT assumes).

**Cross-side form.**  `T_100576_cross` (right PCI ∧ nonzero *left* socle ⟹ semisimple) is also
immediate in Lean: by Damiano's theorem (`Damiano.thm1`) applied to `Rᵐᵒᵖ`, a right PCI ring is
semisimple or a domain, and a non-semisimple domain has zero left socle
(`socle_eq_bot_of_isDomain_of_not_isSemisimpleRing`).  It is not a separate LOG row (it follows
from this row, its mirror and the base, per leave-one-out).
-/

variable {R : Type u} [Ring R]

/-- **T_100576, implication** (side codes `2:147 ∧ 2:100 ⟹ 0:5`): a left PCI ring with nonzero left
socle is semisimple. -/
theorem T_100576_left_imp : P_147.left R ∧ P_100.left R → P_5 R := fun ⟨h, hs⟩ =>
  isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot h hs

/-- **T_100576** (matching `T_100576/LOG.yaml`, `2:147 ∧ 2:100 ⟺ 0:5`):
*left PCI ∧ nonzero left socle ⟺ semisimple* (the `⟸` direction uses `Nontrivial`). -/
@[dart_ring_theorem]
theorem T_100576 [Nontrivial R] : P_147.left R ∧ P_100.left R ↔ P_5 R := by
  refine ⟨T_100576_left_imp, fun (h : IsSemisimpleRing R) => ⟨isLeftPCIRing_of_isSemisimpleRing, ?_⟩⟩
  change Ring.socle R ≠ ⊥
  rw [(socle_eq_top_iff_isSemisimpleRing R).2 h]
  exact top_ne_bot

/-- Mirror of **T_100576** (`3:147 ∧ 3:100 ⟺ 0:5`). -/
theorem T_100576_right [Nontrivial R] : P_147.right R ∧ P_100.right R ↔ P_5 R := by
  have := T_100576 (R := Rᵐᵒᵖ)
  exact this.trans ⟨fun h => P_5.well_defined (RingEquiv.opOp R).symm (P_5.symmetric h),
    fun h => P_5.symmetric h⟩

/-- **Cross-side form**: a right PCI ring with nonzero left socle is semisimple. -/
theorem T_100576_cross : P_147.right R ∧ P_100.left R → P_5 R := by
  rintro ⟨h, hs⟩
  by_contra hns
  have hns' : ¬ IsSemisimpleRing Rᵐᵒᵖ := fun h' =>
    hns (P_5.well_defined (RingEquiv.opOp R).symm (P_5.symmetric h'))
  rcases Damiano.thm1 (R := Rᵐᵒᵖ) h with hss | ⟨hd, -, -, -⟩
  · exact hns' hss
  · have : IsDomain R := P_8.well_defined (RingEquiv.opOp R).symm (P_8.symmetric hd)
    exact hs (socle_eq_bot_of_isDomain_of_not_isSemisimpleRing hns)

end DartLean
