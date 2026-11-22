module

public import DartLean.Slop.Injectivity.PCIDuality
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_147.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100160` — Boyle's theorem: right PCI ⟹ left PCI (over a left Ore ring)

**Citation** (`T_100160/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS (1999), Theorem 3.18B (Boyle), p. 65: a right and left
Noetherian right PCI ring is left PCI.  (Also A. K. Boyle, *Hereditary QI-rings*, Trans. AMS 192
(1974), Cor. 10; Boyle–Goodearl, Pacific J. Math. 58 (1975), Cor. 6; Cozzens–Faith, *Simple
Noetherian Rings* (1975), 6.25–6.26.)

**Generalization.**  The entry's hypothesis "Noetherian on both sides" (`PROP_000064`, side 1) is
weakened to "**left Ore**" (`PROP_000094`, side 2): `T_100160` proves
`P_94.left ∧ P_147.right ⟹ P_147.left`.  Right Noetherian is automatic (Damiano), and left
Noetherian follows from left Ore by Cozzens–Faith 6.25 (`PCIDuality.isNoetherianRing_of_isLeftPCIRing_op`,
which is entry T_100205).  The entry as stated is `T_100160_entry` (a two-sided Noetherian domain is
left Ore by Goldie).

**Proof** (`DartLean/Slop/Injectivity/PCIDuality.lean`).  Not via Ext-duality: for `0 ≠ a` the pairing
`(x, y) ↦ x a⁻¹ y` inside the division ring of left fractions is an order anti-isomorphism between
left ideals `⊇ R a` and right ideals `⊇ a R` once all of these are projective (dual-basis
reflexivity; left projectivity from Small's theorem).  So `R ⧸ R a` is semisimple because
`R ⧸ a R` is (Damiano/Osofsky–Smith), and semisimple torsion cyclics give left PCI by Baer. -/

variable {R : Type u} [Ring R]

/-- **T_100160, generalized**: a left Ore (`PROP_000094` left), right PCI (`PROP_000147` right) ring
is left PCI.  The entry's two-sided Noetherian hypothesis is weakened to left Ore. -/
@[dart_ring_theorem]
theorem T_100160 : P_94.left R ∧ P_147.right R → P_147.left R := fun ⟨h94, h147⟩ =>
  PCIDuality.isLeftPCIRing_of_isLeftPCIRing_op h94 h147

/-- **T_100160 as stated**: Noetherian on both sides and right PCI ⟹ left PCI. -/
theorem T_100160_entry : P_64.left R ∧ P_64.right R ∧ P_147.right R → P_147.left R := by
  rintro ⟨h64, -, h147⟩
  have h : IsLeftPCIRing Rᵐᵒᵖ := h147
  by_cases hss : IsSemisimpleRing Rᵐᵒᵖ
  · have := PCIDuality.isSemisimpleRing_of_op (R := R)
    exact isLeftPCIRing_of_isSemisimpleRing
  rcases Damiano.thm1 h with hss' | ⟨hdom, -⟩
  · exact absurd hss' hss
  have := PCIDuality.isDomain_of_op hdom
  have : IsNoetherianRing R := h64
  refine T_100160 ⟨⟨GoldieQuotient.oreSet fun a ha => ?_⟩, h147⟩
  simpa using mul_self_eq_zero.mp (by simpa using ha 1)

end DartLean
