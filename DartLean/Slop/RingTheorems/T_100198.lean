module

public import DartLean.Slop.Injectivity.PCIDuality
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_147.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100198` — Boyle: a Noetherian domain is right PCI iff right hereditary and right V

**Citation** (`T_100198/CITE.yaml`): J. Cozzens and C. Faith, *Simple Noetherian Rings*,
Cambridge Tracts in Mathematics 69, Cambridge University Press (1975), Theorem 6.26 (Boyle),
p. 112; originally A. K. Boyle, *Hereditary QI-rings*, Trans. Amer. Math. Soc. 192 (1974),
Theorem 4 and Corollary 10.

**Statement vs. entry.**  Same as the entry.  The forward direction needs none of the given
hypotheses (right PCI ⟹ right hereditary ∧ right V holds for every ring, Damiano / `T_382`); the
converse uses all of them (the related claim T_100206, with only one-sided hypotheses, is false).
`T_100198_mirror` is the left–right mirror (`symmetric: false` in the LOG row).

**Proof**: `PCIDuality.isLeftPCIRing_op_iff` (`DartLean/Slop/Injectivity/PCIDuality.lean`): the
left–right duality of cyclic torsion modules over a hereditary Ore domain makes `R ⧸ a R`
Artinian, hence semisimple over a right V-ring, and semisimple torsion cyclics give PCI. -/

variable {R : Type u} [Ring R]

/-- **T_100198** (Cozzens–Faith 6.26, Boyle): for a domain (`PROP_000008`) Noetherian on both sides
(`PROP_000064`), right PCI (`PROP_000147`) ⟺ right hereditary (`PROP_000070`) ∧ right V-ring
(`PROP_000075`). -/
@[dart_ring_theorem]
theorem T_100198 :
    P_64.left R ∧ P_64.right R ∧ P_8 R ∧ P_147.right R ↔ P_64.left R ∧ P_64.right R ∧ P_8 R ∧ (P_70.right R ∧ P_75.right R) :=
  and_congr_right_iff.mpr fun h_0 => and_congr_right_iff.mpr fun h_1 => and_congr_right_iff.mpr fun h_2 => by
  have h : P_64.left R ∧ P_64.right R ∧ P_8 R := ⟨h_0, h_1, h_2⟩
  obtain ⟨hL, hR, hD⟩ := h
  have : IsDomain R := hD
  have : IsNoetherianRing R := hL
  have : IsNoetherianRing Rᵐᵒᵖ := hR
  exact PCIDuality.isLeftPCIRing_op_iff

/-- The left–right mirror of **T_100198**: for a two-sided Noetherian domain, left PCI ⟺ left
hereditary ∧ left V-ring. -/
theorem T_100198_mirror (h : P_64.left R ∧ P_64.right R ∧ P_8 R) :
    P_147.left R ↔ P_70.left R ∧ P_75.left R := by
  obtain ⟨hL, hR, hD⟩ := h
  rw [RingProperty.left_iff_right_op, RingProperty.left_iff_right_op (P := P_70),
    RingProperty.left_iff_right_op (P := P_75)]
  exact and_congr_right_iff.mp (and_congr_right_iff.mp (and_congr_right_iff.mp T_100198 hR)
    ((RingProperty.left_iff_right_op R).1 hL)) ((SymmetricRingProperty.symmetric_iff' R P_8).1 hD)

end DartLean
