module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Injectivity.NYTheorem422

@[expose] public section

universe u

namespace DartLean

/-! # `T_100155` — Artinian (both sides) ∧ continuous (both sides) ⟹ quasi-Frobenius

**Source of the entry** (`T_100155_artinian`, not a row): W. K. Nicholson and M. F. Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158 (2003), §4.3, p. 88: Utumi's theorem that a
left and right Artinian, left and right continuous ring is quasi-Frobenius.

**Statement vs entry.**  `T_100155_artinian` is the entry.  The proof (`DartLean/Slop/QuasiFrobenius/UtumiArtinianQF.lean`)
bypasses N–Y's Kasch/mininjective route: it shows directly that the dual of every simple one-sided
module is zero or simple (Dieudonné's criterion), using only semiperfect + continuous on both sides,
and then runs the length count `IkedaDuality.galois_eq`; two-sided Artinian is used only for finite
length on both sides.  N–Y Theorem 4.22 gives the stronger *left continuous ∧ right CS ∧ ACC on
left annihilators ⟹ QF*: the tagged `T_100155` below (row `T_100155/LOG.yaml`, citing it as
`T_100155/CITE_2.yaml`). -/

variable {R : Type u} [Ring R]

/-- **T_100155** (DaRT side codes `1 ∧ 1 ⟹ 0`): *Artinian (both sides) ∧ continuous (both sides) ⟹
quasi-Frobenius*. -/
theorem T_100155_artinian (h : (P_63.left R ∧ P_63.right R) ∧ (P_92.left R ∧ P_92.right R)) : P_19 R := by
  obtain ⟨⟨hL, hR⟩, hl, hr⟩ := h
  have : IsArtinianRing R := hL
  have : IsArtinianRing Rᵐᵒᵖ := hR
  exact UtumiQF.P_19_of_continuous hl hr

/-- **T_100155, left-Artinian variant** (no LOG row: the DaRT row `2,63 ∧ 1,92 ⟹ 19` is subsumed by
`T_100155_ny422`'s row): *left Artinian ∧ continuous (both sides) ⟹ quasi-Frobenius.*  Right Artinianness is not assumed: the
cover lemma `UtumiQF.rAnn_wcovBy` (semiperfect + continuous both sides, no chain condition) sends a
composition series of `_R R` to a chain of right annihilators with simple-or-zero factors, so `R_R`
has finite length (`UtumiQF.isArtinianRing_op_of_continuous`); then `T_100155` applies.  This is a
special case of Nicholson–Yousif Thm 4.22 (3) ⟹ (1) (left Artinian gives ACC on left annihilators,
right continuous gives right CS). -/
theorem T_100155_left_artinian (h : P_63.left R ∧ (P_92.left R ∧ P_92.right R)) : P_19 R := by
  obtain ⟨hL, hl, hr⟩ := h
  have : IsArtinianRing R := hL
  exact T_100155_artinian ⟨⟨hL, UtumiQF.isArtinianRing_op_of_continuous hl hr⟩, hl, hr⟩

/-- **T_100155, generalized (row `T_100155/LOG.yaml`, DaRT side codes `2 ∧ 3 ∧ 2 ⟹ 0`):** *left
continuous ∧ right CS ∧ ACC on left annihilators ⟹ quasi-Frobenius* — Nicholson–Yousif,
*Quasi-Frobenius Rings* (2003), Theorem 4.22 (3) ⟹ (1) (N–Y assume only right *min*-CS, which
DaRT does not record).  Proof in `DartLean/Slop/Injectivity/NYTheorem422.lean`
(`NY422.P_19_of_continuous_of_cs`). -/
@[dart_ring_theorem]
theorem T_100155 (h : P_92.left R ∧ P_110.right R ∧ P_89.left R) : P_19 R :=
  NY422.P_19_of_continuous_of_cs h.1 h.2.1 h.2.2

end DartLean
