module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.Dimension.CoherentWeakDimThree

@[expose] public section

universe u

namespace DartLean

/-! # `T_100411` — a coherent local ring of weak global dimension `2` or `3` is a GCD domain

**Citation** (`T_100411/CITE.yaml`): S. Glaz, *Commutative Coherent Rings*, LNM 1371, Springer
(1989), Cor. 6.2.10 (a coherent regular local ring is a GCD domain), with Cor. 2.5.6 and
Lemma 4.2.3.

**Proof** (`CoherentDimThree.isGCDDomain_of_coherent_of_isLocalRing`): coherence and weak global
dimension `≤ 3` give free resolutions `0 → Rᶜ → Rᵈ → I → 0` of every annihilator and every
`aR ∩ bR`.  An annihilator `ann x ≠ 0` with such a resolution is impossible for `x ≠ 0` (compare
maximal minors at primes minimal over `ann x` and over `ann y`, `0 ≠ y ∈ ann x`; Glaz Lemma 4.2.3),
so `R` is a domain; and `aR ∩ bR` with such a resolution is principal (Hilbert–Burch, with the
maximal minors having trivial inverse by the same minimal-prime argument; Glaz Cor. 6.2.10).

**Statement vs entry:** both rows (`n = 2, 3`) are proved, in the uniform form weak global
dimension `≤ 3` (`T_100411_le`).  Only **left** coherence is used (mirrors: `T_100411_right`,
`T_100411_2_right`). -/

variable {R : Type u} [Ring R]

/-- **T_100411, uniform form** (`n ≤ 3`): commutative ∧ left coherent ∧ local ∧ weak global
dimension `≤ 3` ⟹ GCD domain. -/
theorem T_100411_le (hcomm : P_1 R) (hcoh : P_87.left R) (hloc : P_23 R)
    (hw : weakGlobalDim R ≤ 3) : P_123 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsLocalRing R := hloc
  exact ⟨hcomm, CoherentDimThree.isGCDDomain_of_coherent_of_isLocalRing hcoh hw⟩

/-- **T_100411** (`n = 2` row): commutative ∧ coherent (left) ∧ local ∧ weak global dimension `2` ⟹
GCD domain. -/
@[dart_ring_theorem]
theorem T_100411 : P_1 R ∧ P_87.left R ∧ P_23 R ∧ weakGlobalDim R = 2 → P_123 R :=
  fun ⟨hcomm, hcoh, hloc, hw⟩ ↦ T_100411_le hcomm hcoh hloc (hw.le.trans (by norm_num))

/-- **T_100411** (`n = 3` row): commutative ∧ coherent (left) ∧ local ∧ weak global dimension `3` ⟹
GCD domain. -/
@[dart_ring_theorem]
theorem T_100411_2 : P_1 R ∧ P_87.left R ∧ P_23 R ∧ weakGlobalDim R = 3 → P_123 R :=
  fun ⟨hcomm, hcoh, hloc, hw⟩ ↦ T_100411_le hcomm hcoh hloc hw.le

/-- **Right** coherence suffices as well (uniform form). -/
theorem T_100411_le_right (hcomm : P_1 R) (hcoh : P_87.right R) (hloc : P_23 R)
    (hw : weakGlobalDim R ≤ 3) : P_123 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact T_100411_le hcomm (P_87.well_defined (RingEquiv.toOpposite R).symm hcoh) hloc hw

/-- The mirror of `T_100411`: **right** coherence. -/
theorem T_100411_right : P_1 R ∧ P_87.right R ∧ P_23 R ∧ weakGlobalDim R = 2 → P_123 R :=
  fun ⟨hcomm, hcoh, hloc, hw⟩ ↦ T_100411_le_right hcomm hcoh hloc (hw.le.trans (by norm_num))

/-- The mirror of `T_100411_2`: **right** coherence. -/
theorem T_100411_2_right : P_1 R ∧ P_87.right R ∧ P_23 R ∧ weakGlobalDim R = 3 → P_123 R :=
  fun ⟨hcomm, hcoh, hloc, hw⟩ ↦ T_100411_le_right hcomm hcoh hloc hw.le

end DartLean
