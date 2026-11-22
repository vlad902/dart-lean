module

public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Dimension.CoherentWeakDimThree

@[expose] public section

universe u

namespace DartLean

/-! # `T_100410` — a coherent commutative ring of weak global dimension `2` or `3` is normal

**Citation** (`T_100410/CITE.yaml`): S. Glaz, *Commutative Coherent Rings*, LNM 1371, Springer
(1989), Cor. 6.2.10 (a coherent regular local ring is a GCD domain), with Cor. 2.5.6, Lemma 4.2.3
and Thm 6.2.3.

**Proof** (`CoherentDimThree.localization_of_coherent`): `R_𝔭` is coherent and of weak global
dimension `≤ 3`, so every annihilator and every `aR_𝔭 ∩ bR_𝔭` has a free resolution
`0 → Rᶜ → Rᵈ → I → 0` (the third syzygy of a cyclic module is f.p. and flat, hence free).  From
such resolutions, by localizing at minimal primes over annihilators / colon ideals and a
Hilbert–Burch argument, `R_𝔭` is a GCD domain (`CoherentDimThree.isGCDDomain_of_coherent_of_isLocalRing`,
Glaz Lemma 4.2.3 and Cor. 6.2.10 specialized to resolutions of length one), hence integrally closed.

**Statement vs entry:** both rows (`n = 2, 3`) are proved, in the uniform form weak global
dimension `≤ 3` (`T_100410_le`; this also covers `n ≤ 1`).  Only **left** coherence is used
(mirrors: `T_100410_right`, `T_100410_2_right`). -/

variable {R : Type u} [Ring R]

/-- **T_100410, uniform form** (`n ≤ 3`): commutative ∧ left coherent ∧ weak global dimension `≤ 3`
⟹ normal. -/
theorem T_100410_le (hcomm : P_1 R) (hcoh : P_87.left R) (hw : weakGlobalDim R ≤ 3) :
    P_118 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  refine ⟨hcomm, fun p _ ↦ ?_⟩
  obtain ⟨_, _⟩ := CoherentDimThree.localization_of_coherent hcoh hw p
  exact ⟨inferInstance, inferInstance⟩

/-- **T_100410** (`n = 2` row): commutative ∧ coherent (left) ∧ weak global dimension `2` ⟹
normal. -/
@[dart_ring_theorem]
theorem T_100410 : P_1 R ∧ P_87.left R ∧ weakGlobalDim R = 2 → P_118 R :=
  fun ⟨hcomm, hcoh, hw⟩ ↦ T_100410_le hcomm hcoh (hw.le.trans (by norm_num))

/-- **T_100410** (`n = 3` row): commutative ∧ coherent (left) ∧ weak global dimension `3` ⟹
normal. -/
@[dart_ring_theorem]
theorem T_100410_2 : P_1 R ∧ P_87.left R ∧ weakGlobalDim R = 3 → P_118 R :=
  fun ⟨hcomm, hcoh, hw⟩ ↦ T_100410_le hcomm hcoh hw.le

/-- **Right** coherence suffices as well (uniform form). -/
theorem T_100410_le_right (hcomm : P_1 R) (hcoh : P_87.right R) (hw : weakGlobalDim R ≤ 3) :
    P_118 R := by
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact T_100410_le hcomm (P_87.well_defined (RingEquiv.toOpposite R).symm hcoh) hw

/-- The mirror of `T_100410`: **right** coherence. -/
theorem T_100410_right : P_1 R ∧ P_87.right R ∧ weakGlobalDim R = 2 → P_118 R :=
  fun ⟨hcomm, hcoh, hw⟩ ↦ T_100410_le_right hcomm hcoh (hw.le.trans (by norm_num))

/-- The mirror of `T_100410_2`: **right** coherence. -/
theorem T_100410_2_right : P_1 R ∧ P_87.right R ∧ weakGlobalDim R = 3 → P_118 R :=
  fun ⟨hcomm, hcoh, hw⟩ ↦ T_100410_le_right hcomm hcoh hw.le

end DartLean
