module

public import DartLean.Slop.Dimension.CatenaryDimOne
public import DartLean.Slop.Excellence.GRingModPrimes
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

universe u

namespace DartLean

/-! # `T_100332` — a one-dimensional Nagata ring is excellent

**Source.** R. C. Heitmann, *A locally Nagata PID that is not Nagata*, J. Pure Appl. Algebra
226 (2022), no. 9, 106985, **Proposition 1.1**: *"A one dimensional Nagata ring `R` is
excellent."*

**Generalization.** `T_100332_le_one` proves the statement for classical Krull dimension `≤ 1`
(dimension `0` is the Artinian case, already derivable in DaRT, so the row stays `= 1`).

**Route** (Heitmann's proof, with the G-ring half done without analytic unramification):
* universally catenary: `isUniversallyCatenaryRing_of_krullDimLE_one` (Matsumura,
  *Commutative Ring Theory*, Theorem 31.7, Corollary 2);
* J-2: `isJ2_of_krullDimLE_one_of_universallyJapanese` (`DartLean/Slop/Excellence/JTwoDimOne.lean`; Stacks
  [07PJ](https://stacks.math.columbia.edu/tag/07PJ) (5));
* G-ring: `isGrothendieckRing_of_universallyJapanese_of_krullDimLE_one`
  (`DartLean/Slop/Excellence/GRingModPrimes.lean`) — formal fibres are checked on the domains `R ⧸ 𝔮`, each
  of which is a finite-type `R`-algebra, hence N-2, and of dimension `≤ 1`.

**Not an iff**, hence `variety: 0`: a complete Noetherian local ring of dimension `2` is
excellent but not of dimension 1.
-/

variable {R : Type u} [Ring R]

/-- The `≤ 1` form of **T_100332**: a Nagata ring of classical Krull dimension `≤ 1` is excellent. -/
theorem T_100332_le_one (h : P_140 R ∧ ringClassicalKrullDim R ≤ 1) : P_136 R := by
  obtain ⟨⟨hcomm, hJ, hN⟩, hdim⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hN' : IsNoetherianRing R := hN
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [← ringClassicalKrullDim_eq_ringKrullDim]; exact_mod_cast hdim)
  obtain ⟨_, hJ'⟩ := hJ
  exact ⟨hcomm, ⟨isGrothendieckRing_of_universallyJapanese_of_krullDimLE_one R hJ',
    isJ2_of_krullDimLE_one_of_universallyJapanese R hJ'⟩,
    isUniversallyCatenaryRing_of_krullDimLE_one R⟩

/-- **T_100332** (`T_100332/LOG.yaml`): *"ring is Nagata AND has Krull dimension (classical) 1
`===>` ring is excellent."* -/
@[dart_ring_theorem]
theorem T_100332 (h : P_140 R ∧ ringClassicalKrullDim R = 1) : P_136 R :=
  T_100332_le_one ⟨h.1, h.2.le⟩

end DartLean
