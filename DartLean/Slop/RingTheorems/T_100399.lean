module

public import DartLean.RingProperties.P_140.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.AlmostDedekindDimOne
public import DartLean.Slop.RingTheorems.T_100399.NagataSemilocalDimTwoJ2

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The `≤ 2` form of **T_100399**: a semilocal Nagata ring of classical Krull dimension `≤ 2` is
J-2. -/
theorem T_100399_le_two (h : P_140 R ∧ P_24 R ∧ ringClassicalKrullDim R ≤ 2) : P_134 R := by
  obtain ⟨⟨hcomm, hJ, hN⟩, hsl, hdim⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hN' : IsNoetherianRing R := hN
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  obtain ⟨_, hJ'⟩ := hJ
  exact ⟨hcomm, NagataDimTwo.isJ2_of_semilocal_dim_le_two R hJ'
    (AlmostDedekindDim.finite_maximal_of_P_24 hsl) hdim⟩

/-- **T_100399** (not a DaRT `LOG` id; the proposed row is `T_100399/LOG.yaml`): *"ring is Nagata
AND ring is semilocal AND has Krull dimension (classical) 2 `===>` ring is J-2."*

**Source.** The Stacks Project (DaRT `PUB_000108`), tag
[07PC](https://stacks.math.columbia.edu/tag/07PC), (4) ⟹ (1) (Nagata's criterion for J-2),
applied with the finite models `R'` = the integral closure of `R ⧸ 𝔭` in a finite extension of
`κ(𝔭)`: such an `R'` is a Noetherian normal semilocal domain of dimension `≤ 2`, hence J-0
(`NagataDimTwo.isJ0_of_normal_semilocal_dim_le_two`).  The bound is sharp: J. Nishimura, *A few
examples of local rings, I*, Kyoto J. Math. 52 (2012) 51–87, Example 2.11.

**Generalization.** `T_100399_le_two` proves it for dimension `≤ 2` (dimensions `0, 1` are
already derivable in DaRT via `T_100332`). -/
@[dart_ring_theorem]
theorem T_100399 (h : P_140 R ∧ P_24 R ∧ ringClassicalKrullDim R = 2) : P_134 R :=
  T_100399_le_two ⟨h.1, h.2.1, h.2.2.le⟩

end DartLean
