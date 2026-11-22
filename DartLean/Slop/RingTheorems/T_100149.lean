module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.CommutativeAlgebra.CohenMacaulayLowDim
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.RingProperties.P_118.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100149` — a two-dimensional Noetherian normal ring is Cohen–Macaulay

**Citation** (`T_100149/CITE.yaml`): H. Matsumura, *Commutative Ring Theory*, Cambridge (1986),
Exercise 17.3, p. 139: *"A two-dimensional normal ring is CM"* (rings in §17 are Noetherian).

**Proof** (`isCohenMacaulayRing_of_normal_of_ringKrullDim_le_two`,
`DartLean/Slop/CommutativeAlgebra/CohenMacaulayLowDim.lean`), Serre-free: at a prime, `A = R_𝔭` is a Noetherian
integrally closed local domain of dimension `≤ 2`.  Dimension `≤ 1` is the domain case
(`isCohenMacaulayLocalRing_of_isDomain_of_krullDimLE_one`).  In dimension `2`, pick `0 ≠ x ∈ 𝔪`;
each associated prime of `A ⧸ xA` has a DVR localization (Stacks 031T,
`isDiscreteValuationRing_localization_of_mem_associatedPrimes`), hence height `1 ≠ ht 𝔪`, so by
prime avoidance `𝔪` contains a `A ⧸ xA`-regular `y`, and `x, y` gives `depth ≥ 2 = dim`.

**Sides.** `P_117`/`P_118` are `commutative_only`; only `P_64.left` is used.

**Statement vs entry:** same row; the Lean core `T_100149_le_two` is the `DIM_000001 ≤ 2` form
(values `0`/`1` already follow in DaRT). -/

variable {R : Type u} [Ring R]

/-- **T_100149, uniform form**: Noetherian ∧ classical Krull dimension `≤ 2` ∧ normal ⟹ Cohen–Macaulay. -/
theorem T_100149_le_two (hnoeth : P_64.left R) (hdim : ringClassicalKrullDim R ≤ 2)
    (h118 : P_118 R) : P_117 R := by
  obtain ⟨hcomm, hn⟩ := h118
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hnoeth
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  exact ⟨hcomm, inferInstance, isCohenMacaulayRing_of_normal_of_ringKrullDim_le_two R hn hdim⟩

/-- **T_100149** (DaRT side codes `1, 0, 0 ⟹ 0`): *Noetherian (both sides) ∧ Krull dimension
(classical) `= 2` ∧ normal ⟹ Cohen–Macaulay*. -/
@[dart_ring_theorem]
theorem T_100149 : P_64.left R ∧ P_64.right R ∧ ringClassicalKrullDim R = 2 ∧ P_118 R →
    P_117 R := fun ⟨hn, _, hd, h⟩ => T_100149_le_two hn hd.le h

end DartLean
