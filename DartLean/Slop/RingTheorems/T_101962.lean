module

public import DartLean.Slop.RingTheorems.T_101961
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.RingProperties.P_1.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101962` — a commutative left dual ring of Krull dimension `3` is J-1

**Statement.** *"ring is commutative AND ring is dual on the left AND has Krull dimension
(classical) 3 `===>` ring is J-1"* (`T_101962/LOG.yaml`).  The right-handed mirror is
`T_101962_right`.  `T_101962_le_three` proves the uniform form for classical Krull dimension
`≤ 3`; the `dim = 0, 1, 2` cases also follow from `T_100048` (a ring of Krull dimension `≤ 2` is
catenary) and `T_101961` (a catenary dual ring is J-1).

**Strengthening.**  `T_101961_finiteDim` proves the result for every finite classical Krull
dimension, and more generally `AB5Ring.isOpen_regularLocus` proves it for every commutative
ring of finite Krull dimension whose ideal lattice is AB5\* (lower continuous); duality enters
only through `AB5Ring.isAB5Star_of_P91`.  The dimension hypothesis cannot be dropped:
`R_101182` is dual and not J-1.

**Proof.**  Immediate from `T_101961_finiteDim`: `P_1` and `P_91.left` give a commutative dual
ring, hence an AB5\* ideal lattice, and the Krull-dimension bound feeds the finite-dimensional
AB5\* theorem.  `T_101962` records the exact-dimension-3 row; `T_101962_le_three` is the
stronger `≤ 3` form.

**Citation.**  No published source is known; the proof is this project's own, following the
AB5\* argument in `DartLean/Slop/Completion/AB5StarJ1.lean`.  The background references of
`T_101961` are Hajarnavis–Norton 1985, Ánh–Herbera–Menini 1998 and 2002, Nicholson–Yousif 1999,
and Zelinsky 1953. -/

variable {R : Type u} [Ring R]

/-- **Commutative left dual rings of classical Krull dimension at most `3` are J-1** (the
uniform form of `T_101962`).  Immediate from `T_101961_finiteDim`. -/
theorem T_101962_le_three (hc : P_1 R) (hd : P_91.left R)
    (hdim : ringClassicalKrullDim R ≤ 3) : P_141 R :=
  T_101961_finiteDim hc hd 3 hdim

/-- **T_101962** (`0:1 ∧ 2:91 ∧ dim 3 ⟹ 0:141`): *a commutative left dual ring of classical
Krull dimension `3` is J-1.* -/
@[dart_ring_theorem]
theorem T_101962 : P_1 R ∧ P_91.left R ∧ ringClassicalKrullDim R = 3 → P_141 R :=
  fun ⟨hc, hd, hdim⟩ => T_101962_le_three hc hd (le_of_eq hdim)

/-- **T_101962, right-handed hypothesis** (the DaRT mirror). -/
theorem T_101962_right : P_1 R ∧ P_91.right R ∧ ringClassicalKrullDim R = 3 → P_141 R := by
  rintro ⟨hc, hd, hdim⟩
  have hc' : IsMulCommutative R := hc
  refine T_101962 ⟨hc, ?_, hdim⟩
  let : CommRing R := IsMulCommutative.instCommRing
  exact P_91.well_defined (RingEquiv.toOpposite R).symm hd

end DartLean
