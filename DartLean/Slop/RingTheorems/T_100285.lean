module

public import DartLean.Slop.Modules.FlatLocalChain
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Modules.FlatKernelNoncomm

@[expose] public section

universe u

namespace DartLean

/-! # `T_100285` — a local ring of weak global dimension `≤ 1` is a domain

**Citation** (`T_100285/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 6.18(3) (stated there for local rings whose 2-generated right ideals
are flat; weak global dimension `≤ 1` makes every one-sided ideal flat).

`DIM_000005` is `weakGlobalDim R` (flat dimensions of left modules, `DartLean/Slop/Dimension/GlobalDimension.lean`).
Proof: weak global dimension `≤ 1` ⟹ every left ideal is flat
(`isFlat_ideal_of_weakGlobalDim_le_one`, any ring); in a local ring the relation
`b · a = 0` in the flat module `R a` is trivial, `a = ∑ cⱼ dⱼ a` with `b cⱼ = 0`; if `b ≠ 0`
the `cⱼ` are non-units, so `a = 0` (`FlatLocalChain.isDomain_of_flat`).  `T_100285_le` is stated
for `≤ 1`, the tagged row `T_100285` for `= 1`; only principal left ideals need to be flat. -/

variable {R : Type u} [Ring R]

/-- **T_100285**: weak global dimension `≤ 1` ∧ local ⟹ domain. -/
theorem T_100285_le : weakGlobalDim R ≤ 1 ∧ P_23 R → P_8 R := by
  rintro ⟨hw, hloc⟩
  have : IsLocalRing R := hloc
  exact FlatLocalChain.isDomain_of_flat fun a =>
    isFlat_ideal_of_weakGlobalDim_le_one hw _

/-- **T_100285** (`T_100285/LOG.yaml`), the row's exact value `1` of `T_100285_le`. -/
@[dart_ring_theorem]
theorem T_100285 : P_23 R ∧ weakGlobalDim R = 1 → P_8 R := fun ⟨h, hw⟩ =>
  T_100285_le ⟨hw.le, h⟩

end DartLean
