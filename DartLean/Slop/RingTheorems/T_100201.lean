module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Dimension.LocalAnnihilatorDomain
public import DartLean.Slop.RingTheorems.T_100201.SniderLocalDomain

@[expose] public section

universe u

namespace DartLean

/-! # `T_100201` — a Noetherian local ring of global dimension `≤ 2` is a domain

**Citation** (`T_100201/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS (1999), Theorem 14.23 (Ramras [74], Snider [88]), p. 211: *"If
`R` is a right and left Noetherian local ring of global dimension `n < 3`, then `R` is a
domain."*  Primary source for dimension 2: M. Ramras, *Orders with finite global dimension*,
Pacific J. Math. 50 (1974), 583–588, Proposition 7 with Corollary 5.

**Statement vs. the entry.**  `T_100201_le` is the entry as stated (right global dimension `≤ 2`);
the tagged rows are its exact values, `T_100201` (`LOG.yaml`, `2`) and `T_100201_2` (`LOG_2.yaml`,
`3`, below).  `T_100201_left` is its left–right mirror (so the rows carry `symmetric: false`).
Strengthenings beyond the source:
* only the **one-sided** global dimension is used (Ramras assumes both the left and the right one
  are `2`; for a two-sided Noetherian ring they agree by Auslander's theorem, which is not needed
  here);
* for global dimension `≤ 1` **no chain condition** is needed:
  `T_100201_le_one` — a one-sided hereditary local ring is a domain.
The generalization to global dimension `3` (Snider 1988) is `T_100201_dim_three` (row
`T_100201/LOG_2.yaml`, `DIM_000004` = 3, right global dimension) with its mirror
`T_100201_dim_three_left`; see `DartLean/Slop/RingTheorems/T_100201/SniderLocalDomain.lean`.

**Proof** (`isDomain_of_globalDimension_le_two`, applied to `Rᵐᵒᵖ`): not Ramras's.  Global
dimension `≤ 2` makes every left annihilator `l(x)` projective, hence (local, finite uniform
dimension) `0` or `S u` with `l(u) = 0`.  The left singular ideal `Z` is nilpotent; if `Z ≠ 0` pick
`x ≠ 0` with `Z x = 0`, so `Z ≤ l(x) = S u`, `u ∈ J`, and `Z = Z u` as a right ideal; right
Noetherian + Nakayama force `Z = 0`.  Then any `a b = 0`, `b ≠ 0` has `l(b) = 0`, since otherwise
`l(b) ⊇ S u` is essential and `b ∈ Z`. -/

variable {R : Type u} [Ring R]

private theorem P_8_of_op (h : IsDomain Rᵐᵒᵖ) : P_8 R :=
  P_8.well_defined (RingEquiv.opOp R).symm (P_8.symmetric h)

/-- **`T_100201`** (entry **T_100201**): a left and right Noetherian local ring of **right** global
dimension `≤ 2` is a domain. -/
theorem T_100201_le (hN : P_64.left R ∧ P_64.right R) (hloc : P_23 R)
    (hgl : globalDimension.{u} Rᵐᵒᵖ ≤ 2) : P_8 R := by
  have : IsNoetherianRing Rᵐᵒᵖ := hN.2
  have : IsLocalRing R := hloc
  exact P_8_of_op (isDomain_of_globalDimension_le_two ((RingProperty.left_iff_right_op R).mp hN.1) hgl)

/-- The left–right mirror of `T_100201`: **left** global dimension `≤ 2`. -/
theorem T_100201_left (hN : P_64.left R ∧ P_64.right R) (hloc : P_23 R)
    (hgl : globalDimension.{u} R ≤ 2) : P_8 R := by
  have : IsNoetherianRing R := hN.1
  have : IsLocalRing R := hloc
  exact isDomain_of_globalDimension_le_two hN.2 hgl

/-- **`T_100201_le` without the Noetherian hypotheses, for `≤ 1`**: a local ring of
right global dimension `≤ 1` (i.e. right hereditary) is a domain. -/
theorem T_100201_le_one (hloc : P_23 R) (hgl : globalDimension.{u} Rᵐᵒᵖ ≤ 1) : P_8 R := by
  have : IsLocalRing R := hloc
  exact P_8_of_op (isDomain_of_isLocalRing_of_globalDimension_le_one hgl)

/-- The left–right mirror of `T_100201_le_one`. -/
theorem T_100201_le_one_left (hloc : P_23 R) (hgl : globalDimension.{u} R ≤ 1) : P_8 R := by
  have : IsLocalRing R := hloc
  exact isDomain_of_isLocalRing_of_globalDimension_le_one hgl

/-- **`T_100201_dim_three`** (row `T_100201/LOG_2.yaml`, generalization of **T_100201**): a left and
right Noetherian local ring of **right** global dimension `≤ 3` is a domain.

Source: R. L. Snider, *Noncommutative regular local rings of dimension 3*, Proc. Amer. Math.
Soc. 104 (1988), 49–50 (Faith, *Rings and Things*, Thm 14.23).  Snider assumes the (two-sided)
global dimension is `3`; only the right one is used here — the left one is then `≤ 3` by
Auslander's theorem (`globalDimension_le_globalDimension_op`).  Proof: `isDomain_of_globalDimension_le_three`. -/
theorem T_100201_dim_three (hN : P_64.left R ∧ P_64.right R) (hloc : P_23 R)
    (hgl : globalDimension.{u} Rᵐᵒᵖ ≤ 3) : P_8 R := by
  have : IsNoetherianRing R := hN.1
  have : IsLocalRing R := hloc
  exact isDomain_of_globalDimension_le_three R hN.2
    ((globalDimension_le_globalDimension_op R).trans hgl)

/-- The left–right mirror of `T_100201_dim_three`: **left** global dimension `≤ 3`. -/
theorem T_100201_dim_three_left (hN : P_64.left R ∧ P_64.right R) (hloc : P_23 R)
    (hgl : globalDimension.{u} R ≤ 3) : P_8 R := by
  have : IsNoetherianRing R := hN.1
  have : IsLocalRing R := hloc
  exact isDomain_of_globalDimension_le_three R hN.2 hgl

/-- **T_100201** (`T_100201/LOG.yaml`), the row's exact value `2` of `T_100201_le`. -/
@[dart_ring_theorem]
theorem T_100201 :
    P_64.left R ∧ P_64.right R ∧ P_23 R ∧ globalDimension.{u} Rᵐᵒᵖ = 2 → P_8 R :=
  fun ⟨hl, hr, h, hgl⟩ => T_100201_le ⟨hl, hr⟩ h hgl.le

/-- **T_100201_2** (`T_100201/LOG_2.yaml`), the row's exact value `3` of `T_100201_dim_three`. -/
@[dart_ring_theorem]
theorem T_100201_2 :
    P_64.left R ∧ P_64.right R ∧ P_23 R ∧ globalDimension.{u} Rᵐᵒᵖ = 3 → P_8 R :=
  fun ⟨hl, hr, h, hgl⟩ => T_100201_dim_three ⟨hl, hr⟩ h hgl.le

end DartLean
