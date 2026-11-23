module

public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.Rings.R_44.P_155
public import DartLean.Slop.Rings.R_44.P_156
public import DartLean.Slop.Rings.R_44.P_82
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

/-! # `R_125`: ring-property facts

Proofs of `P_m` facts about `R_125` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `R_125` is `R_44` (`R_125RingEquiv`), which is not semicommutative. -/
@[dart_ring_property]
theorem not_P_32_R_125 : ¬ P_32 R_125 :=
  fun h => not_P_32_R_44 (P_32.well_defined R_125RingEquiv h)

end

section

/-! ### `PROP_000073` (nonsingular) for `RING_000125`, transported from `RING_000044`. -/

/-- `PROP_000073` (nonsingular) holds for `RING_000125` on the right. -/
@[dart_ring_property]
theorem P_73_right_R_125 : P_73.right R_125 :=
  P_73.well_defined (RingEquiv.op R_125RingEquiv.symm) P_73_right_R_44

end

section

/-! ### `PROP_000082` (perfect) for `RING_000125`: `has_on_left = false`, `has_on_right = true`,
exactly as DART records it.

`RING_000125` as recorded *is* `RING_000044`, so both halves transport from `DartLean/Slop/Rings/R_44/P_82.lean`, where they are
proved from Lam's description of Bass's ring: the index-order products
`E_{0,1}E_{1,2}⋯E_{n,n+1} = E_{0,n+1}` never vanish, while a reverse product `aₙ ⋯ a₀` is killed
once `n` exceeds the column bound of `a₀`.

`RING_000044`'s own `PROP_000082` cells are recorded by DART with exactly the same values
(`has_on_left = false`, `has_on_right = true`, citing Lam, *A First Course in Noncommutative
Rings*, pp. 345–346), and `DartLean/Slop/Rings/R_44/P_82.lean` closes those too — an extra
data point for **H1**: this is a property row where *both* rings carry recorded values, and they
agree. -/

/-- `PROP_000082` (perfect) fails for `RING_000125` on the left. -/
@[dart_ring_property]
theorem not_P_82_left_R_125 : ¬ P_82.left R_125 :=
  fun h => R_44.not_P_82_left_R_44 (P_82.well_defined R_125RingEquiv h)

/-- `PROP_000082` (perfect) holds for `RING_000125` on the right. -/
@[dart_ring_property]
theorem P_82_right_R_125 : P_82.right R_125 :=
  P_82.well_defined (RingEquiv.op R_125RingEquiv.symm) R_44.P_82_right_R_44

end

section

/-! ### `PROP_000087` (coherent) for `RING_000125`, transported from `RING_000044`. -/

/-- `PROP_000087` (coherent) fails for `RING_000125` on the right. -/
@[dart_ring_property]
theorem not_P_87_right_R_125 : ¬ P_87.right R_125 :=
  fun h => not_P_87_right_R_44 (P_87.well_defined (RingEquiv.op R_125RingEquiv) h)

end

section

/-! ### `PROP_000090` (DCC annihilator) for `RING_000125`

`RING_000125` is `RING_000044` (`R_125RingEquiv`), which lacks ACC on left annihilators
(`not_P_89_left_R_44`); ACC on left annihilators is DCC on right annihilators (`T_120_mirror`). -/

/-- `PROP_000090` (DCC annihilator) fails for `RING_000125` on the right. -/
@[dart_ring_property]
theorem not_P_90_right_R_125 : ¬ P_90.right R_125 := fun h =>
  not_P_89_left_R_44 (T_120_mirror.mpr (P_90.well_defined (RingEquiv.op R_125RingEquiv) h))

end

section

open Module (End)

/-! ### `PROP_000099` (finitely generated socle) for `RING_000125`

`RING_000125` is `RING_000044` (`R_125RingEquiv`).  The left socle of `RING_000044` is the set of
top-row elements of `S` (`R_44_socle_eq`), and contains every `E₀ⱼ`.  Each socle element lies in
`S` and so has finitely many nonzero columns; "all columns `≥ N` vanish" is a left ideal, so a
finitely generated left ideal of socle elements has a common column bound `N`, while
`E_{0,N+1}` has a nonzero column `N + 1`. -/

end

section

/-- `R_125` is `R_44` (`R_125RingEquiv`), which is not Armendariz. -/
@[dart_ring_property]
theorem not_P_155_R_125 : ¬ P_155 R_125 :=
  fun h => not_P_155_R_44 (P_155.well_defined R_125RingEquiv h)

end

section

/-! ### `PROP_000156` (McCoy) for `RING_000125`

`RING_000125` is `RING_000044` (`R_125RingEquiv`), so both sides transport from
`DartLean/Slop/Rings/R_44/P_156.lean`. -/

/-- `PROP_000156` (McCoy) holds for `RING_000125` on the left. -/
@[dart_ring_property]
theorem P_156_left_R_125 : P_156.left R_125 :=
  P_156.well_defined R_125RingEquiv.symm P_156_left_R_44

end

section

/-! ### `PROP_000176` (semi-Noetherian) for `RING_000125`, transported from `RING_000044`. -/

/-- `PROP_000176` (semi-Noetherian) holds for `RING_000125` on the left. -/
@[dart_ring_property]
theorem P_176_left_R_125 : P_176.left R_125 :=
  P_176.well_defined R_125RingEquiv.symm P_176_left_R_44

end

end DartLean
