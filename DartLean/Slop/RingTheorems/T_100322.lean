module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Radicals.CampsDicksWF

@[expose] public section

universe u

namespace DartLean

/-! # `T_100322` — ACC on annihilators (right) + co-Hopfian (right) ⟹ semilocal

**Citation** (`T_100322/CITE.yaml`): R. Camps and W. Dicks, *On semilocal rings*, Israel J. Math.
81 (1993) 203–211, Theorem 3 (via Theorem 1 (d) ⟹ (f) ⟹ (a)): a ring in which every non-unit is
a zero-divisor on the appropriate side and the annihilators of elements satisfy the maximum
condition with respect to summands is semilocal; ACC on annihilators gives the maximum condition.

**Statement vs. entry.**  Generalized.  T_100322 (J. T. Stafford, *Noetherian full quotient rings*,
Proc. London Math. Soc. (3) 44 (1982) 385–404, Proposition 2.11) reads
`P_51 ∧ P_89 (both sides) ∧ P_83.right ⟹ P_24`; `T_100322` drops the polynomial identity and the
left ACC on annihilators.  The literal entry is `T_100322_entry`.  (Stafford's own hypothesis
"every regular element is a unit" is weaker than co-Hopfian; with it the PI hypothesis is needed,
cf. Stafford's Example 6.4 quoted by Camps–Dicks.) -/

variable {R : Type u} [Ring R]

/-- **T_100322, generalized** (Camps–Dicks Thm. 3): ACC on right annihilators ∧ right co-Hopfian ⟹
semilocal. -/
@[dart_ring_theorem]
theorem T_100322 : P_89.right R ∧ P_83.right R → P_24 R := fun ⟨h89, h83⟩ => by
  have := CampsDicks.isSemisimpleRing_quotient_jacobson_of_P89_P83 (R := Rᵐᵒᵖ) h89 h83
  exact (P_24.symmetric_iff R).mpr (inferInstance : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ))

/-- **T_100322 as stated** (Stafford 1982, Prop. 2.11, with co-Hopfian for "own full quotient
ring"): polynomial identity ∧ ACC on annihilators (both sides) ∧ right co-Hopfian ⟹ semilocal. -/
theorem T_100322_entry : P_51 R ∧ (P_89.left R ∧ P_89.right R) ∧ P_83.right R → P_24 R :=
  fun ⟨_, ⟨_, h89⟩, h83⟩ => T_100322 ⟨h89, h83⟩

end DartLean
