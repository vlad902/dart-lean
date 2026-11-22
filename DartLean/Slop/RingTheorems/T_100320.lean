module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.ChainConditions.CampsDicks

@[expose] public section

universe u

namespace DartLean

/-! # `T_100320` — finite uniform dimension (right) + co-Hopfian (right) ⟹ semilocal

**Citation** (`T_100320/CITE.yaml`): R. Camps and W. Dicks, *On semilocal rings*, Israel J. Math.
81 (1993) 203–211, Theorem 3 (via Theorem 1 (c) ⟹ (a) with `M = R`): finite uniform dimension and
every non-unit a zero-divisor (on the appropriate side) ⟹ semilocal.

**Statement vs. entry.**  Generalized.  T_100320 (F. A. M. Al-Tayar, *The quotient ring of the ring of
a Morita context*, Comm. Algebra 10 (1982) 637–654, Corollary 1.7 = J. T. Stafford, *Noetherian
full quotient rings*, Proc. London Math. Soc. (3) 44 (1982) 385–404, Corollary 2.7(i)) reads
`P_64 (both sides) ∧ P_83.right ⟹ P_24`; `T_100320` replaces right Noetherian by finite right
uniform dimension and drops left Noetherian.  The literal entry is `T_100320_entry`.  (Stafford's
hypothesis "every regular element is a unit" is weaker than co-Hopfian; for it both Noetherian
sides are needed, Stafford's Example 6.4.) -/

variable {R : Type u} [Ring R]

/-- **T_100320, generalized** (Camps–Dicks Thm. 3): finite right uniform dimension ∧ right co-Hopfian
⟹ semilocal. -/
@[dart_ring_theorem]
theorem T_100320 : P_85.right R ∧ P_83.right R → P_24 R := fun ⟨h85, h83⟩ => by
  have := CampsDicks.isSemisimpleRing_quotient_jacobson_of_udim (R := Rᵐᵒᵖ) h85 h83
  exact (P_24.symmetric_iff R).mpr (inferInstance : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ))

/-- **T_100320 as stated** (Stafford 1982, Cor. 2.7(i), with co-Hopfian for "own full quotient
ring"): Noetherian (both sides) ∧ right co-Hopfian ⟹ semilocal. -/
theorem T_100320_entry : P_64.left R ∧ P_64.right R ∧ P_83.right R → P_24 R :=
  fun ⟨_, h64, h83⟩ => by
    have : IsNoetherianRing Rᵐᵒᵖ := h64
    exact T_100320 ⟨hasFiniteUniformDimension_of_isNoetherian, h83⟩

end DartLean
