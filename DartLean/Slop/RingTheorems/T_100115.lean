module

public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.RingProperties.P_5.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100115` — left Kasch + right Rickart ⟹ semisimple

**Citation** (`T_100115/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Example 7.38(9), pp. 186–187: a left Kasch, right p.p.
(Rickart) ring is semisimple.

**Statement vs entry.**  Exactly the entry.  The mirror (right Kasch + left Rickart) holds via
`Rᵐᵒᵖ`, so `LOG.yaml` has `symmetric: false`.

Proof: if `r(a) = e R` then `f = 1 - e` satisfies `a f = a` and `r(a) ⊆ r(f)`, so N&Y
Prop. 1.46 (`exists_mul_eq_of_kasch`) gives `b a = f`, and `a = a f = a b a`: `R` is von Neumann
regular, hence left Rickart (`l(a) = R (1 - a b)`), hence left nonsingular; then `T_100103_left`
(left Kasch + left nonsingular ⟹ semisimple). -/

variable {R : Type u} [Ring R]

/-- **T_100115** (not a DaRT `LOG` id; rule in `T_100115/LOG.yaml`): Nicholson–Yousif, *Quasi-Frobenius
Rings*, Example 7.38(9) — a left Kasch, right Rickart ring is semisimple. -/
@[dart_ring_theorem]
theorem T_100115 : P_81.left R ∧ P_72.right R → P_5 R := fun ⟨hk, hr⟩ =>
  KaschNonsingular.isSemisimpleRing_of_kasch_of_rightRickart hk hr

end DartLean
