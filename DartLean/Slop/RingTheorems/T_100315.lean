module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100315` — a semiprime ring with essential left socle is semiprimitive

**Citation** (`T_100315/CITE.yaml`): A. A. Tuganbaev, *Rings whose nonzero modules have maximal
submodules*, J. Math. Sci. 109 (2002), no. 3, 1589–1640, Remark 2.3(4): if `A` is semiprime and
`Soc(_A A)` is an essential left ideal, then `A` is semiprimitive.

The statement is exactly the entry (side `0 ∧ 2 ⟹ 0`); the mirror (essential right socle) is
`T_100315_right`.  No generalization.  Proof (different from Tuganbaev's, which uses idempotent
generators of minimal left ideals): `J(R)` kills the left socle `S` (`jacobson_mul_socle_eq_zero`),
so for `a ∈ J ∩ S` and any `r`, `a r a = (a r) a ∈ J S = 0`, whence `a = 0` by semiprimeness;
`J ∩ S = 0` with `S` essential forces `J = 0`. -/

variable {R : Type u} [Ring R]

/-- **T_100315** (DaRT side codes `0 ∧ 2 ⟹ 0`): *semiprime ∧ essential left socle ⟹
semiprimitive*. -/
@[dart_ring_theorem]
theorem T_100315 : P_11 R ∧ P_101.left R → P_6 R := by
  rintro ⟨hs, he⟩
  change Ring.jacobson R = ⊥
  by_contra hJ
  refine he _ hJ (eq_bot_iff.mpr fun a ha => ?_)
  obtain ⟨haS, haJ⟩ := ha
  exact (Submodule.mem_bot R).mpr
    (hs a fun r => jacobson_mul_socle_eq_zero ((Ring.jacobson R).mul_mem_right r haJ) haS)

/-- Mirror of `T_100315`: *semiprime ∧ essential right socle ⟹ semiprimitive*. -/
theorem T_100315_right : P_11 R ∧ P_101.right R → P_6 R := fun ⟨hs, he⟩ =>
  (P_6.symmetric_iff R).mpr (T_100315 ⟨(P_11.symmetric_iff R).mp hs, he⟩)

end DartLean
