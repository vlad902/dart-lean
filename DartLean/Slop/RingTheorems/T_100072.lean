module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_31.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100072` — a one-sided Noetherian ring with von Neumann regular top is semilocal

**Citation** (`T_100072/CITE.yaml`): T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM 131, Springer (2001), Theorem (4.25), p. 62: semisimple rings are exactly the left (resp.
right) Noetherian von Neumann regular rings — applied to `R ⧸ J(R)`, which is a quotient of a
Noetherian ring and von Neumann regular by hypothesis.

The statement is exactly the entry (side `3`, `T_100072`), together with its mirror
`T_100072_left`; no generalization. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100072` (left-handed form): *left Noetherian ∧ top regular ⟹ semilocal*. -/
theorem T_100072_left : P_64.left R ∧ P_31 R → P_24 R := by
  rintro ⟨hnoeth, hreg⟩
  change IsNoetherianRing R at hnoeth
  change IsArtinianRing (R ⧸ Ring.jacobson R)
  have : IsNoetherianRing (R ⧸ Ring.jacobson R) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk (Ring.jacobson R))
      Ideal.Quotient.mk_surjective
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular hreg
  infer_instance

/-- **T_100072** (DaRT side codes `3, 0 ⟹ 0`): *right Noetherian ∧ top regular ⟹ semilocal*. -/
@[dart_ring_theorem]
theorem T_100072 : P_64.right R ∧ P_31 R → P_24 R := by
  rintro ⟨hnoeth, hreg⟩
  exact (P_24.symmetric_iff R).mpr (T_100072_left ⟨hnoeth, (P_31.symmetric_iff R).mp hreg⟩)

end DartLean
