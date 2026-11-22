module

public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingTheorems.T_18
public import DartLean.Slop.RingTheorems.T_100015
public import DartLean.Slop.PI.PISurjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100820` — top simple ∧ PI ⟹ top simple Artinian

**Proof.**  `Q = R ⧸ J(R)` is a simple ring, hence left primitive (`T_18`), and a PI ring, as a
homomorphic image of one (`P51.P_51_of_surjective`).  By Kaplansky's theorem (`T_100015`;
Kaplansky, *Rings with a polynomial identity*, Bull. Amer. Math. Soc. 54 (1948), Theorem 1) a
primitive PI ring is simple Artinian, so `Q` is simple Artinian.  Cited to Kaplansky's Theorem 1,
which this applies to `R ⧸ J`.
-/

variable {R : Type u} [Ring R]

/-- **T_100820** (matching `T_100820/LOG.yaml`, side codes `0:29 ∧ 0:51 ⟹ 0:30`): *a top simple PI
ring is top simple Artinian.* -/
@[dart_ring_theorem]
theorem T_100820 : P_29 R ∧ P_51 R → P_30 R := fun ⟨h29, h51⟩ => by
  have hs : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  have h4 : P_4 (R ⧸ Ring.jacobson R) :=
    Kaplansky.P_4_of_P_74_of_P_51 (T_18 (R := R ⧸ Ring.jacobson R) hs).1
      (P51.P_51_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h51)
  exact ⟨h4.1, h4.2⟩

end DartLean
