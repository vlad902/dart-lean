module

public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

namespace DartLean

universe u

namespace FIInjective

variable {R : Type u} [Ring R]

/-- **Nicholson & Yousif, *Quasi-Frobenius Rings*, Lemma 6.13 (1)⇒(3)**, mirrored to the left, in
N&Y's original strength: a **left simple-injective** (`P_107`), left Kasch (`P_81`) ring is a
left dual ring: `isLeftDualRing_of_simple_extends`. -/
theorem isLeftDualRing_of_p107_of_p81 (hfi : P_107.{u}.left R) (hk : P_81.left R) :
    IsLeftDualRing R :=
  isLeftDualRing_of_simple_extends hfi hk

end FIInjective

end DartLean
