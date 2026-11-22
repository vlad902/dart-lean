module

public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.PI.PISemiprimeNil

@[expose] public section

universe u

namespace DartLean

/-! # `T_100692` — NI ∧ PI ⟹ 2-primal

**Proof.**  In an NI ring the nilpotent elements form an ideal, in particular a set of nilpotents
closed under left multiplication.  In any PI ring such a set lies in the prime radical
(`PISemiprimeNil.mem_primeRadical_of_mul_left_closed`: each `R ⧸ P`, `P` prime, is a prime PI ring,
hence left Goldie by Posner's theorem, and a prime left Goldie ring has no nonzero nil one-sided
ideal).  So every nilpotent lies in every prime ideal, and `NITwoPrimal.P_34_of_P_33` (Shin's
"nilpotents = prime radical ⟹ 2-primal") finishes.

**Citation.**  E. C. Posner, *Prime rings satisfying a polynomial identity*, Proc. Amer. Math.
Soc. **11** (1960) 180–183 (a prime PI ring is a (left and right) Goldie ring), combined with
A. W. Chatters and C. R. Hajarnavis, *Rings with Chain Conditions*, Pitman (1980), Theorem 1.7 (a
semiprime ring with ACC on annihilators has no nonzero nil one-sided ideals).  The combination
"in a PI ring every nil one-sided ideal lies in the prime radical" is J. C. McConnell and
J. C. Robson, *Noncommutative Noetherian Rings*, Cor. 13.2.6(ii), which is the form used here.
-/

namespace NIPITwoPrimal

variable {R : Type u} [Ring R]

/-- In an NI PI ring every nilpotent element lies in every prime two-sided ideal. -/
theorem mem_of_isNilpotent (hNI : P_33 R) (hpi : P_51 R) (P : TwoSidedIdeal R)
    (hP : IsPrimeIdeal P) (x : R) (hx : IsNilpotent x) : x ∈ P :=
  primeRadical_le hP <| PISemiprimeNil.mem_primeRadical_of_mul_left_closed hpi
    (S := {a : R | IsNilpotent a}) (fun a ha r => hNI.2.1 a r ha) (fun _ ha => ha) x hx

end NIPITwoPrimal

/-- **T_100692**: an NI ring satisfying a polynomial identity is 2-primal. -/
@[dart_ring_theorem]
theorem T_100692 {R : Type u} [Ring R] : P_33 R ∧ P_51 R → P_34 R :=
  fun ⟨hNI, hpi⟩ => NITwoPrimal.P_34_of_P_33 hNI (NIPITwoPrimal.mem_of_isNilpotent hNI hpi)

end DartLean
