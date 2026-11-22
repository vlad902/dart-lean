module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_175.Def
public import Mathlib.RingTheory.Nilpotent.Lemmas

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000541`: *"ring is reduced `===>` ring is NOT ?-ring."*

`P_10` (reduced) and `P_175` (DART's "?-ring") are both `SymmetricRingProperty`s (DART side code
`0` on both), so both are applied to `R` directly.

Mathematical content: clause (2) of DART's "?-ring" definition asks for a **nonzero** prime `P`
contained in every prime ideal of `R`.  A ?-ring is commutative, so `P` is then contained in the
intersection of all primes, which is the nilradical; in a reduced ring the nilradical is `0`, so
`P = ⊥`, contradicting `P ≠ ⊥`.  None of the other three clauses (arithmetical; `P` uniserial;
`R/P` an h-local domain; `R` not local) is used. -/
@[dart_ring_theorem]
theorem T_541 : P_10 R → ¬ P_175 R := by
  dsimp [P_10, P_175]
  rintro hred ⟨hcomm, -, ⟨P, hP0, hPprime, hPmin, -⟩, -⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine hP0 (le_bot_iff.mp ?_)
  have hle : P ≤ nilradical R := by
    rw [nilradical_eq_sInf]
    exact le_sInf fun Q hQ ↦ hPmin Q hQ
  rwa [nilradical_eq_zero R] at hle

end DartLean
