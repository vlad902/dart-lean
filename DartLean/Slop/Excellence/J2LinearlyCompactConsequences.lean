module

public import DartLean.Slop.Excellence.J2LinearlyCompactDomain
public import DartLean.Slop.CommutativeAlgebra.PrimeQuotientCover
public import DartLean.Slop.RingProperties.P_139.Def

@[expose] public section

/-! # Consequences of "a J-2 linearly compact domain is complete Noetherian local"

For a commutative J-2 linearly compact ring `R` and a prime `P`, the quotient `R ⧸ P` is again
J-2 (a finite-type `R`-algebra) and linearly compact, and it is a domain, so by
`J2LC.isNoetherianRing_and_isAdicComplete_of_isJ2_of_P_170` it is a Noetherian complete local
domain.  Such a ring is universally catenary (`isUniversallyCatenaryRing_of_isAdicComplete`,
Stacks 0AW6) and universally Japanese (`J2LocalDomain.P_139_of_isAdicComplete`).  Checking both properties modulo every prime
(`IsUniversallyCatenaryRing.of_forall_isPrime_exists_quotient`,
`universallyJapanese_of_forall_isPrime_exists_quotient`) gives them for `R`. -/

universe u

open IsLocalRing

namespace DartLean

namespace J2LC

variable {R : Type u} [CommRing R]

/-- In a J-2 linearly compact commutative ring, every prime quotient is a Noetherian complete
local domain. -/
theorem quotient_isNoetherianRing_and_isAdicComplete (hJ : IsJ2 R) (hLC : P_170.left R)
    (P : Ideal R) [P.IsPrime] :
    ∃ _ : IsLocalRing (R ⧸ P), IsNoetherianRing (R ⧸ P) ∧
      IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) :=
  isNoetherianRing_and_isAdicComplete_of_isJ2_of_P_170
    (hJ.of_finiteType (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R P)
      (Ideal.Quotient.mkₐ_surjective R P)))
    (P_170_left_quotient hLC P)

/-- **A J-2 linearly compact commutative ring is universally catenary.** -/
theorem isUniversallyCatenaryRing_of_isJ2_of_P_170 (hJ : IsJ2 R) (hLC : P_170.left R) :
    IsUniversallyCatenaryRing R := by
  refine IsUniversallyCatenaryRing.of_forall_isPrime_exists_quotient fun P hP => ⟨P, le_rfl, ?_⟩
  obtain ⟨_, _, _⟩ := quotient_isNoetherianRing_and_isAdicComplete hJ hLC P
  exact isUniversallyCatenaryRing_of_isAdicComplete (R ⧸ P)

/-- **A J-2 linearly compact commutative ring is universally Japanese.** -/
theorem P_139_of_isJ2_of_P_170 (hJ : IsJ2 R) (hLC : P_170.left R) : P_139 R := by
  refine P_139_of_forall_isPrime_exists_quotient fun P hP => ⟨P, le_rfl, ?_⟩
  obtain ⟨_, _, _⟩ := quotient_isNoetherianRing_and_isAdicComplete hJ hLC P
  exact J2LocalDomain.P_139_of_isAdicComplete (R ⧸ P)

end J2LC

end DartLean
