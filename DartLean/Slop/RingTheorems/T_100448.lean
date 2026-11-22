module

public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100448` — nilpotent Jacobson radical is the prime radical


**Citation** (`T_100448/CITE.yaml`): Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
Lemma (4.11) (a nil one-sided ideal lies in `rad R`; the prime radical is nil, so it lies in
`J`) with Definition (10.13) (the prime radical is the intersection of the prime ideals, each
of which contains every nilpotent ideal). The proof is `primeRadical_eq_jacobson_of_isNilpotent`
in `DartLean/Slop/Radicals/FiniteRingData.lean`.

**Strengthening.** Proved as an equation of the two recorded values, which is what the two `LOG`
rows say. `J` = prime radical does not give back a nilpotent `J`: in
`k[x₁, x₂, …]/(x₁, x₂², x₃³, …)` the maximal ideal is nil, so it is both `J` and the prime
radical, yet it is not nilpotent. -/

variable {R : Type u} [Ring R]

/-- **T_100448**: if the Jacobson radical is nilpotent (`PROP_000021`), it is the prime radical. -/
@[dart_ring_theorem]
theorem T_100448 : P_21 R → (Ring.jacobson R : Set R) = primeRadical R :=
  fun h => by rw [primeRadical_eq_jacobson_of_isNilpotent h]

end DartLean
