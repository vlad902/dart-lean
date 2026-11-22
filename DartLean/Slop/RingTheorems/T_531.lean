module

public import DartLean.Slop.RingProperties.P_164.Def
public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.RingTheorems.T_532

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000531`: *"ring is maximal ring AND ring is valuation ring `<==>`
ring is maximal valuation ring."*

All three properties (`P_171`, `P_173`, `P_164`) are `SymmetricRingProperty`s built with
`ofCommRingProperty` (DART side code `0`), so no sidedness is involved.

Unfolded, the two sides are

* LHS: `R` is commutative, linearly compact (`P_170`, *every finitely solvable system of
  congruences is solvable*) and a `PreValuationRing`;
* RHS: `R` is commutative, its ideal lattice is linearly ordered (`P_76`), and every
  *pairwise* solvable system of congruences is solvable (`CongruenceSolvable`).

This is the unquotiented analogue of `LOG_000532` and reuses its two bridges verbatim
(`DartLean/Slop/RingTheorems/T_532.lean`):

1. for commutative rings, `PreValuationRing` ⟺ linearly ordered ideal lattice
   (`ideal_total_of_preValuationRing` / `preValuationRing_of_ideal_total`);
2. linear compactness ⟺ congruence-solvability *in the presence of a total ideal order*
   (`linearlyCompact_of_congruenceSolvable` is unconditional; the converse
   `congruenceSolvable_of_linearlyCompact` genuinely needs totality — over a general ring
   "every pairwise-solvable system is solvable" is strictly stronger than "every
   finitely-solvable system is solvable", which is exactly why the equivalence is stated
   with the valuation hypothesis on both sides). -/
@[dart_ring_theorem]
theorem T_531 : P_171 R ∧ P_173 R ↔ P_164 R := by
  dsimp [P_171, P_173, P_164]
  constructor
  · rintro ⟨⟨hcomm, hlc⟩, _, hval⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have htot := ideal_total_of_preValuationRing hval
    exact ⟨hcomm, htot, congruenceSolvable_of_linearlyCompact htot hlc⟩
  · rintro ⟨hcomm, htot, hcong⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨⟨hcomm, linearlyCompact_of_congruenceSolvable hcong⟩,
      hcomm, preValuationRing_of_ideal_total htot⟩

end DartLean
