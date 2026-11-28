module

public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.RingTheorems.T_100470
public import DartLean.Slop.RingTheorems.T_101465
public import DartLean.Slop.Socle.MarkovMaxPICoreLocal

@[expose] public section

namespace DartLean

/-! # Nil Jacobson radical and strong π-regularity in linearly compact rings

A nil left ideal has zero image in the semiprime quotient by the prime radical. In particular,
when the Jacobson radical is nil it coincides with the prime radical. The quotient by the
Jacobson radical is Artinian by linear compactness (the semilocality result of Zelinsky,
*Linearly compact modules and rings*, Propositions 2 and 11). Each prime factor is then
Artinian, so Fisher–Snider (*On the von Neumann regularity of rings with regular prime factor
rings*, Theorem 2.1) gives strong π-regularity. The converse holds in any ring.

The equivalence is proved here by combining these results. No published source for the
exact equivalence is known.
-/

universe u

variable {R : Type u} [Ring R]

/-- Every nil left ideal of a left linearly compact ring lies in the prime radical. -/
theorem LinearCompactNil.le_primeRadical (hLC : IsLinearlyCompact R R)
    (I : Ideal R) (hnil : ∀ x ∈ I, IsNilpotent x) : I ≤ (primeRadical R).asIdeal := by
  let K := (primeRadical R).asIdeal
  let q : R →+* R ⧸ K := Ideal.Quotient.mk K
  have hnil' : ∀ y ∈ I.map q, IsNilpotent y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hy
    exact (hnil x hx).map q
  have hzero := eq_bot_of_nil_leftIdeal (hLC.quotient K)
    MarkovMaxPICore.P_11_quotient_primeRadical (I.map q) hnil'
  intro x hx
  have hmem := Ideal.mem_map_of_mem q hx
  rw [hzero, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

/-- A left linearly compact ring with nil Jacobson radical has equal Jacobson and prime radicals. -/
theorem LinearCompactNil.jacobson_eq_primeRadical (hLC : IsLinearlyCompact R R)
    (hnil : P_22 R) : Ring.jacobson R = (primeRadical R).asIdeal :=
  le_antisymm (le_primeRadical hLC _ hnil) <|
    CenterTopRegular.le_jacobson_of_forall_isNilpotent fun _ hx =>
      isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx)

/-- A left linearly compact ring with nil Jacobson radical is strongly π-regular. -/
theorem LinearCompactNil.stronglyPiRegular (hLC : IsLinearlyCompact R R)
    (hnil : P_22 R) : P_45 R := by
  have hJ := jacobson_eq_primeRadical hLC hnil
  have := p24_of_isLinearlyCompact hLC
  refine FisherSnider.P_45_of_forall_isPrimeIdeal fun P hP => ?_
  let f : R ⧸ Ring.jacobson R →+* P.ringCon.Quotient :=
    Ideal.Quotient.lift _ P.ringCon.mk' fun x hx => by
      rw [hJ] at hx
      exact (MarkovMaxPI.mk'_eq_zero_iff P x).mpr (primeRadical_le hP hx)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := P.ringCon.mk'_surjective y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have := hf.isArtinianRing
  exact MarkovMaxPICore.P_148_left_and_P_45_of_isArtinianRing.2

/-- On a left linearly compact ring, nil Jacobson radical and strong π-regularity are equivalent. -/
@[dart_ring_theorem]
theorem T_101484 : P_170.left R ∧ P_22 R ↔ P_170.left R ∧ P_45 R :=
  and_congr_right_iff.mpr fun hLC =>
    ⟨LinearCompactNil.stronglyPiRegular ((p170_left_iff_isLinearlyCompact R).mp hLC),
     AbelianQDStronglyPiRegular.P_22_of_P_45⟩

/-- On a right linearly compact ring, nil Jacobson radical and strong π-regularity are equivalent. -/
theorem T_101484_right : P_170.right R ∧ P_22 R ↔ P_170.right R ∧ P_45 R := by
  rw [P_22.symmetric_iff' R, P_45.symmetric_iff' R]
  exact T_101484 (R := Rᵐᵒᵖ)

end DartLean
