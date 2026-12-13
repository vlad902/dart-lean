module

public import DartLean.Slop.Annihilators.ArmendarizDual
public import DartLean.Slop.ChainConditions.PolynomialUniform
public import DartLean.Slop.Completion.AnnihilatorAvoidance
public import DartLean.Slop.RingTheorems.T_101463
public import DartLean.Slop.RingTheorems.T_101465

@[expose] public section

namespace DartLean

/-! # Linearly compact Armendariz rings are 2-primal

Pass to the quotient by the prime radical. It has no nonzero nil left ideals, so the
Armendariz coefficient argument related to Antoine, *Nilpotent elements and Armendariz
rings* (2008), Proposition 2.7, gives Armendariz in the quotient. In a uniform left ideal
of the quotient, the kernels of right multiplication by its own elements form a chain.
Linear compactness gives a maximal solvable system of equations whose witnesses bound all
its kernels from below. This yields an injective right multiplication on the ideal.
The essential annihilator intersections of an Armendariz ring of finite uniform dimension
then rule out nonzero square-zero elements.

The resulting 2-primality gives the NI property. No published source for the implication
using linear compactness was found.
-/

namespace LinearlyCompactArmendariz

open AnnihilatorAvoidance

variable {R : Type*} [Ring R]

private theorem cut_le_or_le (hA : P_155 R) {U : Ideal R} (hU : IsUniformSubmodule U)
    {p q : R} (hp : p ∈ U) (hq : q ∈ U) : cut U p ≤ cut U q ∨ cut U q ≤ cut U p := by
  by_contra! h
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ cut U p, x ∉ cut U q := by
    simpa only [IsMemLE.le_iff_mem_imp_mem, not_forall, not_imp, exists_prop] using h.1
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ cut U q, y ∉ cut U p := by
    simpa only [IsMemLE.le_iff_mem_imp_mem, not_forall, not_imp, exists_prop] using h.2
  obtain ⟨b, c, heq, hne⟩ := Shock.exists_common_left_multiple hU
    (U.mul_mem_left x hq) (U.mul_mem_left y hp)
    (fun hz => hx' (mem_cut.mpr ⟨(mem_cut.mp hx).1, hz⟩))
    (fun hz => hy' (mem_cut.mpr ⟨(mem_cut.mp hy).1, hz⟩))
  apply hne
  have hp0 : (b * x) * p = 0 := by rw [mul_assoc, (mem_cut.mp hx).2, mul_zero]
  have hq0 : (-(c * y)) * q = 0 := by rw [neg_mul, mul_assoc, (mem_cut.mp hy).2, mul_zero, neg_zero]
  have hmid : (b * x) * q + (-(c * y)) * p = 0 := by
    rw [neg_mul, mul_assoc, mul_assoc, heq, add_neg_cancel]
  simpa only [mul_assoc] using ArmendarizDual.mul_eq_zero_of_linear hA hp0 hq0 hmid

private theorem exists_mul_ne_zero (hS : P_11 R) {U X Y : Ideal R} (hU : IsUniformSubmodule U)
    (hX : X ≤ U) (hY : Y ≤ U) (hX0 : X ≠ ⊥) (hY0 : Y ≠ ⊥) :
    ∃ x ∈ X, ∃ y ∈ Y, x * y ≠ 0 := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hU.2 X Y hX hY hX0 hY0)
  have he : ∃ r : R, a * r * a ≠ 0 := by
    by_contra! h
    exact ha0 (hS a h)
  obtain ⟨r, hr⟩ := he
  exact ⟨a, ha.1, r * a, Y.mul_mem_left _ ha.2, by simpa only [mul_assoc] using hr⟩

private theorem isReduced (hA : P_155 R) (hLC : IsLinearlyCompact R R) (hS : P_11 R) :
    IsReduced R := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun a ha => ?_
  rw [sq] at ha
  by_contra hne
  let I : Ideal R := Submodule.span R {a}
  have hI0 : I ≠ ⊥ := by simpa [I, Submodule.span_singleton_eq_bot] using hne
  have hD := T_520 hLC
  obtain ⟨U, hUle, hU⟩ := exists_isUniformSubmodule hD hI0
  have hUa : U ≤ leftAnnihilator {a} :=
    hUle.trans (Submodule.span_le.mpr (by simpa [mem_leftAnnihilator_singleton] using ha))
  obtain ⟨p, hp, hcut⟩ := exists_cut_eq_bot (hLC.of_le U) hU.1
    (fun _ hp _ hq => cut_le_or_le hA hU hp hq)
    (fun _ _ hX hY hX0 hY0 => exists_mul_ne_zero hS hU hX hY hX0 hY0)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hUle hp)
  change r * a = p at hr
  have he := (ArmendarizGoldie.annihilator_inf_essential hA hD r a).2 U hUa hU.1
  rw [hr] at he
  apply he
  apply le_bot_iff.mp
  rw [← hcut]
  exact fun _ hx => mem_cut.mpr ⟨hx.2, mem_leftAnnihilator_singleton.mp hx.1.2⟩

end LinearlyCompactArmendariz

/-- An Armendariz ring that is left linearly compact is 2-primal. -/
@[dart_ring_theorem]
theorem T_102057 {R : Type*} [Ring R] : P_155 R ∧ P_170.left R → P_34 R := by
  rintro ⟨hA, hLC⟩
  let I := (primeRadical R).asIdeal
  let S := R ⧸ I
  have hSLC : IsLinearlyCompact S S := IsLinearlyCompact.quotient hLC I
  have hS : P_11 S := MarkovMaxPICore.P_11_quotient_primeRadical
  have hSA : P_155 S := ArmendarizPrimeRadical.P_155_quotient hA (by
    intro A hstable hnil a ha
    let J : Ideal S := Submodule.span S {a}
    have hJ : ∀ b ∈ J, IsNilpotent b := by
      intro b hb
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hb
      change r * a = b at hr
      rw [← hr]
      exact NITwoPrimal.isNilpotent_mul_swap (hnil _ (hstable a ha r))
    have hj0 := LinearCompactNil.eq_bot_of_nil_leftIdeal hSLC hS J hJ
    have haj : a ∈ J := Submodule.subset_span (Set.mem_singleton a)
    rwa [hj0, Submodule.mem_bot] at haj)
  let : IsReduced S := LinearlyCompactArmendariz.isReduced hSA hSLC hS
  refine ArmendarizPrimeRadical.P_34_of_isNilpotent_mem fun a ha => ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((ha.map (Ideal.Quotient.mk I)).eq_zero)

/-- An Armendariz ring that is right linearly compact is 2-primal. -/
theorem T_102057_right {R : Type*} [Ring R] : P_155 R ∧ P_170.right R → P_34 R :=
  fun ⟨hA, hLC⟩ => (P_34.symmetric_iff' R).mpr (T_102057 ⟨P_155.symmetric hA, hLC⟩)

end DartLean
