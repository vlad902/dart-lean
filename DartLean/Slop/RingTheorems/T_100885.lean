module

public import DartLean.Slop.FPF.FPFNoetherianPrimeInvertible
public import DartLean.Slop.PI.SemiprimePICononsingular
public import DartLean.Slop.RingTheorems.T_29
public import DartLean.Slop.RingTheorems.T_100166

@[expose] public section

universe u

namespace DartLean

/-! # `T_100885` — a right Noetherian prime PI right FPF ring is hereditary

*"ring is polynomial identity AND ring is prime AND ring is Noetherian on the right AND ring is
finitely pseudo-Frobenius on the right ===> ring is hereditary on the left AND ring is hereditary
on the right"*.  Left Noetherian is implied by semiprime ∧ PI ∧ right Noetherian (`T_100166`).

**Source.**  None found (this project's proof).  It is the PI case of the one-sided statement
"Noetherian prime right FPF ⟹ hereditary" claimed by C. Faith and S. Page, *FPF Ring Theory:
Faithful Modules and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University
Press (1984), Theorem 4.6, whose printed proof has a gap (see `docs/errata.md`).

**Proof.**  The only missing input for the one-sided statement is left boundedness
(`FPFNoetherianPrime.hereditary_of_rightFPF_of_leftBounded`: right FPF + left bounded +
Noetherian + prime ⟹ hereditary on both sides, via Lenagan and Auslander).  For a prime PI left
Noetherian ring it holds: an essential left ideal `L` contains a regular element (Goldie), so
`r(L) = 0`, and then the nonzero ideal `R` meets `L ∩ Z(R)` in some `c ≠ 0`
(`PIRowen.exists_mem_center_inf`, Martindale's form of Rowen's theorem); `R c = c R` is a nonzero
two-sided ideal inside `L`. -/

namespace PIPrimeBounded

open FPFNoetherianPrime

variable {R : Type u} [Ring R]

/-- A prime PI left Noetherian ring is left bounded: every essential left ideal contains a
nonzero two-sided ideal. -/
theorem isLeftBounded_of_P_51 [Nontrivial R] (h51 : P_51 R) (h9 : P_9 R) (hN : P_64.left R)
    (L : Ideal R) (hL : IsEssential L) : ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L := by
  have hsemi := Goldie.semiprime_of_prime h9
  obtain ⟨c, hcL, hc⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    hsemi hN hL
  have hann : ∀ a : R, (∀ x ∈ L, x * a = 0) → a = 0 := fun a ha =>
    (mem_nonZeroDivisors_iff.mp hc).1 a (ha c hcL)
  obtain ⟨z, -, hzL, hz0, hzc⟩ := PIRowen.exists_mem_center_inf hsemi h51 hann
    (V := ⊤) (by
      intro h
      have : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ (by simp : (1 : R) ∈ (⊤ : TwoSidedIdeal R))
      exact one_ne_zero ((TwoSidedIdeal.mem_bot R).mp this))
  have hz : ∀ r : R, z * r = r * z := fun r => (Subring.mem_center_iff.mp hzc r).symm
  refine ⟨Ideal.span {z}, ⟨fun b hb => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    exact Ideal.mem_span_singleton'.mpr ⟨a * b, by rw [mul_assoc, ← hz b, mul_assoc]⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]; exact hz0
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hzL

theorem hereditary_of_P_51 (h51 : P_51 R) (h9 : P_9 R) (hNl : P_64.left R) (hNr : P_64.right R)
    (h79 : P_79.{u}.right R) : P_70.left R ∧ P_70.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton Rᵐᵒᵖ := MulOpposite.op_surjective.subsingleton
    exact ⟨fun _ => Module.Projective.of_free, fun _ => Module.Projective.of_free⟩
  · exact hereditary_of_rightFPF_of_leftBounded h79 hNl hNr h9
      (isLeftBounded_of_P_51 h51 h9 hNl)

end PIPrimeBounded

variable {R : Type u} [Ring R]

/-- **T_100885**: PI ∧ prime ∧ right Noetherian ∧ right FPF ⟹ hereditary (both sides). -/
@[dart_ring_theorem]
theorem T_100885 :
    P_51 R ∧ P_9 R ∧ P_64.right R ∧ P_79.{u}.right R → P_70.left R ∧ P_70.right R :=
  fun ⟨h51, h9, hNr, h79⟩ => PIPrimeBounded.hereditary_of_P_51 h51 h9
    (T_100166 ⟨T_29 h9, h51, hNr⟩) hNr h79

/-- Mirror of **T_100885**: PI ∧ prime ∧ left Noetherian ∧ left FPF ⟹ hereditary. -/
theorem T_100885_left :
    P_51 R ∧ P_9 R ∧ P_64.left R ∧ P_79.{u}.left R → P_70.left R ∧ P_70.right R := by
  rintro ⟨h51, h9, hNl, h79⟩
  have := T_100885 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff' R P_51).mp h51,
      (SymmetricRingProperty.symmetric_iff' R P_9).mp h9,
      (P_64.well_defined (RingEquiv.opOp R)) hNl,
      (P_79.well_defined (RingEquiv.opOp R)) h79⟩
  exact ⟨(P_70.well_defined (RingEquiv.opOp R).symm) this.2, this.1⟩

end DartLean
