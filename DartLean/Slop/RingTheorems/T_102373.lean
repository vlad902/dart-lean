module

public import DartLean.Slop.Divisibility.PIRJohnson
public import DartLean.Slop.FPF.FPFCrossedPrime
public import DartLean.Slop.FPF.FPFCrossedRadical
public import DartLean.Slop.RingTheorems.T_100029
public import DartLean.Slop.RingTheorems.T_101378
public import DartLean.Slop.RingTheorems.T_101455
public import DartLean.Slop.RingTheorems.T_256

@[expose] public section

universe u

/-! # `T_102373` — left Noetherian right FPF rings

*Left Noetherian ∧ right FPF ⟹ right Noetherian ∧ left FPF ∧ left CS.*

This file contains the decomposition into blocks and the final assembly. Prime rings are
treated in `FPF/FPFCrossedPrime`, rings with essential prime radical and the splitting of
the prime radical in `FPF/FPFCrossedRadical`.

A left Noetherian ring is a finite product of directly irreducible corners at central
idempotents. In the opposite ring, a directly irreducible corner is either semiprime, hence
prime by Faith–Page 3.4(1), or has essential prime radical, hence is quasi-Frobenius. -/

namespace DartLean.CrossedFPF

open MulOpposite FPFNoetherianSemiprime

/-- A directly irreducible left FPF, right Noetherian ring is semiprime or has essential
prime radical. -/
theorem semiprime_or_essential
    {S : Type u} [Ring S] (hN : P_64.right S) (hF : P_79.{u}.left S) (h38 : P_38 S) :
    P_11 S ∨ IsEssential (primeRadical S).asIdeal := by
  obtain ⟨e, he, hcl, h0⟩ := exists_splitting ⟨hN, hF⟩
  have h1 := corner_eq_zero ⟨hN, hF⟩ he h0 hcl
  have hcomm : ∀ r : S, e * r = r * e := fun r => by
    have ha : e * r = e * r * e := by
      rw [← sub_eq_zero]
      simpa [mul_sub] using h0 r
    have hb : r * e = e * r * e := by
      rw [← sub_eq_zero]
      simpa [sub_mul] using h1 r
    rw [ha, hb]
  rcases h38 e he hcomm with rfl | rfl
  · refine Or.inl (primeRadical_eq_bot_iff_P_11.mp (le_bot_iff.mp fun x hx => ?_))
    have hx' : x ∈ Ideal.span {(0 : S)} := (hcl x).mpr <| isEssential_top.mono fun r _ =>
      PIRJohnson.mem_lannRel.mpr ((primeRadical S).asIdeal.mul_mem_left r
        (TwoSidedIdeal.mem_asIdeal.mpr hx))
    rw [Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hx'
    exact hx' ▸ zero_mem _
  · have h := (hcl 1).mp (Ideal.mem_span_singleton_self 1)
    exact Or.inr (h.mono fun r hr => by simpa using PIRJohnson.mem_lannRel.mp hr)

/-- The case of a directly irreducible ring: a left Noetherian right FPF ring with no
nontrivial central idempotents is right Noetherian and left FPF. -/
theorem symmetry_of_directlyIrreducible
    {R : Type u} [Ring R] (hN : P_64.left R) (hF : P_79.{u}.right R) (h38 : P_38 R) :
    P_64.right R ∧ P_79.{u}.left R := by
  have hNop : P_64.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp hN
  have h38op : P_38 Rᵐᵒᵖ := P_38.symmetric h38
  rcases semiprime_or_essential hNop hF h38op with hsp | hess
  · have hp : P_9 R := (P_9.symmetric_iff _).mpr
      (FPFGoldie.P_9_of_fpf_of_P_38 hsp hF h38op)
    have hNr := CrossedPrime.P_64_right ⟨hp, hN, hF⟩
    exact ⟨hNr, T_101455 ⟨(P_11.symmetric_iff _).mpr hsp, hN, hNr, hF⟩⟩
  · have hQF : P_19 R := (P_19.symmetric_iff _).mpr (P_19_of_essential hess ⟨hNop, hF⟩)
    exact ⟨(P_19.symmetric hQF).1, (T_256.mp hQF).2⟩

/-- A left FPF, right Noetherian ring is left Noetherian and right FPF. -/
theorem P_64_left_and_P_79_right
    {S : Type u} [Ring S] (hNS : P_64.right S) (hFS : P_79.{u}.left S) :
    P_64.left S ∧ P_79.{u}.right S := by
  classical
  -- The blocks are taken in the opposite ring, which is left Noetherian and right FPF.
  suffices h : P_64.right Sᵐᵒᵖ ∧ P_79.{u}.left Sᵐᵒᵖ from
    ⟨(RingProperty.left_iff_right_op S).mpr h.1, h.2⟩
  have hN : P_64.left Sᵐᵒᵖ := hNS
  have hF : P_79.{u}.right Sᵐᵒᵖ := (RingProperty.left_iff_right_op S).mp hFS
  rcases subsingleton_or_nontrivial Sᵐᵒᵖ with hR | hR
  · refine ⟨show IsNoetherianRing Sᵐᵒᵖᵐᵒᵖ from inferInstance, fun M _ _ _ _ => ?_⟩
    exact ⟨0, 0, fun r => ⟨0, Subsingleton.elim _ _⟩⟩
  have : IsNoetherianRing Sᵐᵒᵖ := hN
  obtain ⟨s, hs, hortho, hsum⟩ :=
    exists_blocks_le (1 : Sᵐᵒᵖ) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : Sᵐᵒᵖ)) :=
    { idem := fun i => (hs i i.property).1.1
      ortho := fun i j hij => hortho i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hsum }
  have : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  let Φ := hco.ringEquivOfIsMulCentral (fun i => (hs i i.property).1.2.1)
  have hcorner : ∀ i : s,
      P_64.right (hco.idem i).Corner ∧ P_79.{u}.left (hco.idem i).Corner := fun i => by
    have hb := (hs i i.property).1
    have hic := hb.2.1
    exact symmetry_of_directlyIrreducible (MP_7_P_64 (hco.idem i) hN)
      (P_79_right_corner (hco.idem i) hic hF) (P_38_corner (hco.idem i) hic hb.2.2.2)
  refine ⟨?_, P_79.well_defined Φ.symm (MP_5_P_79 _ fun i => (hcorner i).2)⟩
  exact P_64.well_defined (RingEquiv.op Φ).symm
    (P_64.well_defined (RingEquiv.piMulOpposite _).symm (MP_5_P_64 _ fun i => (hcorner i).1))

end DartLean.CrossedFPF

namespace DartLean

/-- **T_102373**: *left Noetherian ∧ right FPF ⟹ right Noetherian ∧ left FPF ∧ left CS*. -/
@[dart_ring_theorem]
theorem T_102373
    {R : Type u} [Ring R] :
    P_64.left R ∧ P_79.{u}.right R → P_64.right R ∧ P_79.{u}.left R ∧ P_110.left R := by
  rintro ⟨hN, hF⟩
  obtain ⟨h1, h2⟩ := CrossedFPF.P_64_left_and_P_79_right (S := Rᵐᵒᵖ)
    ((RingProperty.left_iff_right_op R).mp hN) hF
  have h1' : P_64.right R := h1
  have h2' : P_79.{u}.left R := (RingProperty.left_iff_right_op R).mpr h2
  exact ⟨h1', h2', T_101378_left ⟨⟨hN, h1'⟩, ⟨h2', hF⟩⟩⟩

end DartLean
