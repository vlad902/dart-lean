module

public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.FPF.FPFNoetherianPrimeHereditary

@[expose] public section

universe u

namespace DartLean

/-! # FPF symmetry for semiprime two-sided Noetherian rings

The left Noetherian condition gives a finite decomposition into directly
irreducible central corners. Right FPF and semiprimeness make each corner
prime by Faith–Page, *FPF Ring Theory*, Theorem 3.4(1). The prime case gives
left FPF by Theorem 4.6 and finite products preserve left FPF.
-/

open FPFNoetherianSemiprime

variable {R : Type u} [Ring R]

/-- A semiprime two-sided Noetherian right FPF ring is left FPF. -/
@[dart_ring_theorem]
theorem T_101455 :
    P_11 R ∧ P_64.left R ∧ P_64.right R ∧ P_79.{u}.right R → P_79.{u}.left R := by
  rintro ⟨hsp, hNl, hNr, hr⟩
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro M _ _ _ _
    exact ⟨0, 0, fun r => ⟨0, Subsingleton.elim _ _⟩⟩
  have : IsNoetherianRing R := hNl
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_blocks_le (1 : R) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : R)) :=
    { idem := fun i => (hs1 i i.property).1.1
      ortho := fun i j hij => hs2 i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hs3 }
  have hne : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hs, Finset.sum_empty] at hs3
    exact zero_ne_one hs3
  let e := hco.ringEquivOfIsMulCentral (fun i => (hs1 i i.property).1.2.1)
  refine P_79.well_defined e.symm (MP_5_P_79 _ fun i => ?_)
  have hb := (hs1 i i.property).1
  have hic := hb.2.1
  have he := hco.idem i
  have hfr := P_79_right_corner he hic hr
  have h38 := P_38_corner he hic hb.2.2.2
  have hs := MP_7_P_11 he hsp
  have hp := (P_9.symmetric_iff _).mpr
    (FPFGoldie.P_9_of_fpf_of_P_38 (P_11.symmetric hs) hfr (P_38.symmetric h38))
  exact (noetherianPrime_hereditary_leftFPF ⟨MP_7_P_64 he hNl, P_64_right_corner he hNr, hp, hfr⟩).2.2

/-- A semiprime two-sided Noetherian left FPF ring is right FPF. -/
theorem T_101455_mirror :
    P_11 R ∧ P_64.right R ∧ P_64.left R ∧ P_79.{u}.left R → P_79.{u}.right R := by
  rintro ⟨hsp, hNr, hNl, hl⟩
  exact T_101455 (R := Rᵐᵒᵖ) ⟨P_11.symmetric hsp, hNr,
    (RingProperty.left_iff_right_op R).mp hNl, (RingProperty.left_iff_right_op R).mp hl⟩

end DartLean
