module

public import DartLean.Slop.RingTheorems.T_100551
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.RingProperties.P_107.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100626` — Noetherian (both) ∧ FPF (both) ⟹ simple-injective (both)

**Source.** T. G. Faticoni, *FPF rings I: The Noetherian case*, Comm. Algebra **13** (1985),
no. 10, 2119–2136, Theorem 2.4: a Noetherian FPF ring is a finite product of bounded Dedekind
prime rings and a quasi-Frobenius ring.

**Proof.**  Rather than the full structure theorem, the formalization uses its directly
irreducible case, already formalized as T_100551 (`T_100551_left`):
1. A left Noetherian ring is a finite product of directly irreducible corners `eRe` at central
   block idempotents (`FPFNoetherianSemiprime.exists_blocks_le`), each again FPF and Noetherian
   on both sides.
2. A block with nonzero left socle is quasi-Frobenius (T_100551), hence left self-injective, hence
   left simple-injective; a block with zero left socle is left simple-injective vacuously (a map
   with simple image would produce a minimal left ideal).
3. Simple-injectivity passes to finite products (`MP_5_P_107`).
The right half is the left half for `Rᵐᵒᵖ`.
-/

variable {R : Type u} [Ring R]

open FPFNoetherianSemiprime

/-- **T_100626, left half**: *FPF (both) ∧ Noetherian (both) ⟹ left simple-injective.* -/
theorem T_100626_left :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) → P_107.left R := by
  rintro ⟨⟨hl, hr⟩, hNl, hNr⟩
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact P_107_left_of_socle_eq_bot
      (eq_bot_iff.mpr fun x _ => (Submodule.mem_bot R).mpr (Subsingleton.elim x 0))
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
  let Φ := hco.ringEquivOfIsMulCentral (fun i => (hs1 i i.property).1.2.1)
  have hcorner : ∀ i : s, P_107.left (hco.idem i).Corner := fun i => by
    have hb := (hs1 i i.property).1
    have hic := hb.2.1
    have h38 := P_38_corner (hco.idem i) hic hb.2.2.2
    have hcl := P_79_left_corner (hco.idem i) hic hl
    have hcr := P_79_right_corner (hco.idem i) hic hr
    have hnl := MP_7_P_64 (hco.idem i) hNl
    have hnr := P_64_right_corner (hco.idem i) hNr
    by_cases hsoc : P_100.left (hco.idem i).Corner
    · exact P_107_left_of_P_80_left (T_100551_left ⟨⟨hcl, hcr⟩, ⟨hnl, hnr⟩, h38, hsoc⟩).2
    · exact P_107_left_of_socle_eq_bot (not_not.mp hsoc)
  exact P_107.well_defined Φ.symm (MP_5_P_107 _ hcorner)

/-- **T_100626, right half** (the left half for `Rᵐᵒᵖ`). -/
theorem T_100626_right :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) → P_107.right R :=
  fun ⟨⟨hl, hr⟩, hNl, hNr⟩ =>
    T_100626_left (R := Rᵐᵒᵖ) ⟨⟨hr, (RingProperty.left_iff_right_op R).mp hl⟩, hNr,
      (RingProperty.left_iff_right_op R).mp hNl⟩

/-- **T_100626** (matching `T_100626/LOG.yaml`, side codes `1:79 ∧ 1:64 ⟹ 1:107`):
*FPF (both) ∧ Noetherian (both) ⟹ simple-injective (both).* -/
@[dart_ring_theorem]
theorem T_100626 :
    (P_79.{u}.left R ∧ P_79.{u}.right R) ∧ (P_64.left R ∧ P_64.right R) →
      P_107.left R ∧ P_107.right R :=
  fun h => ⟨T_100626_left h, T_100626_right h⟩

end DartLean
