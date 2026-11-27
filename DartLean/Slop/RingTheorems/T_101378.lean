module

public import DartLean.Slop.RingTheorems.T_100551
public import DartLean.Slop.RingTheorems.T_100522
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.Injectivity.InjectiveHull

@[expose] public section

universe u

namespace DartLean

/-! # `T_101378` — Noetherian (both) ∧ FPF (both) ⟹ CS (both)

**Source.** T. G. Faticoni, *FPF rings I: The Noetherian case*, Comm. Algebra **13** (1985),
no. 10, 2119–2136, Theorem 2.4: a Noetherian FPF ring is a finite product of bounded Dedekind
prime rings and a quasi-Frobenius ring.  Hereditary Noetherian prime rings and QF rings are CS,
and CS passes to finite products.

**Proof** (same skeleton as `T_100626`).
1. A left Noetherian ring is a finite product of directly irreducible corners `eRe` at central
   block idempotents (`FPFNoetherianSemiprime.exists_blocks_le`), each again FPF and Noetherian
   on both sides.
2. Each block is semiprime or QF (`FPFNoeth.P_11_or_P_19`, the directly irreducible case of
   Faticoni's theorem).
   * A semiprime block is hereditary on both sides
     (`FPFNoetherianSemiprime.hereditary_of_fpf_noetherian_semiprime`, `T_100549`), hence left
     semihereditary (`T_58`), and a left semihereditary left FPF ring is left CS (`T_100522`).
   * A QF block is left self-injective, hence left CS (`isCSRing_of_injective`).
3. Left CS passes to finite products (`MP_5_P_110`).
The right half is the left half for `Rᵐᵒᵖ`.
-/

variable {R : Type u} [Ring R]

open FPFNoetherianSemiprime

/-- **T_101378, left half**: *Noetherian (both) ∧ FPF (both) ⟹ left CS.* -/
theorem T_101378_left :
    (P_64.left R ∧ P_64.right R) ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_110.left R := by
  rintro ⟨⟨hNl, hNr⟩, ⟨hl, hr⟩⟩
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro I hI
    exact absurd (Subsingleton.elim I ⊥) hI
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
  have hcorner : ∀ i : s, P_110.left (hco.idem i).Corner := fun i => by
    have hb := (hs1 i i.property).1
    have hic := hb.2.1
    have h38 := P_38_corner (hco.idem i) hic hb.2.2.2
    have hcl := P_79_left_corner (hco.idem i) hic hl
    have hcr := P_79_right_corner (hco.idem i) hic hr
    have hnl := MP_7_P_64 (hco.idem i) hNl
    have hnr := P_64_right_corner (hco.idem i) hNr
    rcases FPFNoeth.P_11_or_P_19 h38 hcl hcr hnl hnr with hsp | h19
    · exact T_100522 ⟨T_58 (hereditary_of_fpf_noetherian_semiprime hcl hcr hnl hnr hsp).1, hcl⟩
    · exact P_110_of_isCSRing (isCSRing_of_injective h19.2)
  exact P_110.well_defined Φ.symm (MP_5_P_110 _ hcorner)

/-- **T_101378, right half** (the left half for `Rᵐᵒᵖ`). -/
theorem T_101378_right :
    (P_64.left R ∧ P_64.right R) ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) → P_110.right R :=
  fun ⟨⟨hNl, hNr⟩, ⟨hl, hr⟩⟩ =>
    T_101378_left (R := Rᵐᵒᵖ) ⟨⟨hNr, (RingProperty.left_iff_right_op R).mp hNl⟩,
      ⟨hr, (RingProperty.left_iff_right_op R).mp hl⟩⟩

/-- **T_101378** (matching `T_101378/LOG.yaml`, side codes `1:64 ∧ 1:79 ⟹ 1:110`):
*Noetherian (both) ∧ FPF (both) ⟹ CS (both).* -/
@[dart_ring_theorem]
theorem T_101378 :
    (P_64.left R ∧ P_64.right R) ∧ (P_79.{u}.left R ∧ P_79.{u}.right R) →
      P_110.left R ∧ P_110.right R :=
  fun h => ⟨T_101378_left h, T_101378_right h⟩

end DartLean
