module

public import DartLean.Slop.INAnnihilatorStructureHelpers
public import DartLean.Slop.Products.PiOre
public import DartLean.Slop.RingProperties.P_89.Meta
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingTheorems.T_100373
public import DartLean.Slop.RingTheorems.T_390
public import DartLean.Slop.RingTheorems.T_94

@[expose] public section

/-! # Reduction of the Ore condition to uniform Ikeda–Nakayama factors

The primitive corners of an Ikeda–Nakayama ring with both annihilator ACCs
are either local modulo the singular ideal or central. The sum of the
former idempotents gives a semiprimary direct factor. The remaining factors
are uniform on the Ikeda–Nakayama side and inherit the annihilator ACCs.
-/

namespace DartLean.IkedaNakayamaOre

open INAnnStructure
open scoped BigOperators

universe u

variable {R : Type u} [Ring R]

/-- At a nonzero central idempotent, uniformity of the principal left ideal passes to the corner. -/
private theorem uniform_centralCorner {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hc : ∀ r, e * r = r * e)
    (hU : IsUniformSubmodule (Ideal.span {e} : Submodule R R)) : P_105.left he.Corner := by
  refine ⟨⟨⟨1, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩, fun I J hI hJ => ?_⟩
  have hspan (K : Ideal he.Corner) : Corner.spanIdeal he K ≤ Ideal.span {e} := by
    intro x hx
    exact Ideal.mem_span_singleton'.mpr ⟨x, Corner.mul_e_of_mem_spanIdeal he K hx⟩
  obtain ⟨x, ⟨hxI, hxJ⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hU.2 _ _ (hspan I) (hspan J) (Corner.spanIdeal_ne_bot he hI) (Corner.spanIdeal_ne_bot he hJ))
  have hxe := Corner.mul_e_of_mem_spanIdeal he I hxI
  have hproj : (Corner.proj he x).val = x := by rw [Corner.proj_val, hc, hxe, hxe]
  refine (Submodule.ne_bot_iff _).mpr ⟨Corner.proj he x, ?_, ?_⟩
  · have hin (K : Ideal he.Corner) (hx : x ∈ Corner.spanIdeal he K) : Corner.proj he x ∈ K := by
      simpa only [one_mul] using Corner.proj_mem_of_mem_spanIdeal he K hx 1
    exact ⟨hin I hxI, hin J hxJ⟩
  · intro h
    exact hx0 (hproj ▸ congrArg Subtype.val h)

/-- The Ore condition follows from its left-uniform case. -/
theorem p94_left_of_uniformFactors (hACC : P_89.left R) (hACCr : P_89.right R)
    (hIN : P_106.left R)
    (hUniform : ∀ {S : Type u} [Ring S],
      P_89.left S → P_89.right S → P_106.left S → P_105.left S → P_94.left S) : P_94.left R := by
  classical
  obtain ⟨l, hprim, hpw, -, hsum⟩ := exists_splitsIntoPrimitives_one (T_118 (Or.inl hACC))
  have hcs := IkedaNakayama.isCSRing_of_p106_left hIN
  have hU (a : R) (ha : a ∈ l) : IsUniformSubmodule (Ideal.span {a} : Submodule R R) :=
    CSOrthFinite.isUniformSubmodule_span hcs (hprim a ha)
  let lL := l.filter (fun a => ZLocal a)
  let lC := l.filter fun a => ¬ ZLocal a
  let g := lL.sum
  have hL : lL.Sublist l := List.filter_sublist
  have hC : lC.Sublist l := List.filter_sublist
  have hz (a : R) (ha : a ∈ lL) : ZLocal a := by simpa using (List.mem_filter.mp ha).2
  have hnz (a : R) (ha : a ∈ lC) : ¬ ZLocal a := by simpa using (List.mem_filter.mp ha).2
  have hcent (a : R) (ha : a ∈ lC) : ∀ r, a * r = r * a :=
    (zLocal_or_central hIN hACC hACCr (hprim a (hC.subset ha))
      (hU a (hC.subset ha))).resolve_left (hnz a ha)
  have hsplit : g + lC.sum = 1 :=
    (sum_filter_add_sum_filter_not ZLocal l).trans hsum
  have hg : IsIdempotentElem g :=
    sum_mul_eq_self lL fun a ha =>
      (mul_sum_of_mem (fun a ha => (hprim a (hL.subset ha)).isIdempotentElem)
        (hpw.sublist hL) a ha).1
  have hgc (r : R) : g * r = r * g := by
    have hgsub : g = 1 - lC.sum := eq_sub_of_add_eq hsplit
    rw [hgsub, sub_mul, mul_sub, one_mul, mul_one, sum_central lC hcent r]
  have hsp := isSemiprimaryRing_corner hIN hACC hprim hpw hsum hU hL hz rfl hg
  have hOreG : P_94.left hg.Corner :=
    (T_100373 (T_390_mirror.mp (T_94 (show P_20 hg.Corner from hsp)).1).1).1
  have hcross (a : R) (ha : a ∈ lC) : g * a = 0 := by
    apply sum_mul_eq_zero lL
    intro b hb
    have : Std.Symm (fun p q : R => p * q = 0 ∧ q * p = 0) :=
      ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
    exact (hpw.forall (hL.subset hb) (hC.subset ha) (fun h => hnz a ha (h ▸ hz b hb))).1
  let ι := Option (Fin lC.length)
  let e : ι → R
    | none => g
    | some i => lC.get i
  have hcomplete : CompleteOrthogonalIdempotents e := by
    apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    refine ⟨?_, ?_⟩
    · intro i j hij
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact hcross _ (lC.get_mem j)
      | some i =>
        cases j with
        | none =>
          change lC.get i * g = 0
          rw [← hgc, hcross _ (lC.get_mem i)]
        | some j =>
          have hne : i ≠ j := fun h => hij (congrArg some h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (List.pairwise_iff_get.mp (hpw.sublist hC) _ _ hlt).1
          · exact (List.pairwise_iff_get.mp (hpw.sublist hC) _ _ hgt).2
    · rw [Fintype.sum_option]
      change g + (∑ i : Fin lC.length, lC[i.val]) = 1
      rw [Fin.sum_univ_getElem]
      exact hsplit
  have hec (i : ι) (r : R) : e i * r = r * e i := by
    cases i with
    | none => exact hgc r
    | some i => exact hcent _ (lC.get_mem i) r
  have hOreFactor (i : ι) : P_94.left (hcomplete.idem i).Corner := by
    cases i with
    | none => exact hOreG
    | some i =>
      have hi := lC.get_mem i
      let hei := hcomplete.idem (some i)
      have hr : P_89.right hei.Corner :=
        P_89.well_defined (RingRelationMeta.cornerOp hei).symm
          (MP_7_P_89 (RingRelationMeta.idemOp hei) hACCr)
      exact hUniform (MP_7_P_89 hei hACC) hr
        (AbelianCSMinimalFactor.left_corner_of_MP_100001 MP_100001_P_106 hei (hec (some i)) hIN)
        (uniform_centralCorner hei (hprim _ (hC.subset hi)).ne_zero (hec (some i))
          (hU _ (hC.subset hi)))
  let E := hcomplete.ringEquivOfIsMulCentral
    (fun i => Semigroup.mem_center_iff.mpr fun r => (hec i r).symm)
  let C (i : ι) := (hcomplete.idem i).Corner
  let ELift := RingEquiv.piCongrLeft' C (Equiv.ulift.{u} (α := ι)).symm
  exact P_94.well_defined (E.trans ELift).symm
    ⟨PiOre.piOreSet (fun i : ULift.{u} ι => C i.down)
      fun i => Classical.choice (hOreFactor i.down)⟩

end DartLean.IkedaNakayamaOre
