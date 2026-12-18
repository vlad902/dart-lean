module

public import DartLean.Slop.Injectivity.VRingCapturedAbelian
public import DartLean.Slop.Injectivity.VRingCapturedCentralSimple
public import DartLean.Slop.Injectivity.FIQuotientDescent
public import DartLean.Slop.RingTheorems.T_101065

@[expose] public section

/-! # Strong π-regularity on the central cover of an idempotent

Restrict to the central cover of the idempotent. Every nonzero central fragment
then meets it. An abelian subidempotent on each fragment gives local finite
frames by general comparability. The summation obstruction bounds the sizes
of those frames, so they give a full abelian idempotent in the entire factor.
-/

namespace DartLean.VRingCapturedSupport

open MulOpposite

variable {Q : Type*} [Ring Q]

/-- Every central element of a central corner is central in the ambient ring. -/
theorem mem_center_val_of_corner {z : Q} (hz : IsIdempotentElem z)
    (hzc : z ∈ Set.center Q) {w : hz.Corner} (hw : w ∈ Set.center hz.Corner) :
    w.val ∈ Set.center Q := by
  apply Semigroup.mem_center_iff.mpr
  intro a
  have hh := congrArg Subtype.val (hw.comm (PIRegularSI.cproj hz hzc a))
  change w.val * (z * a) = z * a * w.val at hh
  rw [← mul_assoc w.val, Corner.val_mul, hzc.comm a, mul_assoc a z, Corner.mul_val] at hh
  exact hh.symm

/-- An idempotent acting only on injective simples generates a strongly π-regular central
factor in a directly finite regular right self-injective ring. -/
theorem exists_stronglyPiRegular_central_factor
    (hreg : IsVonNeumannRegular Q) (hI : Module.Injective Qᵐᵒᵖ Qᵐᵒᵖ)
    [IsDedekindFiniteMonoid Q] {p : Q} (hp : IsIdempotentElem p)
    (hV : ∀ L : Ideal Q, L.IsMaximal → (∃ t : Q ⧸ (L : Submodule Q Q), p • t ≠ 0) →
      Module.Injective Q (Q ⧸ (L : Submodule Q Q))) :
    ∃ z : Q, ∃ hz : IsIdempotentElem z, z ∈ Set.center Q ∧ z * p = p ∧
      z ∈ TwoSidedIdeal.span {p} ∧ P_45 hz.Corner := by
  classical
  have hrego : IsVonNeumannRegular Qᵐᵒᵖ := by
    intro x
    obtain ⟨y, hy⟩ := hreg x.unop
    exact ⟨op y, by simpa only [op_mul, op_unop, mul_assoc] using congrArg op hy⟩
  obtain ⟨Z, hZ, hZc, hZp, _, hfaith⟩ := exists_centralCover
    (isSemiprime_of_isVonNeumannRegular hrego)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hrego) (isCSRing_of_injective hI)
    (op p)
  let z := Z.unop
  have hz : IsIdempotentElem z := congrArg unop hZ.eq
  have hzc : z ∈ Set.center Q := MulOpposite.unop_mem_center_iff.mpr hZc
  have hpz : p * z = p := congrArg unop hZp
  have hzp : z * p = p := (hzc.comm p).trans hpz
  let C := hz.Corner
  let p₀ : C := ⟨p, (Subsemigroup.mem_corner_iff hz).mpr ⟨hzp, hpz⟩⟩
  let : IsDedekindFiniteMonoid C := Corner.isDedekindFiniteMonoid hz
  have hC := Corner.isVonNeumannRegular hz hreg
  have hIC := FIQuotientDescent.right_injective_central_corner hI hz hzc
  have hdense (w : Cᵐᵒᵖ) (hw : IsIdempotentElem w) (hwc : w ∈ Set.center Cᵐᵒᵖ)
      (hw₀ : w ≠ 0) :
      ∃ d : C, IsIdempotentElem d ∧ IsAbelianIdem d ∧ d ≠ 0 ∧ d * p₀ = d ∧
        p₀ * d = d ∧ op d * w = op d := by
    let W := w.unop.val
    have hW : IsIdempotentElem W := congrArg (fun w : Cᵐᵒᵖ => w.unop.val) hw.eq
    have hW₀ : W ≠ 0 := fun h => hw₀ (unop_injective (Subtype.ext h))
    have hWc : W ∈ Set.center Q :=
      mem_center_val_of_corner hz hzc (MulOpposite.unop_mem_center_iff.mpr hwc)
    have hWp : W * p ≠ 0 := by
      intro hzero
      apply hW₀
      apply op_injective
      refine hfaith (op W) (congrArg op (Corner.mul_val hz w.unop)) fun a b => ?_
      apply unop_injective
      change b.unop * (p * a.unop) * W = 0
      rw [mul_assoc, mul_assoc p, ← hWc.comm a.unop, ← mul_assoc p,
        ← hWc.comm p, hzero, zero_mul, mul_zero]
    have hWpi : IsIdempotentElem (W * p) := by
      change (W * p) * (W * p) = W * p
      calc
        (W * p) * (W * p) = W * (p * W) * p := by noncomm_ring
        _ = W * p := by rw [← hWc.comm p, ← mul_assoc W W p, hW.eq, mul_assoc, hp.eq]
    have hpWp : p * (W * p) = W * p := by rw [← mul_assoc, ← hWc.comm p, mul_assoc, hp.eq]
    obtain ⟨d, hd, hd₀, hWd, hdW, hdAb⟩ :=
      VRingCapturedAbelian.exists_abelian_subidempotent hreg hI hWpi hWp hpWp hV
    have hpd : p * d = d := by
      calc
        p * d = p * ((W * p) * d) := by rw [hWd]
        _ = d := by rw [← mul_assoc, hpWp, hWd]
    have hdp : d * p = d := by
      calc
        d * p = (d * (W * p)) * p := by rw [hdW]
        _ = d := by rw [mul_assoc d, mul_assoc W, hp.eq, hdW]
    have hWd' : W * d = d := by
      calc
        W * d = W * ((W * p) * d) := by rw [hWd]
        _ = d := by rw [← mul_assoc W, ← mul_assoc W W p, hW.eq, hWd]
    have hzd : z * d = d := by
      calc
        z * d = z * (p * d) := by rw [hpd]
        _ = d := by rw [← mul_assoc, hzp, hpd]
    have hdz : d * z = d := (hzc.comm d).symm.trans hzd
    let d₀ : C := ⟨d, (Subsemigroup.mem_corner_iff hz).mpr ⟨hzd, hdz⟩⟩
    refine ⟨d₀, Subtype.ext hd.eq, ?_, fun h => hd₀ (congrArg Subtype.val h),
      Subtype.ext hdp, Subtype.ext hpd, congrArg op (Subtype.ext hWd')⟩
    intro f hf hdf hfd s
    exact Subtype.ext (hdAb f.val (congrArg Subtype.val hf.eq)
      (congrArg Subtype.val hdf) (congrArg Subtype.val hfd) s.val)
  obtain ⟨e, he, heAb, ⟨a, b, hab⟩, K, α, β, hfull⟩ :=
    exists_full_abelian_of_dense_subidempotents hC hIC p₀ hdense
      (injective_simple_quotient_central hz hzc p₀ hV)
  let val : C →+ Q := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
  have hfull' : ∑ i, (α i).val * e.val * (β i).val = z := by
    have h := congrArg val hfull
    rw [map_sum] at h
    exact h
  have hIspan : e.val ∈ TwoSidedIdeal.span {p} := by
    have heq : a.val * p * b.val = e.val := congrArg Subtype.val hab
    rw [← heq]
    exact (TwoSidedIdeal.span {p}).mul_mem_right _ _
      ((TwoSidedIdeal.span {p}).mul_mem_left _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton p)))
  have hzspan : z ∈ TwoSidedIdeal.span {p} := by
    rw [← hfull']
    change _ ∈ (TwoSidedIdeal.span {p}).asIdeal
    exact Submodule.sum_mem _ (fun i _ =>
      (TwoSidedIdeal.span {p}).mul_mem_right _ _
        ((TwoSidedIdeal.span {p}).mul_mem_left _ _ hIspan))
  obtain ⟨g, hg, hgAb, _, _, hsum⟩ :=
    exists_orthogonal_abelian_sum_of_full hC he heAb hfull (show IsIdempotentElem (1 : C) by simp [IsIdempotentElem])
  exact ⟨z, hz, hzc, hzp, hzspan, RegularFPFSPR.P_45_of_sum_abelianIdem hC g hg hgAb hsum⟩

end DartLean.VRingCapturedSupport
