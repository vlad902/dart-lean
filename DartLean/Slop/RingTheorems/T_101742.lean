module

public import DartLean.Slop.RingTheorems.T_101743
public import DartLean.Slop.RingTheorems.T_101373
public import DartLean.Slop.RingProperties.P_11.Meta
public import DartLean.Slop.PI.PIRegularSelfInjective

@[expose] public section

/-! # Semiprimitive quasi-continuous rings are compressible

Mohamed–Müller, *Continuous and Discrete Modules* (1990), Theorem 2.37, splits
the regular module into orthogonal square-free and quasi-injective summands.
In a semiprimitive ring their mixed corners vanish. The square-free factor
has central idempotents, and the quasi-injective factor is self-injective by
Baer's criterion, giving compressibility on both factors. No published source for the full
implication is known.
-/

namespace DartLean

open QuasiContIC QCTypes

universe u

variable {R : Type u} [Ring R]

private theorem orth_span_of_sqFree_central {e f : R} (he : IsIdempotentElem e)
    (hc : e ∈ Set.center R) (hf : IsIdempotentElem f) (hfe : f * e = f)
    (hsq : SqFree (Ideal.span {e})) :
    Orth (Ideal.span {f}) (Ideal.span {1 - f}) := by
  intro X Y hX hY hXY
  have hXe : X ≤ Ideal.span {e} := hX.trans ((Ideal.span_singleton_le_iff_mem _).mpr
    ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr hfe))
  have hYe : Y ≤ Ideal.span {e} := by
    obtain ⟨j⟩ := hXY
    intro y hy
    obtain ⟨x, hx⟩ := j.surjective ⟨y, hy⟩
    have hex : e • x = x := Subtype.ext (by
      change e * x.val = x.val
      rw [← Semigroup.mem_center_iff.mp hc x.val]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hXe x.property))
    have hey : e * y = y := by
      have hh := congrArg Subtype.val (congrArg j hex)
      rwa [map_smul, hx] at hh
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr
      ((Semigroup.mem_center_iff.mp hc y).trans hey)
  exact hsq X Y hXe hYe ((IsIdempotentElem.isCompl_span_singleton_one_sub hf).disjoint.mono hX hY) hXY

private theorem injective_corner_of_relInj {v : R} (hv : IsIdempotentElem v)
    (hc : v ∈ Set.center R)
    (hqi : RelInj (Ideal.span {v}) (Ideal.span {v})) :
    Module.Injective hv.Corner hv.Corner := by
  refine Module.Baer.injective fun I g => ?_
  let c := PIRegularSI.cproj hv hc
  let L : Ideal R := Ideal.comap c I ⊓ Ideal.span {v}
  let gs (x : L) : I := ⟨c x.val, x.property.1⟩
  let G : L →ₗ[R] (Ideal.span {v} : Ideal R) := {
    toFun x := ⟨(g (gs x)).val,
      (TauCeti.mem_span_singleton_iff_mul_eq_self hv).mpr (Corner.val_mul hv (g (gs x)))⟩
    map_add' x y := by
      have hxy : gs (x + y) = gs x + gs y := Subtype.ext (map_add c _ _)
      apply Subtype.ext
      change (g (gs (x + y))).val = (g (gs x)).val + (g (gs y)).val
      rw [hxy, map_add]
      rfl
    map_smul' r x := by
      have hrx : gs (r • x) = c r • gs x := Subtype.ext (map_mul c _ _)
      apply Subtype.ext
      change (g (gs (r • x))).val = r * (g (gs x)).val
      rw [hrx, map_smul]
      change v * r * (g (gs x)).val = r * (g (gs x)).val
      rw [← Semigroup.mem_center_iff.mp hc r, mul_assoc, Corner.mul_val hv] }
  obtain ⟨F, hF⟩ := hqi L inf_le_right G
  let v' : Ideal.span {v} := ⟨v, Ideal.mem_span_singleton_self v⟩
  let z : hv.Corner := c (F v').val
  refine ⟨LinearMap.toSpanSingleton hv.Corner hv.Corner z, fun x hx => ?_⟩
  have hxv := (TauCeti.mem_span_singleton_iff_mul_eq_self hv).mpr (Corner.val_mul hv x)
  have hxL : x.val ∈ L := ⟨by
    change c x.val ∈ I
    rwa [PIRegularSI.cproj_corner hv hc], hxv⟩
  have hxe : x.val • v' = (⟨x.val, hxv⟩ : Ideal.span {v}) :=
    Subtype.ext (Corner.val_mul hv x)
  have hg := congrArg Subtype.val (hF ⟨x.val, hxL⟩)
  change (F (⟨x.val, hxv⟩ : Ideal.span {v})).val = (g (gs ⟨x.val, hxL⟩)).val at hg
  rw [← hxe, map_smul] at hg
  have harg : gs ⟨x.val, hxL⟩ = ⟨x, hx⟩ := Subtype.ext (PIRegularSI.cproj_corner hv hc x)
  rw [harg] at hg
  apply Subtype.ext
  change x.val * (v * (F v').val) = (g ⟨x, hx⟩).val
  rw [← mul_assoc, Corner.val_mul hv x]
  exact hg

private theorem cornerCenter_of_central_corner {v f : R}
    (hv : IsIdempotentElem v) (hc : v ∈ Set.center R)
    (hC : P_144 hv.Corner)
    (hf : IsIdempotentElem f) (hfv : f * v = f) :
    cornerCenter f = centerCorner f := by
  let c := PIRegularSI.cproj hv hc
  have hvf : v * f = f := (Semigroup.mem_center_iff.mp hc f).symm.trans hfv
  let F : hv.Corner := ⟨f, (Subsemigroup.mem_corner_iff hv).mpr ⟨hvf, hfv⟩⟩
  have hF : IsIdempotentElem F := Subtype.ext hf.eq
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter hf)
  intro x hx
  obtain ⟨s, hs⟩ := hx.1
  change f * s * f = x at hs
  have hvx : v * x = x := by rw [← hs, ← mul_assoc v (f * s), ← mul_assoc v f, hvf]
  have hxc : c x ∈ cornerCenter F := by
    refine ⟨⟨c s, Subtype.ext ?_⟩, ?_⟩
    · change f * (v * s) * f = v * x
      rw [← mul_assoc f v s, hfv, hs, hvx]
    · rintro _ ⟨y, rfl⟩
      apply Subtype.ext
      have h := hx.2 (f * y.val * f) ⟨y.val, rfl⟩
      change v * x * (f * y.val * f) = (f * y.val * f) * (v * x)
      rwa [hvx]
  rw [hC F hF] at hxc
  obtain ⟨z, hz, hz_eq⟩ := hxc
  have hzc : z.val ∈ Set.center R := by
    rw [Semigroup.mem_center_iff] at hz ⊢
    intro r
    have h := congrArg Subtype.val (hz (c r))
    change v * r * z.val = z.val * (v * r) at h
    calc
      r * z.val = v * r * z.val := by
        rw [← Semigroup.mem_center_iff.mp hc r, mul_assoc, Corner.mul_val hv z]
      _ = z.val * (v * r) := h
      _ = z.val * r := by rw [← mul_assoc, Corner.val_mul hv z]
  refine ⟨z.val, hzc, ?_⟩
  have h := congrArg Subtype.val hz_eq
  change f * z.val * f = v * x at h
  rwa [hvx] at h

/-- Semiprimitive left quasi-continuous rings are compressible. -/
@[dart_ring_theorem]
theorem T_101742 : P_6 R ∧ P_109.left R → P_144 R := by
  rintro ⟨hJ, hqc⟩
  have hQC := isQC_of_P_109 hqc
  obtain ⟨D, P, hd⟩ := exists_decomp hQC
  obtain ⟨e, he, heD, heP⟩ := exists_isIdempotentElem_of_isCompl hd.compl
  have hec := QuasiContIC.central_of_orth hQC hJ he (heD ▸ heP ▸ hd.orth)
  have hPc := one_sub_mem_center hec
  have hcomp := T_101373
    ⟨injective_corner_of_relInj he.one_sub hPc (heP ▸ hd.qi), MP_7_P_11 he.one_sub (T_27 hJ)⟩
  exact P_144_of_central_split he hec
    (fun f hf hfe => QuasiContIC.central_of_orth hQC hJ hf
      (orth_span_of_sqFree_central he hec hf hfe (heD ▸ hd.sqFree)))
    (fun _ => cornerCenter_of_central_corner he.one_sub hPc hcomp)

theorem T_101742_right : P_6 R ∧ P_109.right R → P_144 R :=
  fun ⟨hJ, hqc⟩ => (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101742 (R := Rᵐᵒᵖ) ⟨P_6.symmetric hJ, hqc⟩)

end DartLean
