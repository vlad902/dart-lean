module

public import DartLean.Slop.RingTheorems.T_101424.LocalExtension
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_49.Def

@[expose] public section

namespace DartLean

/-! # T_101424

A Zorn left FPF ring is left simple-injective. A finite trace of local corners covers
the homogeneous two-sided socle ideal containing the simple image. Within each local
corner, finite saturation of its isomorphic copies allows simple-image extensions.
-/

open ZornFPFSimpleInjective

universe u
variable {R : Type u} [Ring R]

private theorem simple_range_mul_right (T : Ideal R) (f : T →ₗ[R] R)
    [IsSimpleModule R f.range] (r : R)
    (hn : (LinearMap.mulRight R r).comp f ≠ 0) :
    IsSimpleModule R ((LinearMap.mulRight R r).comp f).range := by
  let g := (LinearMap.mulRight R r).comp f.range.subtype
  have hne : g ≠ 0 := fun he => hn (LinearMap.ext fun t =>
    LinearMap.congr_fun he (f.rangeRestrict t))
  have hRange : g.range = ((LinearMap.mulRight R r).comp f).range := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨t, ht⟩ := f.surjective_rangeRestrict x
      have ht' : f t = (x : R) := congrArg Subtype.val ht
      refine ⟨t, ?_⟩
      change f t * r = y
      rw [ht']
      exact hx
    · rintro ⟨t, ht⟩
      exact ⟨f.rangeRestrict t, ht⟩
  rw [← hRange]
  exact IsSimpleModule.congr (LinearEquiv.ofInjective g (LinearMap.injective_of_ne_zero hne)).symm

@[dart_ring_theorem]
theorem T_101424 : P_49 R ∧ P_79.left R → P_107.left R := by
  classical
  rintro ⟨⟨h0, hnil⟩, hF⟩ T f hV
  let V := f.range
  have : IsSimpleModule R V := hV
  let W : Ideal R := isotypicComponent R R V
  have : W.IsTwoSided := isFullyInvariant_iff_isTwoSided.mp
    (Submodule.IsFullyInvariant.isotypicComponent R R V)
  have : IsSemisimpleModule R W := inferInstanceAs
    (IsSemisimpleModule R (isotypicComponent R R V))
  have hiso : IsIsotypicOfType R W V := .isotypicComponent R R V
  obtain ⟨s, a, hs, ha, ha_id⟩ := exists_local_trace_cover hF h0 W hiso
  have hbasic (h : R) (hm : h ∈ s) (b : R) :
      ∃ c : R, ∀ t : T, t.val * c = f t * (b * h) := by
    let g : T →ₗ[R] R := (LinearMap.mulRight R (b * h)).comp f
    by_cases hg : g = 0
    · refine ⟨0, fun t => ?_⟩
      have hz : f t * (b * h) = 0 := LinearMap.congr_fun hg t
      rw [mul_zero, hz]
    have : IsSimpleModule R g.range := simple_range_mul_right T f (b * h) hg
    have hloc := (hs h hm).1
    have hrange : g.range ≤ Ideal.span {h} := by
      rintro _ ⟨t, ht⟩
      rw [← ht, TauCeti.mem_span_singleton_iff_mul_eq_self hloc.isIdempotentElem]
      change (f t * (b * h)) * h = f t * (b * h)
      rw [mul_assoc, mul_assoc b h h, hloc.isIdempotentElem.eq]
    obtain ⟨p, hp, hsep, hsat⟩ := exists_saturated_complement hF W hiso hloc (hs h hm).2
    exact local_extends hF hnil hloc hp hsep hsat T g hrange
  have hspan : ∀ b : R, ∃ c : R, ∀ t : T, t.val * c = f t * (b * a) := by
    refine TwoSidedIdeal.span_induction
      (p := fun a _ => ∀ b : R, ∃ c : R, ∀ t : T, t.val * c = f t * (b * a))
      hbasic (fun _ => ⟨0, fun _ => by simp⟩) ?_ ?_ ?_ ?_ ha
    · intro y z _ _ hy hz b
      obtain ⟨c, hc⟩ := hy b
      obtain ⟨d, hd⟩ := hz b
      exact ⟨c + d, fun t => by rw [mul_add, hc, hd, mul_add b, mul_add]⟩
    · intro y _ hy b
      obtain ⟨c, hc⟩ := hy b
      exact ⟨-c, fun t => by rw [mul_neg, hc, mul_neg b, mul_neg]⟩
    · intro r y _ hy b
      obtain ⟨c, hc⟩ := hy (b * r)
      exact ⟨c, fun t => by rw [hc, mul_assoc b]⟩
    · intro r y _ hy b
      obtain ⟨c, hc⟩ := hy b
      exact ⟨c * r, fun t => by rw [← mul_assoc, hc, mul_assoc, mul_assoc b]⟩
  obtain ⟨c, hc⟩ := hspan 1
  refine ⟨LinearMap.mulRight R c, fun x hx => ?_⟩
  have h := hc (⟨x, hx⟩ : T)
  rw [one_mul, ha_id _ (V.le_isotypicComponent (LinearMap.mem_range_self f _))] at h
  exact h

end DartLean
