module

public import DartLean.Slop.FPF.FPFHullUnitAssembly
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-! # Left ideals in one-sided orders in simple Artinian rings -/

namespace DartLean.BilateralFPF

open MulOpposite

variable {R A : Type*} [Ring R] [Ring A]

/-- Every element of the ambient ring can be cleared on the left by an ambient unit. -/
def ClearsLeft (f : R →+* A) : Prop :=
  ∀ a : A, ∃ d b : R, IsUnit (f d) ∧ f d * a = f b

/-- Every element of the ambient ring can be cleared on the right by an ambient unit. -/
def ClearsRight (f : R →+* A) : Prop :=
  ∀ a : A, ∃ d b : R, IsUnit (f d) ∧ a * f d = f b

private theorem mul_eq_zero_of_unit_left {a b : A} (ha : IsUnit a) (h : a * b = 0) : b = 0 :=
  ha.mul_right_inj.mp (h.trans (mul_zero a).symm)

private theorem mul_eq_zero_of_unit_right {a b : A} (ha : IsUnit a) (h : b * a = 0) : b = 0 :=
  ha.mul_left_inj.mp (h.trans (zero_mul a).symm)

/-- Central elements of the order commute with its fractions. -/
theorem mem_center_of_commutes (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f) {z : A}
    (hz : ∀ r : R, Commute z (f r)) : z ∈ Set.center A := by
  apply Semigroup.mem_center_iff.mpr
  intro a
  rcases hf with hl | hr
  · obtain ⟨d, b, hd, hb⟩ := hl a
    apply hd.mul_right_inj.mp
    calc
      f d * (a * z) = f b * z := by rw [← mul_assoc, hb]
      _ = z * f b := (hz b).eq.symm
      _ = f d * (z * a) := by rw [← hb, ← mul_assoc, (hz d).eq, mul_assoc]
  · obtain ⟨d, b, hd, hb⟩ := hr a
    apply hd.mul_left_inj.mp
    calc
      a * z * f d = f b * z := by rw [mul_assoc, (hz d).eq, ← mul_assoc, hb]
      _ = z * f b := (hz b).eq.symm
      _ = z * a * f d := by rw [← hb, mul_assoc]

/-- A central idempotent in a simple ring is zero or one. -/
theorem eq_zero_or_one_of_central_idem [IsSimpleRing A] {e : A}
    (he : IsIdempotentElem e) (hc : e ∈ Set.center A) : e = 0 ∨ e = 1 := by
  by_cases h : e = 0
  · exact Or.inl h
  · right
    have htop : TwoSidedIdeal.span {e} = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left (fun h0 => h ((TwoSidedIdeal.mem_bot _).mp
        (h0 ▸ TwoSidedIdeal.subset_span (Set.mem_singleton e))))
    obtain ⟨n, a, b, hs⟩ := QF101343.exists_sum_of_mem_span
      (htop.symm ▸ TwoSidedIdeal.mem_top A : (1 : A) ∈ TwoSidedIdeal.span {e})
    calc
      e = e * 1 := (mul_one e).symm
      _ = ∑ i, a i * e * b i := by
        rw [hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← Semigroup.mem_center_iff.mp hc (a i),
          mul_assoc (a i), he.eq]
      _ = 1 := hs.symm

section SimpleArtinian

variable [IsSimpleRing A] [IsSemisimpleRing Aᵐᵒᵖ]

private def rightRegularEquiv : Aᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] A :=
  { opAddEquiv.symm with map_smul' := fun _ _ => rfl }

private local instance : IsArtinian Aᵐᵒᵖ A :=
  isArtinian_of_linearEquiv rightRegularEquiv

private local instance : IsNoetherian Aᵐᵒᵖ A :=
  rightRegularEquiv.isNoetherian_iff.mp inferInstance

private local instance : IsSemisimpleModule Aᵐᵒᵖ A :=
  rightRegularEquiv.isSemisimpleModule_iff.mp inferInstance

private abbrev leftMul (a : A) : A →ₗ[Aᵐᵒᵖ] A := LinearMap.mulLeft Aᵐᵒᵖ a

omit [IsSimpleRing A] in
private theorem unit_of_ker_eq_bot {a : A} (ha : (leftMul a).ker = ⊥) : IsUnit a := by
  have hi := LinearMap.ker_eq_bot.mp ha
  obtain ⟨b, hb : a * b = 1⟩ := IsArtinian.surjective_of_injective_endomorphism _ hi 1
  apply isUnit_iff_exists.mpr
  refine ⟨b, hb, hi ?_⟩
  change a * (b * a) = a * 1
  rw [← mul_assoc, hb, one_mul, mul_one]

omit [IsSimpleRing A] in
private theorem leftMul_mem_of_order (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f)
    (W : Submodule Aᵐᵒᵖ A) (hW : ∀ r : R, ∀ x ∈ W, f r * x ∈ W)
    (a : A) (x : A) (hx : x ∈ W) : a * x ∈ W := by
  have cancel (d : R) (hd : IsUnit (f d)) (y : A) (hy : f d * y ∈ W) : y ∈ W := by
    let m : W →ₗ[Aᵐᵒᵖ] W := ((leftMul (f d)).comp W.subtype).codRestrict W
      (fun z => hW d z z.property)
    have hm : Function.Injective m := fun z w he =>
      Subtype.ext (hd.mul_right_inj.mp (congrArg Subtype.val he))
    obtain ⟨z, hz⟩ := IsArtinian.surjective_of_injective_endomorphism m hm ⟨f d * y, hy⟩
    exact (hd.mul_right_inj.mp (congrArg Subtype.val hz) : (z : A) = y) ▸ z.property
  rcases hf with hl | hr
  · obtain ⟨d, b, hd, hb⟩ := hl a
    exact cancel d hd _ (by rw [← mul_assoc, hb]; exact hW b x hx)
  · obtain ⟨d, b, hd, hb⟩ := hr a
    let u := hd.unit
    have hu : (u : A) = f d := hd.unit_spec
    have hu' : f d * (↑u⁻¹ : A) = 1 := by rw [← hu, Units.mul_inv]
    have hx' := cancel d hd ((↑u⁻¹ : A) * x) (by rwa [← mul_assoc, hu', one_mul])
    simpa only [← mul_assoc, ← hb, mul_assoc a, hu', mul_one] using hW b _ hx'

/-- The right ideal spanned by the orbit of a nonzero element under the order is the whole
ambient ring. Finite length makes this span invariant under inverse denominators. -/
theorem span_orbit (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f) {x : A} (hx : x ≠ 0) :
    Submodule.span Aᵐᵒᵖ (Set.range fun r : R => f r * x) = ⊤ := by
  let W := Submodule.span Aᵐᵒᵖ (Set.range fun r : R => f r * x)
  have hW (r : R) (z : A) (hz : z ∈ W) : f r * z ∈ W := by
    have hle : W ≤ W.comap (leftMul (f r)) := Submodule.span_le.mpr (by
      rintro _ ⟨s, rfl⟩
      change f r * (f s * x) ∈ W
      rw [← mul_assoc, ← map_mul]
      exact Submodule.subset_span ⟨r * s, rfl⟩)
    exact hle hz
  let J := TwoSidedIdeal.mk' (W : Set A) W.zero_mem (fun hx hy => W.add_mem hx hy)
    (fun hx => W.neg_mem hx) (fun {a x} hx => leftMul_mem_of_order f hf W hW a x hx)
    (fun {_ r} hs => W.smul_mem (op r) hs)
  have hxW : x ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have hxJ : x ∈ J := by dsimp only [J]; rw [TwoSidedIdeal.mem_mk']; exact hxW
  have hJ : J = ⊤ := by
    rcases eq_bot_or_eq_top J with h | h
    · exact (hx ((TwoSidedIdeal.mem_bot _).mp (h ▸ hxJ))).elim
    · exact h
  exact eq_top_iff.mpr fun y _ => by
    have hy : y ∈ J := hJ ▸ TwoSidedIdeal.mem_top A
    dsimp only [J] at hy
    rw [TwoSidedIdeal.mem_mk'] at hy
    exact hy

omit [IsSimpleRing A] [IsSemisimpleRing Aᵐᵒᵖ] in
private theorem apply_eq_mul (g : A →ₗ[Aᵐᵒᵖ] A) (z : A) : g z = g 1 * z := by
  simpa only [show op z • (1 : A) = z by change 1 * z = z; exact one_mul z]
    using (show g (op z • (1 : A)) = g 1 * z from g.map_smul (op z) 1)

private theorem exists_translate_outside (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f)
    (W : Submodule Aᵐᵒᵖ A) (hW : W ≠ ⊤) {z : A} (hz : z ≠ 0) :
    ∃ r : R, f r * z ∉ W := by
  by_contra! h
  exact hW (top_le_iff.mp ((span_orbit f hf hz) ▸ Submodule.span_le.mpr
    (by rintro _ ⟨r, rfl⟩; exact h r)))

/-- Find a left translate that sends the given vector nontrivially into a right ideal disjoint
from the old image. Clearing on the right preserves the chosen image. Clearing on the left
preserves the nonzero action of a projection onto a simple summand. -/
private theorem exists_disjoint_translate (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f)
    (W : Submodule Aᵐᵒᵖ A) (hW : W ≠ ⊤) {z : A} (hz : z ≠ 0) :
    ∃ t : R, f t * z ≠ 0 ∧ Disjoint W (leftMul (f t)).range := by
  classical
  rcases hf with hl | hr
  · have hs : ∃ V : Submodule Aᵐᵒᵖ A, IsSimpleModule Aᵐᵒᵖ V ∧ z ∉ (V.projection
        (exists_isCompl V).choose (exists_isCompl V).choose_spec).ker := by
      let Z := Submodule.span Aᵐᵒᵖ ({z} : Set A)
      have hzZ : z ∈ Z := Submodule.mem_span_singleton_self z
      have hZ : Z ≠ ⊥ := fun h => hz ((Submodule.mem_bot _).mp (h ▸ hzZ))
      obtain ⟨V, hV, hVZ⟩ := (eq_bot_or_exists_atom_le Z).resolve_left hZ
      let U := (exists_isCompl V).choose
      have hu : IsCompl V U := (exists_isCompl V).choose_spec
      refine ⟨V, isSimpleModule_iff_isAtom.mpr hV, fun he => hV.1 ?_⟩
      have hZU : Z ≤ U := Submodule.span_le.mpr (by
        rintro _ rfl
        rwa [← Submodule.ker_projection hu])
      exact le_bot_iff.mp (le_inf le_rfl (hVZ.trans hZU) |>.trans hu.disjoint.le_bot)
    obtain ⟨V, hV, hzV⟩ := hs
    let q := V.projection (exists_isCompl V).choose (exists_isCompl V).choose_spec
    obtain ⟨d, b, hd, hb⟩ := hl (q 1)
    have hqz : q z ≠ 0 := hzV
    have hbz : f b * z ≠ 0 := by
      rw [← hb, mul_assoc, ← apply_eq_mul q]
      exact fun he => hqz (mul_eq_zero_of_unit_left hd he)
    obtain ⟨r, hr⟩ := exists_translate_outside f (Or.inl hl) W hW hbz
    refine ⟨r * b, ?_, ?_⟩
    · rw [map_mul, mul_assoc]
      exact fun he => hr (he.symm ▸ W.zero_mem)
    · let g := (leftMul (f r * f d)).comp V.subtype
      have hcontain : (leftMul (f (r * b))).range ≤ g.range := by
        rintro _ ⟨x, rfl⟩
        refine ⟨⟨q x, Submodule.projection_apply_mem _ _⟩, ?_⟩
        change (f r * f d) * q x = f (r * b) * x
        rw [apply_eq_mul q, map_mul, ← hb]
        noncomm_ring
      have hnot : ¬ g.range ≤ W := fun he => hr (he (hcontain ⟨z, by simp⟩))
      have hatom : IsAtom g.range := by
        rw [← isSimpleModule_iff_isAtom]
        have hker : g.ker = ⊥ := (eq_bot_or_eq_top g.ker).resolve_right (fun hk => hnot (by
          rw [LinearMap.range_eq_bot.mpr (LinearMap.ker_eq_top.mp hk)]
          exact bot_le))
        exact IsSimpleModule.congr (LinearEquiv.ofInjective g (LinearMap.ker_eq_bot.mp hker)).symm
      have hInf : g.range ⊓ W < g.range :=
        lt_of_le_of_ne inf_le_left (fun h => hnot (h ▸ inf_le_right))
      exact (disjoint_iff.mpr (hatom.2 _ hInf)).symm.mono_right hcontain
  · obtain ⟨V, hV⟩ := exists_isCompl W
    let q := V.projection W hV.symm
    obtain ⟨d, b, hd, hb⟩ := hr (q 1)
    have hq : q ≠ 0 := by
      intro h
      have hker : q.ker = W := Submodule.ker_projection hV.symm
      rw [h, LinearMap.ker_zero] at hker
      exact hW hker.symm
    have hnot : ¬ ∀ r : R, f b * (f r * z) = 0 := by
      intro h
      have hle : Submodule.span Aᵐᵒᵖ (Set.range fun r : R => f r * z) ≤
          (leftMul (f b)).ker := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact h r)
      rw [span_orbit f (Or.inr hr) hz, top_le_iff] at hle
      have hb0 : f b = 0 := by
        have h1 : (1 : A) ∈ (leftMul (f b)).ker := hle.symm ▸ Submodule.mem_top
        simpa [leftMul] using h1
      apply hq
      apply LinearMap.ext
      intro x
      rw [apply_eq_mul q, mul_eq_zero_of_unit_right hd (hb.trans hb0), zero_mul]
      rfl
    push Not at hnot
    obtain ⟨r, hr⟩ := hnot
    refine ⟨b * r, by simpa [mul_assoc] using hr, hV.disjoint.mono_right ?_⟩
    rintro _ ⟨x, rfl⟩
    change f (b * r) * x ∈ V
    rw [map_mul, ← hb, mul_assoc, mul_assoc, ← apply_eq_mul q]
    exact Submodule.projection_apply_mem _ _

/-- A left ideal with no common right annihilator can correct any element to a unit
at this simple Artinian quotient. -/
theorem exists_unit_add (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f) (C : Ideal R)
    (hC : ∀ x : A, (∀ c ∈ C, f c * x = 0) → x = 0) (b : R) :
    ∃ c ∈ C, IsUnit (f (b + c)) := by
  let P (K : Submodule Aᵐᵒᵖ A) := ∀ b : R, (leftMul (f b)).ker = K →
    ∃ c ∈ C, IsUnit (f (b + c))
  refine IsArtinian.induction (P := P) (fun K ih b hK => ?_) _ b rfl
  by_cases hk : K = ⊥
  · exact ⟨0, C.zero_mem, by simpa using unit_of_ker_eq_bot (hK.trans hk)⟩
  have hw : (leftMul (f b)).range ≠ ⊤ := by
    intro he
    exact hk (hK ▸ LinearMap.ker_eq_bot.mpr
      (IsNoetherian.injective_of_surjective_endomorphism _ (LinearMap.range_eq_top.mp he)))
  obtain ⟨x, hx, hx0⟩ := K.ne_bot_iff.mp hk
  have hbx : f b * x = 0 := show x ∈ (leftMul (f b)).ker from hK.symm ▸ hx
  obtain ⟨c, hc, hcx⟩ : ∃ c ∈ C, f c * x ≠ 0 := by
    by_contra! h
    exact hx0 (hC x h)
  obtain ⟨t, ht, hdis⟩ := exists_disjoint_translate f hf _ hw hcx
  have hklt : (leftMul (f (b + t * c))).ker < K := by
    apply lt_of_le_of_ne
    · intro w hw'
      have hs : f b * w + f t * (f c * w) = 0 := by
        simpa [leftMul, add_mul, mul_assoc] using hw'
      have hmem : f b * w ∈ (leftMul (f t)).range := by
        refine ⟨-(f c * w), ?_⟩
        change f t * -(f c * w) = f b * w
        rw [mul_neg, neg_eq_iff_add_eq_zero]
        exact add_comm (f t * (f c * w)) (f b * w) ▸ hs
      have hzero := (Submodule.disjoint_def.mp hdis) (f b * w) ⟨w, rfl⟩ hmem
      rwa [← hK]
    · intro he
      have hx' : x ∈ (leftMul (f (b + t * c))).ker := he.symm ▸ hx
      have h : f (b + t * c) * x = 0 := hx'
      exact ht (by simpa [add_mul, mul_assoc, hbx] using h)
  obtain ⟨d, hd, hu⟩ := ih _ hklt (b + t * c) rfl
  exact ⟨t * c + d, C.add_mem (C.mul_mem_left _ hc) hd, by simpa [add_assoc] using hu⟩

/-- An ideal with nonzero image contains an ambient unit. -/
theorem exists_unit_in_ideal (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f)
    (I : TwoSidedIdeal R) (hI : ∃ t ∈ I, f t ≠ 0) : ∃ t ∈ I, IsUnit (f t) := by
  obtain ⟨t, ht, ht0⟩ := hI
  suffices h : ∀ x : A, (∀ c ∈ I.asIdeal, f c * x = 0) → x = 0 by
    simpa using exists_unit_add f hf I.asIdeal h 0
  intro x hx
  by_contra hx0
  have hspan : Submodule.span Aᵐᵒᵖ (Set.range fun r : R => f r * x) ≤
      (leftMul (f t)).ker := Submodule.span_le.mpr (by
    rintro _ ⟨r, rfl⟩
    change f t * (f r * x) = 0
    rw [← mul_assoc, ← map_mul]
    exact hx _ (I.mul_mem_right _ _ ht))
  rw [span_orbit f hf hx0, top_le_iff] at hspan
  have h1 : (1 : A) ∈ (leftMul (f t)).ker := hspan.symm ▸ Submodule.mem_top
  exact ht0 (by simpa [leftMul] using h1)

omit [IsSimpleRing A] in
/-- The unit test on the image of an order depends only on the kernel of its presentation. -/
theorem isUnit_iff_regular_image (f : R →+* A) (hf : ClearsLeft f ∨ ClearsRight f) (r : R) :
    IsUnit (f r) ↔ (∀ x : R, f (r * x) = 0 → f x = 0) ∧
      (∀ x : R, f (x * r) = 0 → f x = 0) := by
  refine ⟨fun h => ⟨fun x hx => mul_eq_zero_of_unit_left h (by simpa using hx),
    fun x hx => mul_eq_zero_of_unit_right h (by simpa using hx)⟩, ?_⟩
  rintro ⟨hl, hr⟩
  rcases hf with h | h
  · have hs : IsSemisimpleRing A := isSemisimpleRing_mulOpposite_iff.mp inferInstance
    have hi0 (x : A) (hx : x * f r = 0) : x = 0 := by
      obtain ⟨d, b, hd, hb⟩ := h x
      apply mul_eq_zero_of_unit_left hd
      rw [hb]
      apply hr
      rw [map_mul, ← hb, mul_assoc, hx, mul_zero]
    have hi : Function.Injective (LinearMap.mulRight A (f r)) :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hi0)
    obtain ⟨b, hb : b * f r = 1⟩ := IsArtinian.surjective_of_injective_endomorphism
      (LinearMap.mulRight A (f r)) hi 1
    refine isUnit_iff_exists.mpr ⟨b, hi ?_, hb⟩
    change (f r * b) * f r = 1 * f r
    rw [mul_assoc, hb, mul_one, one_mul]
  · apply unit_of_ker_eq_bot
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    obtain ⟨d, b, hd, hb⟩ := h x
    apply mul_eq_zero_of_unit_right hd
    rw [hb]
    apply hl
    change f r * x = 0 at hx
    rw [map_mul, ← hb, ← mul_assoc, hx, zero_mul]

end SimpleArtinian

end DartLean.BilateralFPF
