module

public import DartLean.Slop.CSContinuous.QuasiContinuousHullDescent
public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers
public import DartLean.Slop.Injectivity.SPRRegularSelfInjective
public import DartLean.Slop.Injectivity.FIHullMap
public import DartLean.Slop.Injectivity.InjectiveEndQuotient

@[expose] public section

/-! # A properly infinite quotient of a quasi-continuous ring that is not Dedekind finite

Let `R` be left quasi-continuous, `E` an injective hull of `R` as a left module, `Δ` the ideal of
endomorphisms of `E` with essential kernel, and `A = (End E ⧸ Δ)ᵐᵒᵖ`.  Extending right
multiplications gives a ring map `R → A` (`BilateralFI.intoOpposite`).

* `exists_intoOpposite_eq`: every idempotent of `A` is in the image of `R`.  It lifts to an
  idempotent of `End E`, which preserves `R` by Mohamed–Müller, *Continuous and Discrete Modules*,
  Theorem 2.8.
* `surjective_of_pInf_one`: a ring map onto all idempotents of a ring `S` with `1` properly
  infinite is surjective.
* `exists_pInf_quotient`: if `R` is not Dedekind finite, then `R` has a nonzero quotient ring that
  is von Neumann regular, left self-injective and properly infinite.  The quotient is a central
  corner of `A`; it exists by Goodearl, *Von Neumann Regular Rings*, 13.17 and 10.16.
-/

namespace DartLean.QCPInfQuotient

open MulOpposite CuntzRegular BilateralFI

universe u

section Surjective

variable {R S : Type*} [Ring R] [Ring S]

/-- If the image of `φ` contains all idempotents, it contains `f` with `p * f = f`, `f * p = 0`
for `p` idempotent, because `p + f` is idempotent. -/
theorem mem_range_of_offdiag {φ : R →+* S} (hφ : ∀ e : S, IsIdempotentElem e → e ∈ φ.range)
    {p f : S} (hp : IsIdempotentElem p) (hpf : p * f = f) (hfp : f * p = 0) : f ∈ φ.range := by
  have hff : f * f = 0 := by
    calc f * f = f * (p * f) := by rw [hpf]
      _ = 0 := by rw [← mul_assoc, hfp, zero_mul]
  have h : IsIdempotentElem (p + f) := by
    change (p + f) * (p + f) = p + f
    rw [add_mul, mul_add, mul_add, hp.eq, hpf, hfp, hff, add_zero, add_zero]
  simpa using φ.range.sub_mem (hφ _ h) (hφ _ hp)

/-- If the image of `φ` contains all idempotents, it contains `p * f * q` for `p` idempotent and
`q * p = 0`. -/
theorem mul_mul_mem_range {φ : R →+* S} (hφ : ∀ e : S, IsIdempotentElem e → e ∈ φ.range)
    {p q : S} (hp : IsIdempotentElem p) (hqp : q * p = 0) (f : S) : p * f * q ∈ φ.range :=
  mem_range_of_offdiag hφ hp (by rw [← mul_assoc, ← mul_assoc, hp.eq])
    (by rw [mul_assoc, hqp, mul_zero])

/-- A ring map whose image contains all idempotents of a ring with `1` properly infinite is
surjective. -/
theorem surjective_of_pInf_one {φ : R →+* S} (hφ : ∀ e : S, IsIdempotentElem e → e ∈ φ.range)
    (h : PInf (1 : S)) : Function.Surjective φ := by
  obtain ⟨s₁, s₂, t₁, t₂, -, -, -, -, -, -, -, -, h11, h12, h21, h22⟩ := h
  have hp : IsIdempotentElem (s₁ * t₁) := by
    change s₁ * t₁ * (s₁ * t₁) = s₁ * t₁
    rw [mul_assoc, ← mul_assoc t₁, h11, one_mul]
  have hq := hp.one_sub
  have hps : s₁ * t₁ * s₁ = s₁ := by rw [mul_assoc, h11, mul_one]
  have hrow (f : S) : s₁ * t₁ * f * (1 - s₁ * t₁) ∈ φ.range :=
    mul_mul_mem_range hφ hp (by rw [sub_mul, one_mul, hp.eq, sub_self]) f
  have hcol (f : S) : (1 - s₁ * t₁) * f * (s₁ * t₁) ∈ φ.range :=
    mul_mul_mem_range hφ hq (by rw [mul_sub, mul_one, hp.eq, sub_self]) f
  -- the diagonal block factors through the second copy
  have hdiag (f : S) : s₁ * t₁ * f * (s₁ * t₁) ∈ φ.range := by
    have h1 : s₁ * t₁ * f * (s₁ * t₂) ∈ φ.range :=
      mul_mul_mem_range hφ hp (by rw [mul_assoc, ← mul_assoc t₂, h21, zero_mul, mul_zero]) f
    have h2 : s₂ * t₁ ∈ φ.range :=
      mem_range_of_offdiag hφ hq
        (by rw [sub_mul, one_mul, mul_assoc, ← mul_assoc t₁, h12, zero_mul, mul_zero, sub_zero])
        (by rw [mul_sub, mul_one, mul_assoc, ← mul_assoc t₁, h11, one_mul, sub_self])
    have h3 := φ.range.mul_mem h1 h2
    rwa [mul_assoc _ (s₁ * t₂), mul_assoc s₁ t₂, ← mul_assoc t₂, h22, one_mul] at h3
  have hR (f : S) : s₁ * t₁ * f ∈ φ.range := by
    have := φ.range.add_mem (hdiag f) (hrow f)
    rwa [← mul_add, add_sub_cancel, mul_one] at this
  have hL (f : S) : f * (s₁ * t₁) ∈ φ.range := by
    have := φ.range.add_mem (hdiag f) (hcol f)
    rwa [← add_mul, ← add_mul, add_sub_cancel, one_mul] at this
  intro f
  have hf : t₁ * (s₁ * t₁) * (s₁ * t₁ * (s₁ * f)) = f := by
    rw [← mul_assoc t₁, h11, one_mul, ← mul_assoc (s₁ * t₁) s₁ f, hps, ← mul_assoc, h11, one_mul]
  exact hf ▸ φ.range.mul_mem (hL t₁) (hR (s₁ * f))

end Surjective

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}

local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "A" => (Module.End R E ⧸ Δ)ᵐᵒᵖ

/-- **Every idempotent of the hull quotient `A` of a left quasi-continuous ring `R` is the image
of an element of `R`.** -/
theorem exists_intoOpposite_eq (hqc : P_109.left R) (hι : IsInjectiveHull ι) {e : A}
    (he : IsIdempotentElem e) : e ∈ (intoOpposite hι).range := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective e.unop
  have hf' : IsIdempotentElem (Ideal.Quotient.mk Δ f) := by
    rw [hf]
    exact congrArg unop he.eq
  obtain ⟨p, hp, hpf⟩ := InjectiveEndQuotient.lift_idempotent hι.injective_module f hf'
  obtain ⟨r, hr⟩ :=
    FPFQCHull.exists_right_multiplier (FPFQCHull.preserves_idempotent hqc hι hp)
  refine ⟨r, unop_injective ?_⟩
  change Ideal.Quotient.mk Δ (extendEnd hι r) = e.unop
  rw [← hf, ← hpf, Ideal.Quotient.eq]
  refine QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range fun x => ?_
  rw [LinearMap.sub_apply, extendEnd_apply, hr, sub_self]

/-- The map from `R` to the hull quotient kills no nonzero idempotent. -/
theorem eq_zero_of_intoOpposite_eq_zero (hι : IsInjectiveHull ι) {e : R}
    (he : IsIdempotentElem e) (h : intoOpposite hι e = 0) : e = 0 := by
  have hmem : extendEnd hι e ∈ Δ := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg unop h)
  have hess := essential_comap ι (QCNonIBN.mem_singularIdeal.mp hmem)
  by_contra he0
  refine hess (Ideal.span {e})
    (fun hbot => he0 (Ideal.span_singleton_eq_bot.mp hbot)) ?_
  rw [eq_bot_iff]
  rintro x ⟨hx, hxe⟩
  have hx0 : extendEnd hι e (ι x) = 0 := hx
  rw [extendEnd_apply, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hxe] at hx0
  exact (Submodule.mem_bot R).mpr (hι.injective_map (hx0.trans ι.map_zero.symm))

/-- If the hull quotient is Dedekind finite, so is `R`. -/
theorem isDedekindFiniteMonoid_of_hull (hι : IsInjectiveHull ι)
    (h : IsDedekindFiniteMonoid A) : IsDedekindFiniteMonoid R := by
  refine ⟨fun {a b} hab => ?_⟩
  have hba : IsIdempotentElem (b * a) := by
    change b * a * (b * a) = b * a
    rw [mul_assoc, ← mul_assoc a, hab, one_mul]
  have h1 : intoOpposite hι b * intoOpposite hι a = 1 :=
    h.mul_eq_one_symm (by rw [← map_mul, hab, map_one])
  exact (sub_eq_zero.mp (eq_zero_of_intoOpposite_eq_zero hι hba.one_sub
    (by rw [map_sub, map_one, map_mul, h1, sub_self]))).symm

/-- Composing with the projection to a central corner keeps all idempotents in the image. -/
theorem mem_range_cornerHom {S T : Type*} [Ring S] [Ring T] {φ : S →+* T}
    (hφ : ∀ e : T, IsIdempotentElem e → e ∈ φ.range) {c : T} (hc : IsIdempotentElem c)
    (hcc : ∀ y : T, c * y = y * c) (e : hc.Corner) (he : IsIdempotentElem e) :
    e ∈ ((cornerHom hc hcc).comp φ).range := by
  obtain ⟨r, hr⟩ := hφ e.val (congrArg Subtype.val he.eq)
  refine ⟨r, Subtype.ext ?_⟩
  change c * φ r = e.val
  rw [hr]
  exact ((Subsemigroup.mem_corner_iff hc).mp e.property).1

/-- **A left quasi-continuous ring that is not Dedekind finite has a nonzero quotient ring that is
von Neumann regular, left self-injective and properly infinite.** -/
theorem exists_pInf_quotient (hqc : P_109.left R) (hdf : ¬ IsDedekindFiniteMonoid R) :
    ∃ (S : Type u) (_ : Ring S) (f : R →+* S), Function.Surjective f ∧ Nontrivial S ∧
      IsVonNeumannRegular S ∧ Module.Injective S S ∧ PInf (1 : S) := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hregA : IsVonNeumannRegular (Module.End R E ⧸ QCNonIBN.singularIdeal R E)ᵐᵒᵖ :=
    P_14.symmetric (InjectiveEndQuotient.regular hι.injective_module)
  -- a left self-injective central corner `B` of `A` that is not Dedekind finite
  obtain ⟨u, hu, huc, h12, hinj⟩ := SPRRegularSI.exists_split_abelian hregA
    (InjectiveEndQuotient.isCSRing_op hι.injective_module)
  have hvc := fun y => ((Semigroup.mem_center_iff.mp (one_sub_mem_center huc)) y).symm
  have hregB := Corner.isVonNeumannRegular hu.one_sub hregA
  have : IsStablyFiniteRing hu.Corner := P_42_of_P_13 (T_38 h12)
  have hdfB : ¬ IsDedekindFiniteMonoid hu.one_sub.Corner := fun h =>
    hdf (isDedekindFiniteMonoid_of_hull hι
      (SPRRegularSI.left_of_central_corners (P := P_41) (MP_5_of_MP_6 MP_6_P_41) hu huc
        (inferInstanceAs (IsDedekindFiniteMonoid hu.Corner)) h))
  obtain ⟨a, b, hab, hba⟩ : ∃ a b : hu.one_sub.Corner, a * b = 1 ∧ b * a ≠ 1 := by
    by_contra! h
    exact hdfB ⟨fun {a b} hab => h a b hab⟩
  -- a nonzero properly infinite central idempotent of `B`
  obtain ⟨c, hc, hcc, hc0, -, s₁, s₂, t₁, t₂, hs1, hs1', hs2, hs2', ht1, ht1', ht2, ht2',
    h11, h12, h21, h22⟩ :=
    exists_central_pInf (Module.Baer.of_injective hinj) hregB (isCSRing_of_injective hinj)
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregB)
      (show IsIdempotentElem (1 : hu.one_sub.Corner) from mul_one _) Set.one_mem_center
      (one_mul a) (mul_one a) (one_mul b) (mul_one b) hab hba
  let mk (a : hu.one_sub.Corner) (h : c * a = a) (h' : a * c = a) : hc.Corner :=
    ⟨a, (Subsemigroup.mem_corner_iff hc).mpr ⟨h, h'⟩⟩
  have hl (x : hc.Corner) : 1 * x = x := one_mul x
  have hr (x : hc.Corner) : x * 1 = x := mul_one x
  have hpi : PInf (1 : hc.Corner) :=
    ⟨mk s₁ hs1 hs1', mk s₂ hs2 hs2', mk t₁ ht1 ht1', mk t₂ ht2 ht2', hl _, hr _, hl _, hr _,
      hl _, hr _, hl _, hr _, Subtype.ext h11, Subtype.ext h12, Subtype.ext h21,
      Subtype.ext h22⟩
  have hcc' := fun y => ((Semigroup.mem_center_iff.mp hcc) y).symm
  exact ⟨hc.Corner, inferInstance, _,
    surjective_of_pInf_one (mem_range_cornerHom
      (mem_range_cornerHom (fun _ he => exists_intoOpposite_eq hqc hι he) hu.one_sub hvc)
      hc hcc') hpi,
    ⟨⟨1, 0, fun h => hc0 (congrArg Subtype.val h)⟩⟩, Corner.isVonNeumannRegular hc hregB,
    SerialSemiprimeSI.injective_corner (isSemiprime_of_isVonNeumannRegular hregB) hinj hc, hpi⟩

/-- A nonzero ring with `1` properly infinite is not Dedekind finite. -/
theorem not_isDedekindFiniteMonoid_of_pInf_one {S : Type*} [Ring S] [Nontrivial S]
    (h : PInf (1 : S)) : ¬ IsDedekindFiniteMonoid S := by
  intro hdf
  obtain ⟨s₁, s₂, t₁, t₂, -, -, -, -, -, -, -, -, h11, h12, -, h22⟩ := h
  have hs : s₂ = 0 := by
    rw [← one_mul s₂, ← hdf.mul_eq_one_symm h11, mul_assoc, h12, mul_zero]
  rw [hs, mul_zero] at h22
  exact zero_ne_one h22

end DartLean.QCPInfQuotient
