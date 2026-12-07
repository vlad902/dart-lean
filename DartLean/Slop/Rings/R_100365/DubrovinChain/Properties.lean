module

public import DartLean.Slop.Rings.R_100365.DubrovinChain.Injective
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.RingProperties.P_78.Def
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Localization.MaximalQuotientRing
public import TauCeti.RingTheory.LocalRing.Residue

@[expose] public section

/-! # Ring-theoretic properties of `A = S ⋉ (F/J)_τ` (the opposite of Dubrovin's ring)

For `D : R_100365.Data F`, the ring `A = D.A` is (left-handed statements; Dubrovin's ring is
`T = Aᵒᵖ`, see `DartLean/Slop/Rings/R_100365/`):

* local (`Data.isLocalRing`, in `Basic.lean`);
* left FPF (`Data.P_79_left`): a finitely generated faithful left module `X` has an element `x₀`
  with zero annihilator (because `A ā` lies in every nonzero left ideal); extending `a x₀ ↦ a w₀`
  into the injective module `W` gives a finitely generated submodule of `W` containing `w₀`, which
  is free of rank one, so `X` maps onto `A`;
* left Kasch (`Data.P_81_left`): the only simple module is `A/J(A) ≅ A ā`;
* essential left socle (`Data.P_101_left`);
* not left self-injective (`Data.not_P_80_left`), hence not left PF (`Data.not_P_78_left`):
  `a x̄ ↦ a` does not extend, since `x̄` has no right inverse;
* `x̄ ∈ J(A)` but `x̄` is not in the left singular ideal (its left annihilator is `0`).

Also: `MaxLeftQuotientRing.ofRing_surjective_of_mul_eq_zero`, a ring with a nonzero element killed
on the left by every nonunit (e.g. a local left Kasch ring) is its own maximal left quotient ring.
-/

namespace DartLean

universe u

open TrivSqZeroExt

/-- **A ring with a nonzero `y` killed on the left by every nonunit is its own maximal left
quotient ring.** Every dense left ideal `D` contains an `r` with `r y ≠ 0`, so `r` is a unit and
`D` is everything; a homomorphism defined on all of `B` is right multiplication by its value at
`1`. -/
theorem MaxLeftQuotientRing.ofRing_surjective_of_mul_eq_zero {B : Type u} [Ring B] {y : B}
    (hy0 : y ≠ 0) (hy : ∀ b : B, ¬ IsUnit b → b * y = 0) :
    Function.Surjective (MaxLeftQuotientRing.ofRing : B →+* MaxLeftQuotientRing B) := by
  intro q
  obtain ⟨f, rfl⟩ := MaxLeftQuotientRing.mk_surjective q
  obtain ⟨r, hr, hry⟩ := f.dense 1 y hy0
  have hu : IsUnit r := by
    by_contra h
    exact hry (hy r h)
  rw [mul_one] at hr
  have htop : (1 : B) ∈ f.dom := by
    obtain ⟨v, rfl⟩ := hu
    simpa using f.dom.smul_mem (↑v⁻¹ : B) hr
  refine ⟨f.toFun 1, ?_⟩
  have := MaxLeftQuotientRing.ofRing_mul_mk f htop
  rwa [map_one, one_mul, eq_comm] at this

namespace R_100365

namespace Data

variable {F : Type u} [Field F] (D : Data F)

/-- `ā` lies in every nonzero left ideal. -/
theorem abar_mem_of_ne_bot {N : Submodule D.A D.A} (hN : N ≠ ⊥) : D.abar ∈ N := by
  obtain ⟨n, hnN, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨b, hb⟩ := D.exists_mul_eq_abar n hn0
  rw [← hb]
  exact N.smul_mem b hnN

/-- `A ā` is a simple left ideal. -/
theorem isSimpleModule_span_abar : IsSimpleModule D.A (Submodule.span D.A {D.abar}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => D.abar_ne_zero ?_, fun N hN => ?_⟩
  · have := Submodule.mem_span_singleton_self (R := D.A) D.abar
    rw [h] at this
    exact (Submodule.mem_bot _).mp this
  · by_contra hN0
    exact hN.not_ge (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (D.abar_mem_of_ne_bot hN0)))

/-- **`A` has essential left socle** (in `T = Aᵒᵖ`: essential right socle). -/
theorem P_101_left : P_101.left D.A := by
  intro K hK h
  have hle : Submodule.span D.A {D.abar} ≤ Ring.socle D.A :=
    TauCeti.le_socle D.isSimpleModule_span_abar
  have hmem : D.abar ∈ Ring.socle D.A ⊓ K :=
    ⟨hle (Submodule.mem_span_singleton_self _), D.abar_mem_of_ne_bot hK⟩
  rw [h] at hmem
  exact D.abar_ne_zero hmem

/-- In a simple left `A`-module, `a x = 0` iff `a` is a nonunit (`a.fst ∈ J`). -/
theorem smul_eq_zero_iff_of_isSimpleModule {X : Type*} [AddCommGroup X] [Module D.A X]
    [IsSimpleModule D.A X] {x : X} (hx : x ≠ 0) (a : D.A) :
    a • x = 0 ↔ (a.fst : F) ∈ D.J := by
  constructor
  · intro h
    by_contra hJ
    obtain ⟨v, rfl⟩ := (D.isUnit_iff a).mpr hJ
    exact hx (by simpa using congrArg (fun y => (↑v⁻¹ : D.A) • y) h)
  · intro hJ
    by_contra hne
    have htop := IsSimpleModule.span_singleton_eq_top D.A hne
    have hxmem : x ∈ Submodule.span D.A {a • x} := by rw [htop]; exact Submodule.mem_top
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxmem
    have hunit : IsUnit (1 - b * a) := by
      rw [D.isUnit_iff]
      intro h1
      apply D.one_notMem
      have h2 := D.J.add_mem h1 (D.mul_mem_J (b.fst).property hJ)
      simpa using h2
    obtain ⟨v, hv⟩ := hunit
    have h0 : (1 - b * a) • x = 0 := by rw [sub_smul, one_smul, mul_smul, hb, sub_self]
    rw [← hv] at h0
    exact hx (by simpa using congrArg (fun y => (↑v⁻¹ : D.A) • y) h0)

/-- **`A` is left Kasch** (in `T = Aᵒᵖ`: right Kasch). Every simple module is `≅ A/J(A) ≅ A ā`. -/
theorem P_81_left : P_81.{u}.left D.A := by
  intro X _ _ hX
  have := IsSimpleModule.nontrivial D.A X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let πX := LinearMap.toSpanSingleton D.A X x
  let πa := LinearMap.toSpanSingleton D.A D.A D.abar
  have hker : LinearMap.ker πX = LinearMap.ker πa := by
    ext a
    simp only [LinearMap.mem_ker, πX, πa, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [D.smul_eq_zero_iff_of_isSimpleModule hx, D.mul_abar_eq_zero_iff]
  let e1 := πX.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective D.A hx)
  let e2 := πa.quotKerEquivRange
  let e3 := Submodule.quotEquivOfEq _ _ hker
  let e : X ≃ₗ[D.A] LinearMap.range πa := e1.symm ≪≫ₗ e3 ≪≫ₗ e2
  exact ⟨LinearMap.range πa, IsSimpleModule.congr e.symm, ⟨e⟩⟩

/-- **`A` is left FPF** (in `T = Aᵒᵖ`: right FPF). -/
theorem P_79_left : P_79.{u}.left D.A := by
  intro X _ _ hfin hfaith
  -- an element with zero annihilator
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, ∀ a : D.A, a • x₀ = 0 → a = 0 := by
    by_contra hcon
    simp only [not_exists, not_forall] at hcon
    apply D.abar_ne_zero
    apply hfaith.eq_of_smul_eq_smul
    intro x
    obtain ⟨a, ha, ha0⟩ := hcon x
    obtain ⟨b, hb⟩ := D.exists_mul_eq_abar a ha0
    rw [← hb, mul_smul, ha, smul_zero, zero_smul]
  have hinj : Function.Injective (LinearMap.toSpanSingleton D.A X x₀) :=
    injective_iff_map_eq_zero _ |>.mpr fun a ha => hx₀ a ha
  obtain ⟨h, hh⟩ := D.baer.extension_property (LinearMap.toSpanSingleton D.A X x₀) hinj
    (LinearMap.toSpanSingleton D.A D.W D.w₀)
  have hfg : (LinearMap.range h).FG := by
    rw [LinearMap.range_eq_map]
    exact hfin.fg_top.map h
  have hw₀ : D.w₀ ∈ LinearMap.range h :=
    ⟨x₀, by simpa using LinearMap.congr_fun hh 1⟩
  obtain ⟨w, hw, hann⟩ := D.exists_eq_span_singleton_of_fg hfg hw₀
  have hinjw : Function.Injective (LinearMap.toSpanSingleton D.A D.W w) :=
    injective_iff_map_eq_zero _ |>.mpr fun a ha => hann a ha
  let e := LinearEquiv.ofInjective _ hinjw
  have hmem : ∀ x, h x ∈ LinearMap.range (LinearMap.toSpanSingleton D.A D.W w) := fun x => by
    rw [← LinearMap.span_singleton_eq_range, ← hw]
    exact LinearMap.mem_range_self h x
  let f : X →ₗ[D.A] D.A := e.symm.toLinearMap ∘ₗ h.codRestrict _ hmem
  refine ⟨1, f ∘ₗ LinearMap.proj 0, fun a => ?_⟩
  obtain ⟨x, hx⟩ : a • w ∈ LinearMap.range h := by
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  refine ⟨fun _ => x, ?_⟩
  simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply, hx,
    LinearMap.toSpanSingleton_apply]

/-- **`A` is not left self-injective** (in `T = Aᵒᵖ`: not right self-injective). -/
theorem not_P_80_left : ¬ P_80.left D.A := by
  intro hinj
  have hb : Module.Baer D.A D.A := Module.Baer.of_injective hinj
  have hinjx : Function.Injective (LinearMap.toSpanSingleton D.A D.A D.xbar) :=
    injective_iff_map_eq_zero _ |>.mpr fun a ha => D.eq_zero_of_mul_xbar_eq_zero ha
  let e := LinearEquiv.ofInjective _ hinjx
  obtain ⟨g', hg'⟩ := hb (LinearMap.range (LinearMap.toSpanSingleton D.A D.A D.xbar))
    e.symm.toLinearMap
  have hx : D.xbar ∈ LinearMap.range (LinearMap.toSpanSingleton D.A D.A D.xbar) :=
    ⟨1, by simp⟩
  have h1 := hg' D.xbar hx
  have h2 : e.symm ⟨D.xbar, hx⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [LinearEquiv.ofInjective_apply, LinearMap.toSpanSingleton_apply, one_smul]
  have h3 : g' D.xbar = D.xbar * g' 1 := by
    rw [← smul_eq_mul, ← g'.map_smul, smul_eq_mul, mul_one]
  rw [h3, LinearEquiv.coe_toLinearMap, h2] at h1
  apply D.one_notMem
  have h4 := congrArg (fun a : D.A => (a.fst : F)) h1
  simp only [fst_mul', Subring.coe_mul, fst_one, OneMemClass.coe_one] at h4
  rw [← h4]
  exact D.mul_mem_J' D.x_mem (g' 1).fst.property

/-- **`A` is not left PF.** -/
theorem not_P_78_left : ¬ P_78.left D.A := fun h => D.not_P_80_left h.1

/-- `x̄ ∈ J(A)`. -/
theorem xbar_mem_jacobson : D.xbar ∈ Ring.jacobson D.A :=
  TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr D.xbar_not_isUnit

/-- `x̄` is not in the left singular ideal of `A`: its left annihilator is `0`. -/
theorem xbar_notMem_singularIdeal : D.xbar ∉ singularIdeal D.A := by
  rw [mem_singularIdeal]
  intro h
  have h1 := h ⊤ (by simp)
  apply h1
  rw [eq_bot_iff]
  intro a ⟨ha, _⟩
  exact (Submodule.mem_bot _).mpr (D.eq_zero_of_mul_xbar_eq_zero
    (mem_leftAnnihilator_singleton.mp ha))

/-- `A` is its own maximal left quotient ring. -/
theorem ofRing_surjective :
    Function.Surjective (MaxLeftQuotientRing.ofRing : D.A →+* MaxLeftQuotientRing D.A) :=
  MaxLeftQuotientRing.ofRing_surjective_of_mul_eq_zero D.abar_ne_zero
    fun _ hb => D.mul_abar_eq_zero_of_not_isUnit hb

end Data

end R_100365

end DartLean
