module

public import DartLean.Slop.FPF.FPFExchangeHullRange
public import DartLean.Slop.FPF.FPFExchangeCoreTest
public import DartLean.Slop.FPF.FPFExchangeLocalTrace
public import DartLean.Slop.FPF.FPFExchangeLattice
public import DartLean.Slop.CSContinuous.QuasiContinuousNonsingularHull
public import DartLean.Slop.RingProperties.P_110.Def

@[expose] public section

/-! # Cyclic submodules of exchange FPF hulls -/

/-! ## Singular vectors in an exchange FPF hull

The finite intersection test in an Artinian primitive factor lets one apply FPF
to finitely many multiplier translates of a singular vector. This forces a trace
map that is the identity on the regular module.
-/

section

namespace DartLean.FPFExchangeHull

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

/-- Every homomorphism sends a singular vector to a singular vector. -/
private theorem mem_singular_of_map {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {x : M}
    (hx : x ∈ singularSubmodule R M) : f x ∈ singularSubmodule R N := by
  apply (mem_singularSubmodule).mpr
  refine ((mem_singularSubmodule).mp hx).mono ?_
  intro r hr
  change r • f x = 0
  rw [← map_smul, show r • x = 0 from hr, map_zero]

private theorem mem_jacobson_of_singular {ι : R →ₗ[R] E}
    (hι : IsInjectiveHull ι) (hex : IsExchange R) {x : R}
    (hx : x ∈ singularSubmodule R R) : x ∈ Ring.jacobson R := by
  apply ker_representation_le_jacobson hι hex
  apply RingHom.mem_ker.mpr
  apply congrArg op
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact QCNonIBN.mem_singularIdeal_of_comp hι.injective_map hι.essential_range
    (ρ := LinearMap.mulRight R x) (fun a => FPFHullTrace.multiplier_apply hι (op x) a)
    (mem_singularSubmodule.mp hx)

private theorem annihilator_quot_le {S : Type*} [Ring S] (M : Ideal S) :
    Module.annihilator S (S ⧸ M) ≤ M := by
  intro r hr
  have h := Module.mem_annihilator.mp hr (Submodule.Quotient.mk (1 : S) : S ⧸ M)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h
  exact (Submodule.Quotient.mk_eq_zero M).mp h

/-- The regular module in an injective hull of an exchange FPF ring contains
every singular vector of the hull. -/
theorem singular_le_range {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (hex : P_47 R) (h79 : P_79.left R) :
    singularSubmodule R E ≤ LinearMap.range ι := by
  intro z hz
  let N := Submodule.span R ({ι 1, z} : Set E)
  have hN1 : ι 1 ∈ N := Submodule.subset_span (by simp)
  have hzN : z ∈ N := Submodule.subset_span (by simp)
  let D : Ideal Rᵐᵒᵖ :=
    { carrier := {a | ∃ g : N →ₗ[R] R, g ⟨ι 1, hN1⟩ = a.unop}
      zero_mem' := ⟨0, rfl⟩
      add_mem' := fun {a b} ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f + g, by
        rw [LinearMap.add_apply, hf, hg, unop_add]⟩
      smul_mem' := fun r a ⟨f, hf⟩ =>
        ⟨LinearMap.mulRight R r.unop ∘ₗ f, by
          change f ⟨ι 1, hN1⟩ * r.unop = (r * a).unop
          rw [hf, unop_mul]⟩ }
  have hD : D = ⊤ := by
    by_contra hD
    obtain ⟨M, hM, hDM⟩ := Ideal.exists_le_maximal D hD
    let K := Module.annihilator Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ M)
    have hKM : K ≤ M := annihilator_quot_le M
    have := primitive_semisimple_op hι hex h79 M hM
    obtain ⟨n, r, hr⟩ :=
      FPFExchangeOre.exists_core_test_of_artinian M K hKM
    let H (i : Fin n) := FPFHullTrace.multiplier hι (r i)
    let w : Option (Fin n) → E := fun i => i.elim (ι 1) (fun j => H j z)
    let L := Submodule.span R (Set.range w)
    have hw (i : Option (Fin n)) : w i ∈ L := Submodule.subset_span ⟨i, rfl⟩
    have hιL (a : R) : ι a ∈ L := by
      simpa only [w, Option.elim_none, ← map_smul, smul_eq_mul, mul_one] using
        L.smul_mem a (hw none)
    have hL : LinearMap.range ι ≤ L := by
      rintro _ ⟨a, rfl⟩
      exact hιL a
    have hfin : Module.Finite R L := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range w))
    obtain ⟨k, g, v, hg, hv⟩ := FPFHullTrace.exists_trace hι h79 L hL
    have hgood (j : Fin k) (x : L) : ∃ a : R, g j x = ι a ∧ op a ∈ M := by
      let gR : L →ₗ[R] R := (LinearEquiv.ofInjective ι hι.injective_map).symm.toLinearMap ∘ₗ
        (g j ∘ₗ L.subtype).codRestrict (LinearMap.range ι) (fun a => hg j a a.property)
      have hgR (a : L) : ι (gR a) = g j a :=
        congrArg Subtype.val ((LinearEquiv.ofInjective ι hι.injective_map).apply_symm_apply
          ((g j ∘ₗ L.subtype).codRestrict (LinearMap.range ι) (fun a => hg j a a.property) a))
      let b := gR ⟨ι 1, hιL 1⟩
      have hb : ∀ a : R, op (a * b) ∈ M := by
        have htest (i : Fin n) : op b * r i ∈ M := by
          apply hDM
          have hHN : N ≤ L.comap (H i) := by
            refine Submodule.span_le.mpr ?_
            intro x hx
            have hx' : x = ι 1 ∨ x = z := by simpa [Set.mem_insert_iff] using hx
            rcases hx' with rfl | rfl
            · change H i (ι 1) ∈ L
              rw [FPFHullTrace.multiplier_apply, one_mul]
              exact hιL _
            · exact hw (some i)
          let f : N →ₗ[R] R := gR ∘ₗ
            (H i ∘ₗ N.subtype).codRestrict L (fun x => hHN (show (x : E) ∈ N from x.property))
          refine ⟨f, ?_⟩
          change gR ⟨H i (ι 1), _⟩ = (r i).unop * b
          have hh : H i (ι 1) = (r i).unop • ι 1 := by
            rw [FPFHullTrace.multiplier_apply, one_mul, ← map_smul, smul_eq_mul, mul_one]
          calc
            _ = gR ((r i).unop • (⟨ι 1, hιL 1⟩ : L)) :=
              congrArg gR (Subtype.ext hh)
            _ = _ := by rw [map_smul, smul_eq_mul]
        intro a
        exact hr (op b) htest (op a)
      refine ⟨gR x, (hgR x).symm, ?_⟩
      have hm {x : E} (hx : x ∈ L) :
          ∀ a : R, op (a * gR ⟨x, hx⟩) ∈ M := by
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          cases i with
          | none => exact hb
          | some i =>
            intro a
            have hz' := mem_singular_of_map (H i) hz
            have hs : (⟨H i z, Submodule.subset_span ⟨some i, rfl⟩⟩ : L) ∈
                singularSubmodule R L := by
              apply (mem_singularSubmodule).mpr
              exact ((mem_singularSubmodule).mp hz').mono
                (fun r hr => Subtype.ext (show r • (H i z) = 0 from hr))
            have hj := mem_jacobson_of_singular hι hex (mem_singular_of_map gR hs)
            have hj' : op (a * gR ⟨H i z, _⟩) ∈ Ring.jacobson Rᵐᵒᵖ :=
              TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr
                ((Ring.jacobson R).mul_mem_left _ hj)
            have hJ : Ring.jacobson Rᵐᵒᵖ ≤ M := by
              rw [Ring.jacobson_eq_sInf_isMaximal]
              exact sInf_le hM
            exact hJ hj'
        | zero => intro a; simp [show (⟨0, _⟩ : L) = 0 from rfl]
        | add x y hx hy hx' hy' =>
          intro a
          change op (a * gR (⟨x, hx⟩ + ⟨y, hy⟩)) ∈ M
          rw [map_add, mul_add, op_add]
          exact M.add_mem (hx' a) (hy' a)
        | smul a x hx hx' =>
          intro b
          change op (b * gR (a • (⟨x, hx⟩ : L))) ∈ M
          rw [map_smul, smul_eq_mul, ← mul_assoc]
          exact hx' (b * a)
      simpa only [one_mul] using hm x.property (1 : R)
    have h₁ : op (1 : R) ∈ M := by
      choose a ha hm using fun j => hgood j (v j)
      have hsum : ∑ j, a j = 1 := hι.injective_map (by
        rw [map_sum, ← hv]
        exact Finset.sum_congr rfl fun j _ => (ha j).symm)
      rw [← hsum, show op (∑ j, a j) = ∑ j, op (a j) from map_sum MulOpposite.opAddEquiv _ _]
      exact M.sum_mem fun j _ => hm j
    exact hM.ne_top (M.eq_top_of_isUnit_mem h₁ isUnit_one)
  have hone : op (1 : R) ∈ D := hD ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := hone
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hn
    obtain ⟨x, ⟨hx, hxK⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp
      (hι.essential_range ((LinearMap.ker g).map N.subtype) (fun h =>
        hn (Submodule.map_injective_of_injective (Submodule.injective_subtype N)
          (h.trans (Submodule.map_bot N.subtype).symm))))
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨y, hy, hy'⟩ := hxK
    have hy'': y = a • ⟨ι 1, hN1⟩ := Subtype.ext (by
      change (y : E) = a • ι 1
      rwa [← map_smul, smul_eq_mul, mul_one])
    have ha : a = 0 := by
      have hy0 : g y = 0 := hy
      rwa [hy'', map_smul, hg, unop_op, smul_eq_mul, mul_one] at hy0
    exact hx0 (by rw [ha, map_zero])
  refine ⟨g ⟨z, hzN⟩, ?_⟩
  have he : (g ⟨z, hzN⟩) • ⟨ι 1, hN1⟩ = (⟨z, hzN⟩ : N) :=
    hginj (by rw [map_smul, hg, unop_op, smul_eq_mul, mul_one])
  have hz' : g ⟨z, hzN⟩ • ι 1 = z := congrArg Subtype.val he
  rwa [← map_smul, smul_eq_mul, mul_one] at hz'

end DartLean.FPFExchangeHull

end

/-! ## Lifting a cyclic generator from the multiplier image back to the hull -/

section

namespace DartLean.FPFExchangeHull

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "Q" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
include hι

private theorem exists_point_extension (x : E) :
    ∃ f : A, ∀ a : R, f (ι a) = a • x := by
  have hE := hι.injective_module
  obtain ⟨f, hf⟩ := hE.out ι hι.injective_map (LinearMap.toSpanSingleton R E x)
  exact ⟨f, hf⟩

private noncomputable def pointExtension (x : E) : A := (exists_point_extension hι x).choose

private theorem pointExtension_apply (x : E) (a : R) :
    pointExtension hι x (ι a) = a • x := (exists_point_extension hι x).choose_spec a

/-- The hull vector (x) defines an endomorphism class by extending the map (a ↦ ax)
from the regular module. -/
@[no_expose] noncomputable def pointClass : E →+ Qᵐᵒᵖ where
  toFun x := op (π (pointExtension hι x))
  map_zero' := by
    apply unop_injective
    change π (pointExtension hι 0) = 0
    rw [← map_zero π]
    exact FPFHullTrace.eq_class_of_agree hι fun a => by rw [pointExtension_apply, smul_zero]; rfl
  map_add' x y := by
    change op (π (pointExtension hι (x + y))) = op (π (pointExtension hι x) + π (pointExtension hι y))
    rw [← map_add]
    congr 1
    apply FPFHullTrace.eq_class_of_agree hι
    intro a
    rw [pointExtension_apply, LinearMap.add_apply, pointExtension_apply, pointExtension_apply, smul_add]

/-- Every endomorphism's class is represented by its value on the embedded unit. -/
theorem pointClass_apply_end (f : A) :
    pointClass hι (f (ι 1)) = op (π f) := by
  apply congrArg op
  apply FPFHullTrace.eq_class_of_agree hι
  intro a
  rw [pointExtension_apply, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

theorem pointClass_one : pointClass hι (ι 1) = 1 := by
  simpa only [one_apply_eq_self, map_one, op_one] using pointClass_apply_end hι (1 : A)

theorem pointClass_smul (a : R) (x : E) :
    pointClass hι (a • x) = representation hι a * pointClass hι x := by
  change op (π (pointExtension hι (a • x))) =
    op (π (pointExtension hι x) * π (FPFHullTrace.multiplier hι (op a)))
  rw [← map_mul]
  apply congrArg op
  apply FPFHullTrace.eq_class_of_agree hι
  intro b
  rw [pointExtension_apply, mul_apply_eq_comp, FPFHullTrace.multiplier_apply, unop_op,
    pointExtension_apply, mul_smul]

theorem pointClass_eq_zero_iff (x : E) : pointClass hι x = 0 ↔ x ∈ singularSubmodule R E := by
  constructor
  · intro hx
    apply mem_singularSubmodule.mpr
    have hz : π (pointExtension hι x) = 0 := op_injective hx
    have hess := essential_comap ι (QCNonIBN.mem_singularIdeal.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    apply hess.mono
    intro a ha
    change a • x = 0
    change pointExtension hι x (ι a) = 0 at ha
    rwa [pointExtension_apply] at ha
  · intro hx
    apply unop_injective
    change π (pointExtension hι x) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply QCNonIBN.mem_singularIdeal.mpr
    intro K hK hbot
    obtain ⟨y, ⟨⟨a, rfl⟩, hyK⟩, hya⟩ :=
      (Submodule.ne_bot_iff _).mp (hι.essential_range K hK)
    have hK' : K.comap ι ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨a, hyK, fun h => hya (by rw [h, map_zero])⟩
    obtain ⟨b, ⟨hb, hbK⟩, hb0⟩ := (Submodule.ne_bot_iff _).mp
      (mem_singularSubmodule.mp hx (K.comap ι) hK')
    have hmem : ι b ∈ LinearMap.ker (pointExtension hι x) ⊓ K :=
      ⟨by change pointExtension hι x (ι b) = 0; rw [pointExtension_apply]; exact hb, hbK⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hb0 (hι.injective_map (hmem.trans ι.map_zero.symm))

omit hι in
private theorem preserves_singular_of_end_unit {f : A} (hf : IsUnit f) (z : E)
    (hz : z ∈ singularSubmodule R E) : ∃ w ∈ singularSubmodule R E, f w = z := by
  obtain ⟨u, rfl⟩ := hf
  let g : A := ↑u⁻¹
  have hw : g z ∈ singularSubmodule R E := by
    apply mem_singularSubmodule.mpr
    refine (mem_singularSubmodule.mp hz).mono ?_
    intro r hr
    change r • g z = 0
    rw [← map_smul, show r • z = 0 from hr, map_zero]
  exact ⟨g z, hw, LinearMap.congr_fun (u.mul_inv) z⟩

/-- A generator in the hull quotient lifts to a free cyclic generator in the hull
once all singular vectors already lie in the embedded ring. -/
theorem exists_generator_of_quotient {x : E} (hsing : singularSubmodule R E ≤ LinearMap.range ι)
    (hdf : IsDedekindFiniteMonoid Qᵐᵒᵖ)
    {a b c d : R} (hc : representation hι c *
      (representation hι a + representation hι b * pointClass hι x) = 1)
    (hd : representation hι d *
      (representation hι a + representation hι b * pointClass hι x) = pointClass hι x) :
    ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v} := by
  let v := a • ι 1 + b • x
  have hv : pointClass hι v = representation hι a + representation hι b * pointClass hι x := by
    rw [map_add, pointClass_smul, pointClass_smul, pointClass_one, mul_one]
  rw [← hv] at hc hd
  have hv' : IsUnit (pointClass hι v) :=
    ⟨⟨pointClass hι v, representation hι c, hdf.mul_eq_one_symm hc, hc⟩, rfl⟩
  have hunit : IsUnit (pointExtension hι v) := by
    apply isUnit_of_isUnit_quotient_jacobson
    let ψ := Ideal.quotEquivOfEq (InjectiveEndQuotient.singular_eq_jacobson hι.injective_module)
    exact hv'.unop.map ψ.toRingHom
  have hmono : Function.Injective (pointExtension hι v) := (Module.End.isUnit_iff _).mp hunit |>.1
  let N := Submodule.span R ({ι 1, x} : Set E)
  let L := Submodule.span R ({v} : Set E)
  have hsingL : singularSubmodule R E ≤ L := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := preserves_singular_of_end_unit hunit z hz
    obtain ⟨r, rfl⟩ := hsing hw
    rw [pointExtension_apply] at hzw
    exact hzw ▸ L.smul_mem r (Submodule.mem_span_singleton_self v)
  have hmem {z : E} {r : R} (h : pointClass hι z = representation hι r * pointClass hι v) :
      z ∈ L := by
    have hZ : z - r • v ∈ singularSubmodule R E := by
      apply (pointClass_eq_zero_iff hι _).mp
      rw [map_sub, pointClass_smul, h, sub_self]
    have hs := L.add_mem (hsingL hZ) (L.smul_mem r (Submodule.mem_span_singleton_self v))
    rwa [sub_add_cancel] at hs
  refine ⟨v, fun r hr => ?_, le_antisymm ?_ ?_⟩
  · have hinj : ι r = 0 := hmono (by rw [pointExtension_apply, hr, map_zero])
    exact hι.injective_map (hinj.trans ι.map_zero.symm)
  · apply Submodule.span_le.mpr
    intro z hz
    rcases (show z = ι 1 ∨ z = x by simpa [N] using hz) with rfl | rfl
    · exact hmem ((pointClass_one hι).trans hc.symm)
    · exact hmem hd.symm
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    exact N.add_mem (N.smul_mem a (Submodule.subset_span (by simp)))
      (N.smul_mem b (Submodule.subset_span (by simp)))

end DartLean.FPFExchangeHull

end

/-! ## Two-generated submodules of an exchange FPF hull are free cyclic -/

section

namespace DartLean.FPFExchangeHull

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "Q" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

/-- The multiplier representation inherits the simultaneous trace identity from
actual endomorphisms of the hull. -/
theorem hasTrace {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (h79 : P_79.left R) :
    ExchangeLocalTrace.HasTrace (representation hι) := by
  classical
  intro I _ x
  let e := Fintype.equivFin I
  choose H hH using fun j : Fin (Fintype.card I) =>
    Ideal.Quotient.mk_surjective ((x (e.symm j)).unop)
  obtain ⟨n, g, a, hg, hgH, hsum⟩ := FPFHullTrace.exists_simultaneous_trace hι h79 H
  let e' := e.optionCongr
  have he (j : Option I) : op (π (Option.elim (e' j) 1 H)) = j.elim 1 x := by
    cases j with
    | none => simp [e']
    | some j =>
      change op (π (H (e j))) = x j
      rw [hH, Equiv.symm_apply_apply, op_unop]
  refine ⟨Fin n, inferInstance, fun i => op (π (g i)), fun i j => (a i (e' j)).unop, ?_, ?_⟩
  · intro i j
    rw [← he, ← op_mul, ← map_mul]
    have hmem : π (g i * Option.elim (e' j) 1 H) ∈ (FPFHullTrace.multiplierClass hι).range := by
      cases j with
      | none => simpa [e'] using hg i
      | some j => exact hgH i (e j)
    obtain ⟨r, hr⟩ := hmem
    exact ⟨r.unop, congrArg op (by simpa only [op_unop] using hr)⟩
  · have hh := congrArg (MulOpposite.opAddEquiv : Q ≃+ Qᵐᵒᵖ) hsum
    simp only [map_sum, opAddEquiv_apply, op_mul, op_one] at hh
    calc
      _ = ∑ i : Fin n, ∑ j : Option (Fin (Fintype.card I)),
          op (FPFHullTrace.multiplierClass hι (a i j)) *
            op (π (g i * j.elim 1 H)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Fintype.sum_equiv e'
        intro j
        rw [← he, map_mul, op_mul]
        rfl
      _ = 1 := hh

/-- A nonzero Pierce stalk is a simple Artinian ring, and its coefficient ring
generates the fractional ideal spanned by the unit and the chosen vector. -/
private theorem local_generator {B : Type u} [Ring B] (f : R →+* B)
    (hex : P_47 R) (htr : ExchangeLocalTrace.HasTrace f)
    (hreg : IsVonNeumannRegular B)
    (hfull : ∀ b : B, ∃ z : Subring.center B,
      z * z = z ∧ z.val * b = b ∧ z.val ∈ TwoSidedIdeal.span {b})
    {n : ℕ} (hbound : ∀ a : B, IsNilpotent a → a ^ n = 0)
    (q : B) (m : Ideal (Subring.center B)) (hm : m.IsMaximal) :
    ∃ a b c d : R, ExchangePierce.stalkπ m (f c * (f a + f b * q)) = 1 ∧
      ExchangePierce.stalkπ m (f d * (f a + f b * q)) = ExchangePierce.stalkπ m q := by
  let p := ExchangePierce.stalkπ m
  let S := (ExchangePierce.stalkIdeal m).ringCon.Quotient
  let T := (p.comp f).range
  let j : R →+* T := (p.comp f).rangeRestrict
  let f' := T.subtype
  obtain ⟨hsimple, hss⟩ := ExchangePierce.stalk_semisimple m hreg hfull hbound
  have htrace : ExchangeLocalTrace.HasTrace f' :=
    htr.surjective p (ExchangePierce.stalkπ_surjective m)
  have he : P_47 T := IsExchange.surjective hex j (RingHom.rangeRestrict_surjective _)
  have hs : IsArtinianRing S := inferInstance
  obtain ⟨k, _, D, _, ⟨φ⟩⟩ := IsSimpleRing.exists_ringEquiv_matrix_divisionRing S
  have htφ : ExchangeLocalTrace.HasTrace ((φ.toRingHom).comp f') := by
    intro I _ x
    obtain ⟨K, _, g, a, hg, ha⟩ := htrace I (φ.symm ∘ x)
    refine ⟨K, inferInstance, φ ∘ g, a, ?_, ?_⟩
    · intro i j
      obtain ⟨r, hr⟩ := hg i j
      have hh := congrArg φ hr
      have e : φ (j.elim 1 (φ.symm ∘ x)) = j.elim 1 x := by cases j <;> simp
      simpa only [RingHom.comp_apply, Function.comp_apply, map_mul, e] using
        (show _ ∈ (φ.toRingHom.comp f').range from ⟨r, by
          change φ (f' r) = _
          rw [hh, map_mul, e]⟩)
    · have hh := congrArg φ ha
      have e (j : Option I) : φ (j.elim 1 (φ.symm ∘ x)) = j.elim 1 x := by cases j <;> simp
      change (∑ i, ∑ j : Option I, φ (f' (a i j)) * (j.elim 1 x * φ (g i))) = 1
      simpa only [map_sum, map_mul, map_one, e] using hh
  have hden : ∃ s t : T, IsUnit (f' s) ∧ f' t = p q * f' s := by
    obtain ⟨s, t, hs, ht⟩ := FPFExchangeLattice.exists_right_denominator_of_matrix_trace
      (φ.toRingHom.comp f') htφ (φ (p q))
    refine ⟨s, t, ?_, φ.injective ?_⟩
    · have h := hs.map φ.symm.toRingHom
      change IsUnit (φ.symm (φ (f' s))) at h
      simpa only [RingEquiv.symm_apply_apply] using h
    · rw [map_mul]
      exact ht
  obtain ⟨s, t, hs, ht⟩ := hden
  obtain ⟨a, b, c, d, h₁, h₂⟩ :=
    ExchangeLocalTrace.exists_generator_pair f' Subtype.val_injective he htrace hs ht
  have hj : Function.Surjective j := RingHom.rangeRestrict_surjective _
  obtain ⟨a, rfl⟩ := hj a
  obtain ⟨b, rfl⟩ := hj b
  obtain ⟨c, rfl⟩ := hj c
  obtain ⟨d, rfl⟩ := hj d
  change p (f c) * (p (f a) + p (f b) * p q) = 1 at h₁
  change p (f d) * (p (f a) + p (f b) * p q) = p q at h₂
  exact ⟨a, b, c, d, by simpa only [map_mul, map_add] using h₁, by simpa only [map_mul, map_add] using h₂⟩

/-- A hull vector and the embedded unit generate a free cyclic module over an
exchange left FPF ring. -/
theorem exists_generator (hex : P_47 R) (h79 : P_79.left R)
    {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (x : E) :
    ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v} := by
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  have hcen (z : Subring.center Qᵐᵒᵖ) (hz : z * z = z) :
      z.val ∈ (representation hι).range := by
    have h := FPFHullTrace.center_idempotent_mem_range hι h79
      (f := z.val.unop) (congrArg (fun z : Subring.center Qᵐᵒᵖ => z.val.unop) hz)
      (unop_mem_center_iff.mpr z.property)
    obtain ⟨r, hr⟩ := h
    refine ⟨r.unop, ?_⟩
    change op (FPFHullTrace.multiplierClass hι (op r.unop)) = z.val
    rw [op_unop, hr, op_unop]
  have hfull (b : Qᵐᵒᵖ) : ∃ z : Subring.center Qᵐᵒᵖ,
      z * z = z ∧ z.val * b = b ∧ z.val ∈ TwoSidedIdeal.span {b} := by
    obtain ⟨y, hy⟩ := hreg b
    have hp : IsIdempotentElem (y * b) := by
      change y * b * (y * b) = y * b
      rw [mul_assoc, ← mul_assoc b, ← hy]
    obtain ⟨z, hz, hzc, hzp, -, hzf⟩ := exists_centralCover
      (isSemiprime_of_isVonNeumannRegular hreg)
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
      (InjectiveEndQuotient.isCSRing_op hι.injective_module) (y * b)
    have hzp' := FPFHullTrace.mem_span_of_centralCover hι h79 hp hz hzc hzp hzf
    have hle : TwoSidedIdeal.span {y * b} ≤ TwoSidedIdeal.span {b} :=
      TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr
        ((TwoSidedIdeal.span {b}).mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl)))
    refine ⟨⟨z, hzc⟩, Subtype.ext hz.eq, ?_, hle hzp'⟩
    change z * b = b
    have hb : b * (y * b) = b := by rw [← mul_assoc, ← hy]
    calc
      z * b = z * (b * (y * b)) := by rw [hb]
      _ = b * (z * (y * b)) := by rw [← mul_assoc, ← Semigroup.mem_center_iff.mp hzc b, mul_assoc]
      _ = b := by rw [hzp, hb]
  obtain ⟨n, -, hn⟩ := exists_nilpotence_bound hι h79
  obtain ⟨a, b, c, d, hc, hd⟩ := ExchangePierce.exists_generator_equations (representation hι) hcen
    (pointClass hι x) (local_generator (representation hι) hex (hasTrace hι h79) hreg hfull hn _)
  obtain ⟨e, he, hab, hfull'⟩ := FPFHullTrace.exists_full_abelianIdem hι h79
  have : IsStablyFiniteRing Qᵐᵒᵖ :=
    FPFHullInvariant.isStablyFiniteRing_of_full_abelian hreg he hab hfull'
  exact exists_generator_of_quotient hι (singular_le_range hι hex h79) inferInstance hc hd

end DartLean.FPFExchangeHull

end

/-! ## The extending property from cyclic submodules of the injective hull -/

section

namespace DartLean.FPFExchangeHull

open QCNonsingular

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

/-- If every two-generated submodule of the hull containing the regular module is
free cyclic, then every left ideal is essential in a summand of the regular module. -/
theorem isCSRing_of_cyclic_hull {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (hcyclic : ∀ x : E, ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v}) :
    IsCSRing R := by
  intro I
  obtain ⟨D, hID, -, ⟨C, hDC⟩, -⟩ :=
    exists_isCompl_isEssentialIn_of_injective hι.injective_module (Submodule.map ι I)
  let q := proj hDC.symm
  have hq (x : E) : q (q x) = q x := proj_of_mem hDC.symm (proj_mem hDC.symm x)
  have hqker : LinearMap.ker q = D := Submodule.ker_projection hDC.symm
  let K := D.comap ι
  have hIK : IsEssentialIn I K := by
    refine ⟨Submodule.map_le_iff_le_comap.mp hID.le, fun J hJ hJ0 hbot => ?_⟩
    have hJ' : Submodule.map ι J ≤ D := Submodule.map_le_iff_le_comap.mpr hJ
    have hJ0' : Submodule.map ι J ≠ ⊥ := fun h =>
      hJ0 (Submodule.map_injective_of_injective hι.injective_map
        (h.trans (Submodule.map_bot ι).symm))
    apply hID.2 (Submodule.map ι J) hJ' hJ0'
    rw [← Submodule.map_inf ι hι.injective_map, hbot, Submodule.map_bot]
  obtain ⟨v, hv, hvg⟩ := hcyclic (q (ι 1))
  have hqv : q v ∈ Submodule.span R ({q (ι 1)} : Set E) := by
    have hvN : v ∈ Submodule.span R ({ι 1, q (ι 1)} : Set E) :=
      hvg.symm ▸ Submodule.mem_span_singleton_self v
    have hmap := Submodule.mem_map_of_mem (f := q) hvN
    rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton, hq,
      Set.insert_eq_of_mem (Set.mem_singleton _)] at hmap
    exact hmap
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hqv
  have htN : q (ι 1) ∈ Submodule.span R ({v} : Set E) :=
    hvg ▸ Submodule.subset_span (by simp)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp htN
  have heq (x : R) : q (ι x) = (x * t) • v := by
    calc
      q (ι x) = x • q (ι 1) := by rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
      _ = _ := by rw [← ht, mul_smul]
  have hcoeff : (t * d) * t = t := by
    apply sub_eq_zero.mp
    apply hv
    have htd : (t * d) • q (ι 1) = q (ι 1) := by
      rw [mul_smul, hd, ← map_smul, ht, hq]
    rw [sub_smul, mul_smul, ht, htd, sub_self]
  have he : IsIdempotentElem (1 - t * d) :=
    IsIdempotentElem.one_sub (by change (t * d) * (t * d) = t * d; rw [← mul_assoc, hcoeff])
  have hK : K = Ideal.span ({1 - t * d} : Set R) := by
    ext x
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self he]
    change (ι x ∈ D) ↔ x * (1 - t * d) = x
    rw [← hqker, LinearMap.mem_ker, heq]
    constructor
    · intro hx
      have hx' := hv _ hx
      rw [mul_sub, mul_one, ← mul_assoc, hx', zero_mul, sub_zero]
    · intro hx
      have hx' : x * (t * d) = 0 := by
        rwa [mul_sub, mul_one, sub_eq_self] at hx
      have hx'' : x * t = 0 := by
        simpa only [mul_assoc, hcoeff, zero_mul] using congrArg (· * t) hx'
      simp only [hx'', zero_smul]
  exact ⟨K, ⟨Ideal.span {1 - (1 - t * d)}, hK ▸
    IsIdempotentElem.isCompl_span_singleton_one_sub he⟩, hIK⟩

end DartLean.FPFExchangeHull

end
