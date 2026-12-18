module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.FPF.FPFHullUnitAssembly
public import DartLean.Slop.FPF.FPFHullFiniteType
public import DartLean.Slop.FPF.FPFHullBiregular
public import DartLean.Slop.FPF.FPFHullMatrix

@[expose] public section

/-! # Free cyclic hull submodules over left Bézout left FPF rings

Let `E` be an injective hull of the left regular module of a left FPF ring `R`.

* `exists_unit_preserving`: for every `x ∈ E` there is an automorphism `F` of `E` with
  `F 1 ∈ R` and `F x ∈ R`. In each simple quotient of the hull endomorphism quotient, a
  trace over a finite frame at a full abelian idempotent is converted into a unit by basis
  selection. Central-idempotent patching makes the local units global. This is the
  construction used for `FPFHullTrace.injective_of_trace_assembly`, without the
  co-Hopfian step at the end.
* `exists_generator`: if `R` is also left Bézout, the span of `1` and `x` in `E` is free
  cyclic. Write `F(R 1 + R x) = R d` and `F 1 = h d`. The class of `F` is the multiplier class
  of `h d`, which factors through the class of `d`. Direct finiteness of the hull quotient
  makes the class of `d` a unit, so `d` has zero left annihilator.

The free cyclic statement is the hypothesis of `FPFExchangeHull.isCSRing_of_cyclic_hull` and
of `FPFExchangeOre.P_94_right_of_cyclic_hull`.
-/

namespace DartLean.FPFBezoutHull

open MulOpposite FPFHullTrace

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

include hι

/-- The hull endomorphism quotient of a left FPF ring is directly finite. -/
theorem isDedekindFinite (h79 : P_79.left R) : IsDedekindFiniteMonoid Q := by
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
  have : IsStablyFiniteRing Qᵐᵒᵖ :=
    FPFHullInvariant.isStablyFiniteRing_of_full_abelian hreg he hab hfull
  have : IsStablyFiniteRing Q :=
    (P_42.symmetric_iff Q).mpr (show IsStablyFiniteRing Qᵐᵒᵖ from inferInstance)
  infer_instance

/-- Over a left FPF ring, an automorphism of the injective hull sends the embedded unit and
any prescribed hull vector into the regular module. -/
theorem exists_unit_preserving (h79 : P_79.left R) (x : E) :
    ∃ F : A, IsUnit F ∧ F (ι 1) ∈ LinearMap.range ι ∧ F x ∈ LinearMap.range ι := by
  classical
  -- The finite test family from a full abelian idempotent of the hull quotient.
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
  let ε : Q := e.unop
  have hε : IsIdempotentElem ε := congrArg unop he.eq
  have hεop : IsIdempotentElem (op ε) := by change IsIdempotentElem e; exact he
  have hDop : P_12 hεop.Corner := P_12_corner_of_isAbelianIdem hreg he hab
  have hD : P_12 hε.Corner := (P_12.symmetric_iff _).mpr
    (P_12.well_defined (opCornerEquiv' hε hεop).symm hDop)
  obtain ⟨m, a, b, hs⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  have hs' : ∑ i, (b i).unop * ε * (a i).unop = 1 := by
    have H := congrArg ((opAddEquiv : Q ≃+ Qᵐᵒᵖ).symm) hs
    rw [map_sum] at H
    change ∑ i, (b i).unop * (ε * (a i).unop) = 1 at H
    simpa only [mul_assoc] using H
  obtain ⟨k, H, hH⟩ := exists_trace_assembly_of_support
    (exists_central_support hι h79) (multiplierClass hι).range
    (fun c hc hcc => center_idempotent_mem_range hι h79 hc hcc)
    hε hD (fun i => (b i).unop) (fun i => (a i).unop) hs'
  -- Lift the family and take a trace on the finite module it generates.
  choose L hL using fun j => Ideal.Quotient.mk_surjective (H j)
  let L' (j : Option (Fin k)) : A := j.elim 1 L
  have hπL (j : Fin k) : π (L' (some j)) = H j := hL j
  let N := Submodule.span R (Set.range (fun j => L' j (ι 1)) ∪
    Set.range (fun j => L' j x))
  have hN₁ (j : Option (Fin k)) : L' j (ι 1) ∈ N :=
    Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have hNx (j : Option (Fin k)) : L' j x ∈ N :=
    Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hN : LinearMap.range ι ≤ N := by
    rintro _ ⟨r, rfl⟩
    simpa [L', ← map_smul, smul_eq_mul] using N.smul_mem r (hN₁ none)
  let : Module.Finite R N := Module.Finite.of_fg (Submodule.fg_span
    ((Set.finite_range _).union (Set.finite_range _)))
  obtain ⟨n, g, v, hg, hv⟩ := exists_trace hι h79 N hN
  choose B hB using fun i => hι.injective_module.out ι hι.injective_map
    (LinearMap.toSpanSingleton R E (v i : E))
  have hgen : ∃ w : Fin n → Q, ∑ i, π (g i) * w i = 1 := by
    refine ⟨fun i => π (B i), ?_⟩
    simp_rw [← map_mul, ← map_sum]
    rw [← map_one π]
    apply eq_class_of_agree hι
    intro r
    change (∑ i, g i * B i) (ι r) = ι r
    have hr : ι r = r • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    have hB₁ (i : Fin n) : B i (ι 1) = v i := by
      simpa [LinearMap.toSpanSingleton_apply] using hB i 1
    rw [hr, map_smul]
    congr 1
    rw [LinearMap.sum_apply]
    simp_rw [mul_apply_eq_comp, hB₁]
    exact hv
  -- Assemble a unit from the trace.
  obtain ⟨t, i, j, c, hu⟩ := hH (fun i => π (g i)) hgen
  choose r hr using fun l => (c l).property
  let F : A := ∑ l, multiplier hι (r l) * g (i l) * L' (some (j l))
  have hπF : IsUnit (π F) := by
    change IsUnit (π (∑ l, multiplier hι (r l) * g (i l) * L' (some (j l))))
    simp only [map_sum, map_mul, hπL]
    change IsUnit (∑ l, multiplierClass hι (r l) * π (g (i l)) * H (j l))
    simpa only [hr] using hu
  have hF : IsUnit F :=
    (isUnit_iff_isUnit_map_of_ker_le_jacobson π Ideal.Quotient.mk_surjective
      (fun y hy => by
        rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hy)).mpr hπF
  have hFy (y : E) (hy : ∀ l, L' l y ∈ N) : F y ∈ LinearMap.range ι := by
    change (∑ l, multiplier hι (r l) * g (i l) * L' (some (j l))) y ∈ LinearMap.range ι
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro l _
    obtain ⟨s, hs⟩ := hg (i l) _ (hy (some (j l)))
    change multiplier hι (r l) (g (i l) (L' (some (j l)) y)) ∈ LinearMap.range ι
    rw [← hs, multiplier_apply]
    exact LinearMap.mem_range_self ι _
  exact ⟨F, hF, hFy _ hN₁, hFy _ hNx⟩

/-- Over a left Bézout left FPF ring, the embedded unit and any vector of the injective
hull span a free cyclic submodule. -/
theorem exists_generator (h67 : P_67.left R) (h79 : P_79.left R) (x : E) :
    ∃ v : E, (∀ a : R, a • v = 0 → a = 0) ∧
      Submodule.span R ({ι 1, x} : Set E) = Submodule.span R {v} := by
  have hB : IsBezout R := h67
  obtain ⟨F, hF, ⟨s, hs⟩, ⟨t, ht⟩⟩ := exists_unit_preserving hι h79 x
  have hFinj : Function.Injective F := ((Module.End.isUnit_iff F).mp hF).1
  obtain ⟨d, hd⟩ := IsBezout.isPrincipal_of_FG (Ideal.span ({s, t} : Set R))
    (Submodule.fg_span (Set.toFinite _))
  have hd' : Ideal.span ({s, t} : Set R) = Ideal.span {d} := by
    rw [hd]
  have hsd : s ∈ Ideal.span ({d} : Set R) := hd' ▸ Ideal.subset_span (by simp)
  have htd : t ∈ Ideal.span ({d} : Set R) := hd' ▸ Ideal.subset_span (by simp)
  have hdst : d ∈ Ideal.span ({s, t} : Set R) := hd'.symm ▸ Ideal.mem_span_singleton_self d
  obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hsd
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp htd
  obtain ⟨y, z, hyz⟩ := Submodule.mem_span_pair.mp hdst
  simp only [smul_eq_mul] at hyz
  let v := y • ι 1 + z • x
  have hFv : F v = ι d := by
    rw [map_add, map_smul, map_smul, ← hs, ← ht, ← map_smul, ← map_smul, ← map_add,
      smul_eq_mul, smul_eq_mul, hyz]
  have hF₁ : F (ι 1) = F (h • v) := by rw [map_smul, hFv, ← map_smul, smul_eq_mul, hs]
  have hFx : F x = F (k • v) := by rw [map_smul, hFv, ← map_smul, smul_eq_mul, ht]
  -- The class of `F` is the multiplier class of `h * d`, a unit.
  have hπF : π F = multiplierClass hι (op d) * multiplierClass hι (op h) := by
    rw [eq_multiplierClass_of_apply hι hs.symm, ← map_mul, ← op_mul]
  have hdf := isDedekindFinite hι h79
  obtain ⟨u, hu⟩ := hF.map π
  have hdu : IsUnit (multiplierClass hι (op d)) := by
    have h1 : multiplierClass hι (op d) * (multiplierClass hι (op h) * ↑u⁻¹) = 1 := by
      rw [← mul_assoc, ← hπF, ← hu, Units.mul_inv]
    exact isUnit_iff_exists.mpr ⟨_, h1, hdf.mul_eq_one_symm h1⟩
  have hmu : IsUnit (multiplier hι (op d)) :=
    (isUnit_iff_isUnit_map_of_ker_le_jacobson π Ideal.Quotient.mk_surjective
      (fun y hy => by
        rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hy)).mpr hdu
  refine ⟨v, fun a ha => ?_, le_antisymm ?_ ?_⟩
  · have had : a * d = 0 := by
      apply hι.injective_map
      rw [map_zero, ← smul_eq_mul, map_smul, ← hFv, ← map_smul, ha, map_zero]
    apply hι.injective_map
    apply ((Module.End.isUnit_iff _).mp hmu).1
    rw [multiplier_apply, unop_op, had, map_zero ι, map_zero]
  · apply Submodule.span_le.mpr
    intro w hw
    rcases (show w = ι 1 ∨ w = x by simpa using hw) with rfl | rfl
    · rw [hFinj hF₁]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [hFinj hFx]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end DartLean.FPFBezoutHull
