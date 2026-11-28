module

public import DartLean.Slop.FPF.FPFOppositeCS
public import DartLean.Slop.FPF.FPFRegularSelfInjective
public import DartLean.Slop.RingTheorems.T_100652
public import DartLean.Slop.RingTheorems.T_101449.HullDescent
public import DartLean.Slop.RingTheorems.T_101449.InjectiveEndQuotient
public import DartLean.Slop.Regular.CentralProperInfiniteness

@[expose] public section

/-! # Opposite quasi-continuity forces an FPF ring to be stably finite

A directly infinite ring gives a directly infinite regular quotient of the endomorphism ring of
its opposite regular module's injective hull. This quotient is CS on the relevant side and has a
nonzero properly infinite central idempotent. Quasi-continuity pulls the lifted Cuntz relations back
to the ring. The trace obstruction from the opposite CS condition excludes them. Direct finiteness
then gives stable finiteness by the quasi-continuous cancellation theorem.

The argument is a synthesis of the injective-hull methods of Mohamed–Müller, *Continuous and
Discrete Modules*, and the regular-ring decomposition of Goodearl, *Von Neumann Regular Rings*.
The stated FPF implication has no direct citation in these or in Faith–Page, *FPF Ring Theory*.
-/

namespace DartLean

open MulOpposite

universe u

namespace FPFQCHull

variable {R : Type u} [Ring R] {E : Type u} [AddCommGroup E] [Module R E]
variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

private noncomputable def extend (x : R) : A :=
  Classical.choose (hι.injective_module.out ι hι.injective_map (ι ∘ₗ LinearMap.mulRight R x))

private theorem extend_apply (x r : R) : extend hι x (ι r) = ι (r * x) :=
  Classical.choose_spec (hι.injective_module.out ι hι.injective_map
    (ι ∘ₗ LinearMap.mulRight R x)) r

include hι in
private theorem mk_eq_of_agree {f g : A} (h : ∀ x, f (ι x) = g (ι x)) :
    π f = π g := by
  rw [Ideal.Quotient.eq]
  refine QCNonIBN.mem_singularIdeal_of_comp_zero hι.injective_map hι.essential_range fun x => ?_
  rw [LinearMap.sub_apply, h, sub_self]

private noncomputable def toHullQuotient : R →+* (A ⧸ Δ)ᵐᵒᵖ where
  toFun r := op (π (extend hι r))
  map_one' := by
    apply unop_injective
    change π (extend hι 1) = 1
    rw [← map_one π]
    exact mk_eq_of_agree hι (fun x => by simp [extend_apply])
  map_mul' r s := by
    apply unop_injective
    change π (extend hι (r * s)) = π (extend hι s) * π (extend hι r)
    rw [← map_mul]
    refine mk_eq_of_agree hι fun x => ?_
    change extend hι (r * s) (ι x) = extend hι s (extend hι r (ι x))
    rw [extend_apply, extend_apply, extend_apply, mul_assoc]
  map_zero' := by
    apply unop_injective
    change π (extend hι 0) = 0
    rw [← map_zero π]
    exact mk_eq_of_agree hι (fun x => by simp [extend_apply])
  map_add' r s := by
    apply unop_injective
    change π (extend hι (r + s)) = π (extend hι r) + π (extend hι s)
    rw [← map_add]
    exact mk_eq_of_agree hι (fun x => by simp [extend_apply, mul_add])

private theorem idem_ne_zero_toHullQuotient {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    toHullQuotient hι e ≠ 0 := by
  intro hz
  have hmem : extend hι e ∈ Δ :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrArg unop hz)
  have hker := (QCNonIBN.mem_singularIdeal (R := R) (E := E)).mp hmem
  let W : Submodule R E := Submodule.span R {ι e}
  have hW : W ≠ ⊥ := fun h =>
    he0 (hι.injective_map ((Submodule.span_singleton_eq_bot.mp h).trans (map_zero ι).symm))
  apply hker W hW
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx.2
  have hfix : extend hι e x = x := by
    rw [← ha, map_smul, extend_apply, he.eq]
  exact (Submodule.mem_bot R).mpr (hfix.symm.trans (LinearMap.mem_ker.mp hx.1))

include hι in
private theorem not_df_hullQuotient (hdf : ¬ IsDedekindFiniteMonoid R) :
    ¬ IsDedekindFiniteMonoid (A ⧸ Δ)ᵐᵒᵖ := by
  intro htop
  apply hdf
  constructor
  intro x y hxy
  by_contra hyx
  have hc := FPFRegular.one_sub_mul_idem hxy
  have hc0 : 1 - y * x ≠ 0 := fun h => hyx (sub_eq_zero.mp h).symm
  apply idem_ne_zero_toHullQuotient hι hc hc0
  have hq : toHullQuotient hι x * toHullQuotient hι y = 1 := by rw [← map_mul, hxy, map_one]
  rw [map_sub, map_one, map_mul, htop.mul_eq_one_symm hq, sub_self]

private theorem pInf_unop {S : Type u} [Ring S] {c : Sᵐᵒᵖ}
    (h : CuntzRegular.PInf c) : CuntzRegular.PInf c.unop := by
  obtain ⟨a, b, d, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₁₁, h₁₂, h₂₁, h₂₂⟩ := h
  exact ⟨d.unop, e.unop, a.unop, b.unop, congrArg unop h₆, congrArg unop h₅,
    congrArg unop h₈, congrArg unop h₇, congrArg unop h₂, congrArg unop h₁,
    congrArg unop h₄, congrArg unop h₃, congrArg unop h₁₁, congrArg unop h₂₁,
    congrArg unop h₁₂, congrArg unop h₂₂⟩

private theorem pInf_map {S T : Type u} [Ring S] [Ring T] (f : S →+* T) {e : S}
    (h : CuntzRegular.PInf e) : CuntzRegular.PInf (f e) := by
  obtain ⟨a, b, d, z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₁₁, h₁₂, h₂₁, h₂₂⟩ := h
  refine ⟨f a, f b, f d, f z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← map_mul, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₁₁, h₁₂, h₂₁, h₂₂, map_zero]

private theorem isDedekindFiniteMonoid (hfpf : P_79.right R) (hqc : P_109.left R) :
    IsDedekindFiniteMonoid R := by
  by_contra hdf
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  have hE := hι.injective_module
  have hreg : IsVonNeumannRegular
      (Module.End R E ⧸ QCNonIBN.singularIdeal R E)ᵐᵒᵖ := by
    intro x
    obtain ⟨y, hy⟩ := InjectiveEndQuotient.regular hE x.unop
    refine ⟨op y, unop_injective ?_⟩
    simpa only [unop_mul, unop_op, ← mul_assoc] using hy
  obtain ⟨q, hq, hqcent, hq0, hqpi⟩ := CuntzRegular.exists_central_pInf_of_not_dedekindFinite
    hreg (InjectiveEndQuotient.isCSRing_op hE) (not_df_hullQuotient hι hdf)
  have hq' : IsIdempotentElem q.unop := congrArg unop hq.eq
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective q.unop
  obtain ⟨p, hp, hpm'⟩ := InjectiveEndQuotient.lift_idempotent hE f (hf ▸ hq')
  have hpm := hpm'.trans hf
  have hpi : CuntzRegular.PInf p := by
    apply CuntzRegular.pInf_of_quotient_jacobson hp
    let e := Ideal.quotEquivOfEq (InjectiveEndQuotient.singular_eq_jacobson hE)
    have hqpi' := pInf_unop hqpi
    rw [← hpm] at hqpi'
    exact pInf_map e.toRingHom hqpi'
  obtain ⟨c, hc, ha, hcpi⟩ := exists_pInf_of_hull hqc hι hp hpi
  have hclass : toHullQuotient hι c = q := by
    apply unop_injective
    change Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) (extend hι c) = q.unop
    rw [← hpm]
    exact mk_eq_of_agree hι (fun x => by rw [extend_apply, ha])
  apply FPFOppositeCS.false_of_central_pInf hfpf ((p109_left_iff R).mp hqc).1
    (toHullQuotient hι) hc _ _ hcpi
  · rwa [hclass]
  · rwa [hclass]

end FPFQCHull

variable {R : Type u} [Ring R]

/-- Right FPF and left quasi-continuous rings are stably finite. -/
theorem T_101449_right : P_79.right R ∧ P_109.left R → P_42 R := by
  rintro ⟨hfpf, hqc⟩
  exact T_100652_left ⟨hqc, FPFQCHull.isDedekindFiniteMonoid hfpf hqc⟩

/-- Left FPF and right quasi-continuous rings are stably finite. -/
@[dart_ring_theorem]
theorem T_101449 : P_79.left R ∧ P_109.right R → P_42 R := by
  rintro ⟨hfpf, hqc⟩
  exact (P_42.symmetric_iff R).mpr (T_101449_right (R := Rᵐᵒᵖ)
    ⟨(RingProperty.left_iff_right_op R).mp hfpf, hqc⟩)

end DartLean
