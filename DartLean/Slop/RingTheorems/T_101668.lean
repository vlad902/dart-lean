module

public import DartLean.Slop.ChainConditions.ReducedRank
public import DartLean.Slop.Distributive.OreDomainDistributive
public import DartLean.Slop.Injectivity.VRingNoetherian
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_233
public import DartLean.Slop.RingTheorems.T_100522

@[expose] public section

/-! # Noetherian symmetry for semihereditary V rings of finite uniform dimension

Evaluate maps from each finitely generated left ideal containing a fixed regular element at
that element. Their values form a right ideal of the ring. Equality of value ideals extends
the maps of a finite dual basis, giving a retraction between the left ideals. The kernel
vanishes because a regular left multiplier pushes every element into the fixed principal
ideal. Thus right Noetherianity gives DCC on the finitely generated submodules of the
principal quotient. Each nonzero finitely generated submodule contains a simple one,
which splits by the V hypothesis; well-founded induction gives a Noetherian quotient.

For the converse, a left Noetherian ring already has finite left uniform dimension.

Faith, *When are proper cyclics injective* (1973), Proposition 21, treats the domain
case under a restricted minimum condition. Kosler, *On hereditary rings and Noetherian
V-rings* (1982), §4, treats symmetry under a restricted minimum condition. The implication
here derives the needed quotient chain condition from the four ring properties.
-/

namespace DartLean
namespace VNoetherianSymmetry

universe u

open MulOpposite
open scoped nonZeroDivisors

variable {R : Type u} [Ring R]

private def values {a : R} (I : Ideal R) (ha : a ∈ I) : Ideal Rᵐᵒᵖ where
  carrier := {x | ∃ f : I →ₗ[R] R, f ⟨a, ha⟩ = x.unop}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro x y ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, by simp only [LinearMap.add_apply, unop_add, hf, hg]⟩
  smul_mem' := by
    rintro x y ⟨f, hf⟩
    exact ⟨(LinearMap.mulRight R x.unop).comp f, by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, hf, smul_eq_mul, unop_mul]⟩

private theorem values_anti {I J : Ideal R} {a : R} (ha : a ∈ I) (hIJ : I ≤ J) :
    values J (hIJ ha) ≤ values I ha := by
  rintro x ⟨f, hf⟩
  exact ⟨f.comp (Submodule.inclusion hIJ), hf⟩

private theorem eq_of_values_le {I J : Ideal R} {a : R}
    (hreg : EssentialContainsRegular R)
    (ha : a ∈ I) (haess : IsEssential (Ideal.span {a}))
    (hIJ : I ≤ J) (hfg : I.FG) [Module.Projective R I]
    (hv : values I ha ≤ values J (hIJ ha)) : I = J := by
  classical
  obtain ⟨n, v, hvspan⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  subst I
  obtain ⟨f, hf⟩ := OreDomainDistributive.exists_dual_basis v
  have hext (i : Fin n) : ∃ g : J →ₗ[R] R, g ⟨a, hIJ ha⟩ = f i ⟨a, ha⟩ :=
    hv (show op (f i ⟨a, ha⟩) ∈ values _ ha from ⟨f i, rfl⟩)
  choose g hg using hext
  let e (i : Fin n) : Ideal.span (Set.range v) := ⟨v i, Ideal.subset_span ⟨i, rfl⟩⟩
  let p : J →ₗ[R] Ideal.span (Set.range v) := ∑ i, (g i).smulRight (e i)
  have hp (x : J) : (p x : R) = ∑ i, g i x * v i := by
    simp [p, e, LinearMap.sum_apply, LinearMap.smulRight_apply, smul_eq_mul]
  have hpa : ((p ⟨a, hIJ ha⟩ : Ideal.span (Set.range v)) : R) = a := by
    rw [hp]
    simp_rw [hg]
    exact (hf ⟨a, ha⟩).symm
  have hfix (x : J) (hx : (x : R) ∈ Ideal.span {a}) : (p x : R) = x := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
    have heq : x = c • (⟨a, hIJ ha⟩ : J) := Subtype.ext hc.symm
    rw [heq, map_smul]
    exact congrArg (c * ·) hpa
  refine le_antisymm hIJ ?_
  intro x hx
  let y : J := ⟨x, hx⟩
  obtain ⟨c, hc, hcx⟩ := exists_mem_nonZeroDivisors_smul_mem hreg
    (isEssentialIn_top_iff.mpr haess) (Submodule.mem_top (x := x))
  have hcancel : c * (p y : R) = c * x := by
    simpa only [map_smul, Submodule.coe_smul, smul_eq_mul] using hfix (c • y) hcx
  have hy : (p y : R) = x := (isLeftRegular_iff_mem_nonZeroDivisorsLeft.mpr hc.1) hcancel
  rw [← hy]
  exact (p y).property

private theorem leftNoetherian (hV : P_75.left R) (hSH : P_71.left R)
    (hD : P_85.left R) (hN : P_64.right R) : P_64.left R := by
  classical
  have hn : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ := hN
  have hreg := essentialContainsRegular_of_goldie
    (Goldie.semiprime_of_jacobson_eq_bot (T_233Aux.T_233_jacobson_eq_bot_of_vRing hV))
    (isLeftNonsingular_of_semihereditary hSH) hD
  have fgEssential (J : Ideal R) (hJ : IsEssential J) : J.FG := by
    obtain ⟨a, ha, haReg⟩ := hreg _ hJ
    let A : Ideal R := Ideal.span {a}
    have hAess : IsEssential A := IsEssential.mono (by
      rintro x ⟨y, rfl⟩
      exact Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩)
      (Goldie.isEssential_range_mulRight hD haReg.2)
    have hAfg : A.FG := Submodule.fg_span_singleton a
    have hf (X : {X : Submodule R (R ⧸ A) // X.FG}) : (X.val.comap A.mkQ).FG := by
      apply Submodule.fg_of_fg_map_of_fg_inf_ker A.mkQ
      · rw [Submodule.map_comap_eq_of_surjective A.mkQ_surjective]; exact X.property
      · rwa [Submodule.ker_mkQ, inf_eq_right.mpr (A.le_comap_mkQ X.val)]
    let f (X : {X : Submodule R (R ⧸ A) // X.FG}) :=
      values (X.val.comap A.mkQ) (A.le_comap_mkQ X.val (Ideal.mem_span_singleton_self a))
    have hw : WellFoundedLT {X : Submodule R (R ⧸ A) // X.FG} := by
      refine Subrelation.wf ?_ (InvImage.wf f wellFounded_gt)
      intro X Y hXY
      have hle : X.val.comap A.mkQ ≤ Y.val.comap A.mkQ := Submodule.comap_mono hXY.le
      have hle' : f Y ≤ f X := values_anti _ hle
      refine lt_of_le_of_ne hle' ?_
      intro heq
      have : Module.Projective R (X.val.comap A.mkQ) := hSH _ (hf X)
      have he := eq_of_values_le hreg _ hAess hle (hf X) heq.ge
      exact hXY.ne (Subtype.ext (Submodule.comap_injective_of_surjective A.mkQ_surjective he))
    have : Module.Finite R (R ⧸ A) := Module.Finite.of_surjective A.mkQ A.mkQ_surjective
    have : IsNoetherian R (R ⧸ A) := VRingNoetherian.noetherian_of_wellFounded_fg hV hw
    exact Submodule.fg_of_fg_map_of_fg_inf_ker A.mkQ (IsNoetherian.noetherian _)
      (by rwa [Submodule.ker_mkQ, inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)])
  exact VRingNoetherian.noetherianRing_of_fg_essential fgEssential

end VNoetherianSymmetry

variable {R : Type u} [Ring R]

/-- For a left V, left semihereditary, right Noetherian ring, finite left uniform dimension
is equivalent to left Noetherianity. -/
@[dart_ring_theorem]
theorem T_101668 :
    (P_75.left R ∧ P_71.left R ∧ P_64.right R ∧ P_85.left R) ↔
      (P_75.left R ∧ P_71.left R ∧ P_64.right R ∧ P_64.left R) :=
  ⟨fun ⟨hV, hSH, hN, hD⟩ => ⟨hV, hSH, hN, VNoetherianSymmetry.leftNoetherian hV hSH hD hN⟩,
   fun ⟨hV, hSH, hN, hL⟩ => ⟨hV, hSH, hN, (T_10 hL).1⟩⟩

/-- The opposite-ring form of `T_101668`. -/
theorem T_101668_mirror :
    (P_75.right R ∧ P_71.right R ∧ P_64.left R ∧ P_85.right R) ↔
      (P_75.right R ∧ P_71.right R ∧ P_64.left R ∧ P_64.right R) :=
  ⟨fun ⟨hV, hSH, hL, hD⟩ =>
      ⟨hV, hSH, hL, VNoetherianSymmetry.leftNoetherian (R := Rᵐᵒᵖ) hV hSH hD
        ((RingProperty.left_iff_right_op R).mp hL)⟩,
   fun ⟨hV, hSH, hL, hN⟩ => ⟨hV, hSH, hL, (T_10 (R := Rᵐᵒᵖ) hN).1⟩⟩

end DartLean
