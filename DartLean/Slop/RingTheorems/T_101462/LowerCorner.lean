module

public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.RingProperties.P_67.Meta

@[expose] public section

/-! # The square-free Peirce corner of a quasi-continuous ring -/

namespace DartLean.BezoutQCOre

open QuasiContIC

variable {S : Type*} [Ring S] {e : S} (he : IsIdempotentElem e)

private theorem mul_idempotent_eq (hzero : ∀ r : S, (1 - e) * r * e = 0) (r : S) :
    e * r * e = r * e := by
  exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hzero r)).symm

/-- Peirce projection onto `eSe` when `(1-e)Se` vanishes. -/
def lowerCornerHom (hzero : ∀ r : S, (1 - e) * r * e = 0) : S →+* he.Corner where
  toFun := Corner.proj he
  map_zero' := Corner.proj_zero he
  map_one' := Subtype.ext (by change e * 1 * e = e; rw [mul_one, he.eq])
  map_add' := Corner.proj_add he
  map_mul' r s := Subtype.ext (by
    change e * (r * s) * e = (e * r * e) * (e * s * e)
    rw [mul_idempotent_eq hzero (r * s), mul_idempotent_eq hzero r,
      mul_idempotent_eq hzero s, mul_assoc r s e, mul_assoc r e (s * e),
      ← mul_assoc e s e, mul_idempotent_eq hzero s])

@[simp] theorem lowerCornerHom_val (hzero : ∀ r : S, (1 - e) * r * e = 0) (r : S) :
    (lowerCornerHom he hzero r).val = r * e :=
  mul_idempotent_eq hzero r

theorem lowerCornerHom_surjective (hzero : ∀ r : S, (1 - e) * r * e = 0) :
    Function.Surjective (lowerCornerHom he hzero) :=
  fun x => ⟨x.val, Corner.proj_apply_val he x⟩

/-- The opposite of the square-free corner inherits the Bézout property by projection. -/
theorem lowerCorner_isBezout [IsBezout Sᵐᵒᵖ]
    (hzero : ∀ r : S, (1 - e) * r * e = 0) : IsBezout he.Cornerᵐᵒᵖ := by
  apply IsBezout.of_surjective (lowerCornerHom he hzero).op
  intro x
  obtain ⟨r, hr⟩ := lowerCornerHom_surjective he hzero x.unop
  exact ⟨MulOpposite.op r, MulOpposite.unop_injective hr⟩

local notation "D" => (Ideal.span (Set.singleton e) : Ideal S)

/-- The opposite corner of a square-free principal summand is directly finite. -/
theorem lowerCorner_isDedekindFinite (hsq : QCTypes.SqFree D) :
    IsDedekindFiniteMonoid he.Cornerᵐᵒᵖ := by
  refine (MulEquivClass.isDedekindFiniteMonoid_iff (Corner.equivEndOp he).op).mpr ?_
  let hDF : IsDedekindFiniteMonoid (Module.End S D) := by
    constructor
    intro a b hab
    have hleft : Function.LeftInverse a b := fun x => DFunLike.congr_fun hab x
    have hproj : ∀ x : b.range, b.rangeRestrict (a x) = x := by
      rintro ⟨_, y, rfl⟩
      exact Subtype.ext (congrArg b (hleft y))
    have hrange := QCTypes.modDF_sub hsq b.range
      ⟨_, LinearMap.isCompl_of_proj (f := b.rangeRestrict ∘ₗ a) hproj⟩
      ⟨LinearEquiv.ofInjective b hleft.injective⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp hrange x
    exact congrArg b (hleft y)
  exact MulOpposite.isDedekindFiniteMonoid_iff.mpr
    (MulOpposite.isDedekindFiniteMonoid_iff.mpr hDF)

/-- Quasi-continuity passes to the opposite of the lower corner, using the summand `Se`. -/
theorem lowerCorner_P109 (hzero : ∀ r : S, (1 - e) * r * e = 0) (hQC : IsQC S S) :
    P_109.right he.Cornerᵐᵒᵖ := by
  let p := lowerCornerHom he hzero
  let : RingHomSurjective p := ⟨lowerCornerHom_surjective he hzero⟩
  let F : D →ₛₗ[p] he.Corner :=
    { toFun := fun x => p x.val
      map_add' := fun _ _ => map_add p _ _
      map_smul' := fun _ _ => map_mul p _ _ }
  have hF (x : D) : (F x).val = x.val := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.property
    change (p x.val).val = x.val
    rw [lowerCornerHom_val, ← hr, mul_assoc, he.eq]
  have hbij : Function.Bijective F := by
    refine ⟨fun x y h => Subtype.ext (by simpa only [hF] using congrArg Subtype.val h), ?_⟩
    intro x
    refine ⟨⟨x.val, Ideal.mem_span_singleton'.mpr ⟨x.val, Corner.val_mul he x⟩⟩, ?_⟩
    exact Subtype.ext (hF _)
  let E := (Submodule.orderIsoMapComapOfBijective F hbij).symm
  have hD := QCTypes.isQC_sub hQC (IsIdempotentElem.isCompl_span_singleton_one_sub he)
  have hS (X : Submodule he.Corner he.Corner) : IsSummand X ↔ IsSummand (E X) := by
    constructor
    · rintro ⟨Y, hY⟩
      exact ⟨E Y, E.isCompl hY⟩
    · rintro ⟨Y, hY⟩
      exact ⟨E.symm Y, by simpa using E.symm.isCompl hY⟩
  have hc : P_109.left he.Corner := by
    constructor
    · intro X
      obtain ⟨Y, hY, hXY⟩ := hD.c1 (E X)
      let Z := E.symm Y
      have hZ : E Z = Y := E.apply_symm_apply Y
      refine ⟨Z, (hS Z).mpr (hZ.symm ▸ hY), E.le_iff_le.mp (hZ.symm ▸ hXY.le), ?_⟩
      intro K hK hK0 hbot
      exact hXY.2 (E K) (hZ ▸ E.monotone hK)
        (fun h => hK0 (E.injective (h.trans E.map_bot.symm)))
        (by rw [← E.map_inf, hbot, E.map_bot])
    · intro a b ha hb hab
      apply (hS _).mpr
      rw [E.map_sup]
      apply hD.c3 _ _
        ((hS _).mp ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub ha⟩)
        ((hS _).mp ⟨_, IsIdempotentElem.isCompl_span_singleton_one_sub hb⟩)
      rw [disjoint_iff, ← E.map_inf, hab, E.map_bot]
  exact P_109.well_defined (RingEquiv.opOp he.Corner) hc

end DartLean.BezoutQCOre
