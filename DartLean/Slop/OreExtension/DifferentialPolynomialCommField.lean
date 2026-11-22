module

public import DartLean.Slop.OreExtension.DifferentialPolynomialOre
public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree
public import DartLean.Slop.Framework.StarRingOfAntiHom
public import Mathlib.Data.Finsupp.Encodable
public import DartLean.Slop.OreExtension.DiffPolyLift
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.OreExtension.OrePolyDivision

@[expose] public section

namespace DartLean

universe u

namespace DiffPoly

/-! # Generic facts about `k[x; d]` for a commutative coefficient ring / a field

These are the arguments of `Rings/R_108/Properties.lean` and `P_65.lean`, which only use that `k` is
commutative (resp. a field). -/

section CommRing

variable {k : Type u} [CommRing k] (d : RingDerivation k)

/-- The constants `k → Rᵐᵒᵖ`. -/
noncomputable def invCop : k →+* (DiffPoly d)ᵐᵒᵖ :=
  (DiffPoly.C d).toOpposite fun a b => by
    change DiffPoly.C d a * DiffPoly.C d b = DiffPoly.C d b * DiffPoly.C d a
    rw [← map_mul, ← map_mul, mul_comm]

theorem invHY (a : k) : MulOpposite.op (-DiffPoly.X d) * invCop d a
    = invCop d a * MulOpposite.op (-DiffPoly.X d) + invCop d (d a) := by
  apply MulOpposite.unop_injective
  change DiffPoly.C d a * (-DiffPoly.X d)
    = -DiffPoly.X d * DiffPoly.C d a + DiffPoly.C d (d a)
  rw [neg_mul, DiffPoly.X_mul_C, mul_neg]
  abel

/-- The anti-endomorphism `a ↦ a`, `x ↦ −x`. -/
noncomputable def invφ : DiffPoly d →+* (DiffPoly d)ᵐᵒᵖ :=
  DiffPoly.lift (invCop d) (MulOpposite.op (-DiffPoly.X d)) (invHY d)

theorem invφ_C (a : k) : invφ d (DiffPoly.C d a) = MulOpposite.op (DiffPoly.C d a) :=
  DiffPoly.lift_C (invHY d) a

theorem invφ_X : invφ d (DiffPoly.X d) = MulOpposite.op (-DiffPoly.X d) :=
  DiffPoly.lift_X (invHY d)

theorem antiHomSq_invφ : antiHomSq (invφ d) = RingHom.id (DiffPoly d) := by
  refine DiffPoly.ringHom_ext (fun a => ?_) ?_
  · rw [antiHomSq_apply, invφ_C, MulOpposite.unop_op, invφ_C]; rfl
  · rw [antiHomSq_apply, invφ_X, MulOpposite.unop_op, map_neg, invφ_X, MulOpposite.unop_neg,
      MulOpposite.unop_op, neg_neg]; rfl

/-- `k[x; d]` is involutive for commutative `k` (`PROP_000163`). -/
theorem P_163 : DartLean.P_163 (DiffPoly d) :=
  ⟨starRingOfAntiHom (invφ d) (antiHomSq_invφ d)⟩

end CommRing

section Field

variable {k : Type u} [Field k] (d : RingDerivation k)

theorem P_65_left : DartLean.P_65.left (DiffPoly d) := by
  have : IsPrincipalIdealRing (OrePoly d.toOreDerivation) := OrePoly.isPrincipalIdealRing _
  exact ⟨DiffPoly.isDomain, IsPrincipalIdealRing.of_surjective
    (DiffPoly.equivOrePoly d).symm.toRingHom (DiffPoly.equivOrePoly d).symm.surjective⟩

theorem P_65_right : DartLean.P_65.right (DiffPoly d) := by
  have : IsPrincipalIdealRing (OrePoly d.toOreDerivation)ᵐᵒᵖ :=
    OrePoly.isPrincipalIdealRing_op_of_surjective _ (RingHom.id k).surjective
  have : IsDomain (DiffPoly d) := DiffPoly.isDomain
  exact ⟨inferInstanceAs (IsDomain (DiffPoly d)ᵐᵒᵖ), IsPrincipalIdealRing.of_surjective
      (RingEquiv.op (DiffPoly.equivOrePoly d).symm).toRingHom
      (RingEquiv.op (DiffPoly.equivOrePoly d).symm).surjective⟩

end Field

section Star

variable {k : Type u} [Ring k] (d : RingDerivation k) (σ : k →+* kᵐᵒᵖ)
  (hσσ : antiHomSq σ = RingHom.id k) (hσd : ∀ a, (σ (d a)).unop = d (σ a).unop)

/-- The constants `k → Rᵐᵒᵖ` through an anti-endomorphism `σ` of `k`. -/
noncomputable def starCop : k →+* (DiffPoly d)ᵐᵒᵖ := (RingHom.op (DiffPoly.C d)).comp σ

include hσd in
theorem starHY (a : k) : MulOpposite.op (-DiffPoly.X d) * starCop d σ a
    = starCop d σ a * MulOpposite.op (-DiffPoly.X d) + starCop d σ (d a) := by
  apply MulOpposite.unop_injective
  change DiffPoly.C d (σ a).unop * (-DiffPoly.X d)
    = -DiffPoly.X d * DiffPoly.C d (σ a).unop + DiffPoly.C d (σ (d a)).unop
  rw [hσd, neg_mul, DiffPoly.X_mul_C, mul_neg]
  abel

include hσd in
/-- The anti-endomorphism `a ↦ σ a`, `x ↦ −x` of `k[x; d]`. -/
noncomputable def starφ : DiffPoly d →+* (DiffPoly d)ᵐᵒᵖ :=
  DiffPoly.lift (starCop d σ) (MulOpposite.op (-DiffPoly.X d)) (starHY d σ hσd)

include hσd in
theorem starφ_C (a : k) : starφ d σ hσd (DiffPoly.C d a) = MulOpposite.op (DiffPoly.C d (σ a).unop) :=
  DiffPoly.lift_C (starHY d σ hσd) a

include hσd in
theorem starφ_X : starφ d σ hσd (DiffPoly.X d) = MulOpposite.op (-DiffPoly.X d) :=
  DiffPoly.lift_X (starHY d σ hσd)

include hσσ in
theorem antiHomSq_starφ : antiHomSq (starφ d σ hσd) = RingHom.id (DiffPoly d) := by
  refine DiffPoly.ringHom_ext (fun a => ?_) ?_
  · rw [antiHomSq_apply, starφ_C, MulOpposite.unop_op, starφ_C, MulOpposite.unop_op]
    have := antiHomSq_apply σ a
    rw [hσσ] at this
    change _ = DiffPoly.C d a
    rw [← this]
    rfl
  · rw [antiHomSq_apply, starφ_X, MulOpposite.unop_op, map_neg, starφ_X, MulOpposite.unop_neg,
      MulOpposite.unop_op, neg_neg]; rfl

include hσσ hσd in
/-- `k[x; d]` is involutive when `k` has an involution commuting with `d`. -/
theorem P_163_of_anti : DartLean.P_163 (DiffPoly d) :=
  ⟨starRingOfAntiHom (starφ d σ hσd) (antiHomSq_starφ d σ hσσ hσd)⟩

end Star

theorem countable {k : Type u} [Ring k] [Countable k] (d : RingDerivation k) :
    Countable (DiffPoly d) := inferInstanceAs (Countable (ℕ →₀ k))

end DiffPoly

end DartLean
