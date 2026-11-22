module

public import DartLean.Slop.MonoidAlgebra.QuantumTorus
public import DartLean.Slop.Framework.StarRingOfAntiHom

@[expose] public section

namespace DartLean

/-! # Anti-involutions of a skew group ring over a commutative group

Let `G` be a commutative group acting on a ring `A`, and `σ` an anti-endomorphism of `A`
(`σ : A →+* Aᵐᵒᵖ`) with `σ (g • a) = g⁻¹ • σ a`.  Then `a·g ↦ g·σ(a) = (g • σ a)·g` is an
anti-endomorphism of `A ∗ G` (`SkewGroupAnti.anti`), involutive when `σ` is
(`SkewGroupAnti.antiHomSq_anti`). -/

namespace SkewGroupAnti

open SkewMonoidAlgebra MulOpposite

variable {A G : Type*} [Ring A] [CommGroup G] [MulSemiringAction G A]

/-- `g ↦ g`, into the opposite ring (a monoid hom because `G` is commutative). -/
noncomputable def gHom : G →* (SkewMonoidAlgebra A G)ᵐᵒᵖ where
  toFun g := op (single g 1)
  map_one' := by rw [single_one_one, op_one]
  map_mul' a b := by
    apply unop_injective
    simp only [unop_op, unop_mul, single_mul_single, smul_one, mul_one, mul_comm b a]

variable (σ : A →+* Aᵐᵒᵖ)

/-- **The anti-endomorphism `a·g ↦ g·σ(a)` of `A ∗ G`.** -/
noncomputable def anti (hσ : ∀ (g : G) (a : A), (σ (g • a)).unop = g⁻¹ • (σ a).unop) :
    SkewMonoidAlgebra A G →+* (SkewMonoidAlgebra A G)ᵐᵒᵖ :=
  liftNCRingHom ((RingHom.op SkewGroup.constHom).comp σ) gHom (by
    intro a g
    apply unop_injective
    simp only [RingHom.comp_apply, unop_mul, RingHom.op_apply_apply, SkewGroup.constHom_apply,
      gHom, MonoidHom.coe_mk, OneHom.coe_mk, unop_op, single_mul_single, one_mul, mul_one,
      smul_one, hσ, smul_inv_smul])

variable {σ}

theorem anti_single (hσ : ∀ (g : G) (a : A), (σ (g • a)).unop = g⁻¹ • (σ a).unop)
    (g : G) (a : A) : anti σ hσ (single g a) = op (single g (g • (σ a).unop)) := by
  rw [anti]
  apply unop_injective
  simp [liftNCRingHom, gHom, single_mul_single]

/-- `anti` is involutive when `σ` is. -/
theorem antiHomSq_anti (hσ : ∀ (g : G) (a : A), (σ (g • a)).unop = g⁻¹ • (σ a).unop)
    (hinv : ∀ a, (σ (σ a).unop).unop = a) : antiHomSq (anti σ hσ) = RingHom.id _ := by
  refine RingHom.ext fun s => ?_
  induction s using SkewMonoidAlgebra.induction_on' with
  | single g a =>
    rw [antiHomSq_apply, anti_single, unop_op, anti_single, unop_op, hσ, smul_inv_smul, hinv,
      RingHom.id_apply]
  | add f f' hf hf' => rw [map_add, hf, hf', map_add]

/-- The `StarRing` structure of `anti`. -/
@[reducible] noncomputable def starRing (hσ : ∀ (g : G) (a : A), (σ (g • a)).unop = g⁻¹ • (σ a).unop)
    (hinv : ∀ a, (σ (σ a).unop).unop = a) : StarRing (SkewMonoidAlgebra A G) :=
  starRingOfAntiHom (anti σ hσ) (antiHomSq_anti hσ hinv)

end SkewGroupAnti

end DartLean
