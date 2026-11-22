module

public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.Framework.StarRingOfAntiHom
public import DartLean.Slop.Rings.R_59.Def
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

namespace DartLean

/-! # `RING_000059` (Malcev's domain) is involutive

Reversing words and swapping `a ↔ x`, `b ↔ y`, `c ↔ u`, `d ↔ v` permutes Malcev's relations:
`ax = by` is fixed, while `cx = dy` and `au = bv` are exchanged.  So it is an involutive
anti-automorphism of `M`, extended `ℚ`-linearly. -/

namespace R_59.Inv

open MonoidAlgebra

/-- The letter swap `a ↔ x`, `b ↔ y`, `c ↔ u`, `d ↔ v` (`i ↦ i + 4`). -/
def swap (i : Fin 8) : Fin 8 := i + 4

theorem swap_swap (i : Fin 8) : swap (swap i) = i := by
  revert i
  decide

theorem rel (a b : FreeMonoid (Fin 8)) (h : Rel59 a b) :
    FreeMonoid.lift (fun i => MulOpposite.op (m59 (swap i))) a =
      FreeMonoid.lift (fun i => MulOpposite.op (m59 (swap i))) b := by
  cases h <;> simp only [g59, map_mul, FreeMonoid.lift_eval_of]
  · change MulOpposite.op (m59 4) * MulOpposite.op (m59 0) =
      MulOpposite.op (m59 5) * MulOpposite.op (m59 1)
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, m59_ax_by]
  · change MulOpposite.op (m59 6) * MulOpposite.op (m59 0) =
      MulOpposite.op (m59 7) * MulOpposite.op (m59 1)
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, m59_au_bv]
  · change MulOpposite.op (m59 4) * MulOpposite.op (m59 2) =
      MulOpposite.op (m59 5) * MulOpposite.op (m59 3)
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, m59_cx_dy]

/-- The anti-automorphism of `M_59`. -/
def τ : M_59 →* M_59ᵐᵒᵖ :=
  PresentedMonoid.lift (fun i => MulOpposite.op (m59 (swap i))) rel

theorem τ_m59 (i : Fin 8) : τ (m59 i) = MulOpposite.op (m59 (swap i)) := rfl

theorem τ_τ (m : M_59) : (τ (τ m).unop).unop = m := by
  let h : M_59 →* M_59 := (MulEquiv.opOp M_59).symm.toMonoidHom.comp (τ.op.comp τ)
  have hh : h = MonoidHom.id M_59 := by
    refine PresentedMonoid.ext Rel59 fun i => ?_
    change (τ (τ (m59 i)).unop).unop = m59 i
    rw [τ_m59, MulOpposite.unop_op, τ_m59, MulOpposite.unop_op, swap_swap]
  exact DFunLike.congr_fun hh m

/-- `m ↦ op (τ m)` inside the opposite monoid algebra. -/
noncomputable def τR : M_59 →* (MonoidAlgebra ℚ M_59)ᵐᵒᵖ where
  toFun m := MulOpposite.op (single (τ m).unop 1)
  map_one' := by simp; rfl
  map_mul' m n := by
    rw [← MulOpposite.op_mul, single_mul_single, one_mul, map_mul, MulOpposite.unop_mul]

/-- The anti-endomorphism of `R_59`. -/
noncomputable def φ : R_59 →+* R_59ᵐᵒᵖ :=
  (MonoidAlgebra.lift ℚ (MonoidAlgebra ℚ M_59)ᵐᵒᵖ M_59 τR).toRingHom

theorem φ_single (m : M_59) (c : ℚ) :
    φ (single m c : MonoidAlgebra ℚ M_59) = MulOpposite.op (single (τ m).unop c) := by
  change MonoidAlgebra.lift ℚ (MonoidAlgebra ℚ M_59)ᵐᵒᵖ M_59 τR (single m c) = _
  rw [MonoidAlgebra.lift_single]
  change c • MulOpposite.op (single (τ m).unop 1) = _
  rw [← MulOpposite.op_smul, smul_single, smul_eq_mul, mul_one]

theorem antiHomSq_φ : antiHomSq φ = RingHom.id R_59 := by
  have key : ∀ (m : M_59) (c : ℚ),
      antiHomSq φ (single m c : MonoidAlgebra ℚ M_59) = single m c := by
    intro m c
    rw [antiHomSq_apply, φ_single, MulOpposite.unop_op, φ_single, MulOpposite.unop_op, τ_τ]
  exact MonoidAlgebra.ringHom_ext (fun r => key 1 r) (fun m => key m 1)

/-- The involution of `R_59`. -/
@[instance_reducible]
noncomputable def starRing : StarRing R_59 := starRingOfAntiHom φ antiHomSq_φ

end R_59.Inv

/-- **`RING_000059` is involutive** (`PROP_000163`). -/
@[dart_ring_property]
theorem P_163_R_59 : P_163 R_59 := ⟨R_59.Inv.starRing⟩

end DartLean
