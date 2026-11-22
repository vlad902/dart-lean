module

public import DartLean.Slop.Rings.R_133.CoeffDerivation

@[expose] public section

namespace DartLean

universe u

namespace R_133

variable {prm : R_133.Param.{u}} {x : prm.X}

theorem op_hsame (x : prm.X) :
    (MulOpposite.op (gE prm x) : (R_133 prm)ᵐᵒᵖ) * MulOpposite.op (gS prm x) = 1 := by
  rw [← MulOpposite.op_mul, gS_mul_gE_self, MulOpposite.op_one]

theorem op_hdiff (x y : prm.X) (h : x ≠ y) :
    (MulOpposite.op (gE prm x) : (R_133 prm)ᵐᵒᵖ) * MulOpposite.op (gS prm y) = 0 := by
  rw [← MulOpposite.op_mul, gS_mul_gE_of_ne prm h.symm, MulOpposite.op_zero]

/-- The `K`-linear anti-endomorphism `x ↔ x*`. -/
noncomputable def sigma : R_133 prm →ₐ[prm.K] (R_133 prm)ᵐᵒᵖ :=
  lift (fun x => MulOpposite.op (gS prm x)) (fun x => MulOpposite.op (gE prm x))
    op_hsame op_hdiff

theorem adjoin_induction_top {p : R_133 prm → Prop}
    (hE : ∀ x, p (gE prm x)) (hS : ∀ x, p (gS prm x))
    (hc : ∀ c : prm.K, p (algebraMap prm.K (R_133 prm) c))
    (hadd : ∀ a b, p a → p b → p (a + b)) (hmul : ∀ a b, p a → p b → p (a * b))
    (r : R_133 prm) : p r := by
  have hmem : r ∈ Algebra.adjoin prm.K (Set.range (gE prm) ∪ Set.range (gS prm)) := by
    rw [adjoin_eq_top prm _ (fun x => Or.inl ⟨x, rfl⟩) (fun x => Or.inr ⟨x, rfl⟩)]
    trivial
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact hE y
      · exact hS y
  | algebraMap c => exact hc c
  | add x y _ _ hx hy => exact hadd _ _ hx hy
  | mul x y _ _ hx hy => exact hmul _ _ hx hy

theorem sigma_gE (x : prm.X) : sigma (gE prm x) = MulOpposite.op (gS prm x) :=
  lift_gE _ _ _ _ x

theorem sigma_gS (x : prm.X) : sigma (gS prm x) = MulOpposite.op (gE prm x) :=
  lift_gS _ _ _ _ x

theorem sigma_sigma (r : R_133 prm) : (sigma (sigma r).unop).unop = r := by
  refine adjoin_induction_top (p := fun r => (sigma (sigma r).unop).unop = r) ?_ ?_ ?_ ?_ ?_ r
  · intro x; rw [sigma_gE, MulOpposite.unop_op, sigma_gS, MulOpposite.unop_op]
  · intro x; rw [sigma_gS, MulOpposite.unop_op, sigma_gE, MulOpposite.unop_op]
  · intro c
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op, AlgHom.commutes,
      MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  · intro a b ha hb
    rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, ha, hb]
  · intro a b ha hb
    rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ha, hb]

theorem coeffDeriv_gE (d : RingDerivation prm.K) : coeffDeriv d (gE prm x) = 0 := by
  change (phi d (gE prm x)).snd = 0
  rw [phi, @lift_gE prm _ _ (fun x => TrivSqZeroExt.inl (gE prm x))
    (fun x => TrivSqZeroExt.inl (gS prm x)) inl_hsame inl_hdiff (algT prm d)]
  exact TrivSqZeroExt.snd_inl (R_133 prm) _

theorem coeffDeriv_gS (d : RingDerivation prm.K) : coeffDeriv d (gS prm x) = 0 := by
  change (phi d (gS prm x)).snd = 0
  rw [phi, @lift_gS prm _ _ (fun x => TrivSqZeroExt.inl (gE prm x))
    (fun x => TrivSqZeroExt.inl (gS prm x)) inl_hsame inl_hdiff (algT prm d)]
  exact TrivSqZeroExt.snd_inl (R_133 prm) _

/-- The involution commutes with the coefficientwise derivation. -/
theorem sigma_coeffDeriv (d : RingDerivation prm.K) (r : R_133 prm) :
    (sigma (coeffDeriv d r)).unop = coeffDeriv d (sigma r).unop := by
  refine adjoin_induction_top
    (p := fun r => (sigma (coeffDeriv d r)).unop = coeffDeriv d (sigma r).unop) ?_ ?_ ?_ ?_ ?_ r
  · intro x
    rw [coeffDeriv_gE, sigma_gE, MulOpposite.unop_op, coeffDeriv_gS, map_zero,
      MulOpposite.unop_zero]
  · intro x
    rw [coeffDeriv_gS, sigma_gS, MulOpposite.unop_op, coeffDeriv_gE, map_zero,
      MulOpposite.unop_zero]
  · intro c
    rw [coeffDeriv_algebraMap, AlgHom.commutes, MulOpposite.algebraMap_apply,
      MulOpposite.unop_op, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      coeffDeriv_algebraMap]
  · intro a b ha hb
    rw [RingDerivation.map_add, map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add,
      RingDerivation.map_add, ha, hb]
  · intro a b ha hb
    rw [RingDerivation.leibniz, map_add, MulOpposite.unop_add, map_mul, map_mul,
      MulOpposite.unop_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul,
      RingDerivation.leibniz, ha, hb]
    exact add_comm _ _

end R_133

end DartLean
