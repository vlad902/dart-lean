module

public import DartLean.Slop.RingProperties.P_108.Def
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! # FI-injectivity and annihilators of principal-ideal intersections -/

namespace DartLean.FIAnnihilator

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- In a right FI-injective ring, if
`x` kills `aR ∩ bR` on the left then `x = (x - c) + c` with `(x - c) a = 0` and `c b = 0`. This is Camillo–Nicholson–Yousif,
*Ikeda–Nakayama rings*, Proposition 1 for two principal right ideals. -/
theorem exists_split_of_P_108_right (hFI : P_108.right R) (x a b : R)
    (h : ∀ r s : R, a * r = b * s → x * (a * r) = 0) :
    ∃ c : R, (x - c) * a = 0 ∧ c * b = 0 := by
  let g : (Rᵐᵒᵖ × Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    LinearMap.coprod (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op a))
      (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op b))
  let k : (Rᵐᵒᵖ × Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op (x * a))).comp (LinearMap.fst _ _ _)
  have hg : ∀ v, g v = op (a * v.1.unop + b * v.2.unop) := by
    rintro ⟨r, s⟩
    simp [g, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hk : ∀ v, k v = op (x * (a * v.1.unop)) := by
    rintro ⟨r, s⟩
    simp [k, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc]
  have hker : LinearMap.ker g ≤ LinearMap.ker k := by
    intro v hv
    rw [LinearMap.mem_ker, hg] at hv
    rw [LinearMap.mem_ker, hk]
    have hv' : a * v.1.unop + b * v.2.unop = 0 := by simpa using congrArg unop hv
    have := h v.1.unop (-v.2.unop) (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hv')
    simp [this]
  let f : LinearMap.range g →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    (LinearMap.ker g).liftQ k hker ∘ₗ g.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ v, f ⟨g v, LinearMap.mem_range_self g v⟩ = k v := by
    intro v
    have : g.quotKerEquivRange.symm ⟨g v, LinearMap.mem_range_self g v⟩ =
        Submodule.Quotient.mk v :=
      g.quotKerEquivRange.symm_apply_eq.mpr (by ext; simp)
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, this,
      Submodule.liftQ_apply]
  have hfg : (LinearMap.range f).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map f
  obtain ⟨φ, hφ⟩ := hFI (LinearMap.range g) f hfg
  have hφ1 : ∀ y : Rᵐᵒᵖ, φ y = y * φ 1 := by
    intro y
    rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  refine ⟨(φ 1).unop, ?_, ?_⟩
  · have h1 := hφ (g (1, 0)) (LinearMap.mem_range_self g _)
    rw [hf, hφ1, hg, hk] at h1
    have h2 := congrArg unop h1
    simp only [unop_one, unop_zero, mul_one, mul_zero, add_zero, unop_mul, unop_op] at h2
    rw [sub_mul, h2, sub_self]
  · have h1 := hφ (g (0, 1)) (LinearMap.mem_range_self g _)
    rw [hf, hφ1, hg, hk] at h1
    have h2 := congrArg unop h1
    simpa using h2

end DartLean.FIAnnihilator
