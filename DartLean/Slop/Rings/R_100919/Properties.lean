module

public import DartLean.Slop.Rings.R_100919.UniformSimple
public import DartLean.Slop.Rings.R_118.RightOreFailure
public import DartLean.Slop.Rings.R_100919.AlmostAllProduct.FPF
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingTheorems.T_42
public import DartLean.Slop.RingTheorems.T_43

@[expose] public section

/-! # `R_100919`: ring-property facts

`R = R_100919 prm = {x ∈ ∏_ℕ D : xₙ ∈ T a.a.}`, `T = K[t; α, δ]` Cohn's simple left PID.

* reduced (`P_10`), hence nonsingular on both sides (`P_73`, `T_43`) and semiprime (`P_11`,
  `T_42`): it is a subring of a product of division rings;
* right FPF (`P_79.right`): `R_100919.P_79_right_ring`, from common left denominators
  in `D` (`exists_common_left_denom`) and uniform simplicity of `T`
  (`uniformlySimple_Tsub`);
* not right Ore (`¬ P_94.right`): the constant sequences `(t)` and `(c t)`, `c ∉ im α`, have no
  common right multiple with a regular cofactor, since `t T ∩ c t T = 0`
  (`R_118.X_mul_ne_C_mul_X_mul`). -/

namespace DartLean

open R_100919

universe u

variable (prm : R_100919.Param.{u})

/-- **R_100919 is reduced** (`P_10`). -/
theorem P_10_R_100919 : P_10 (R_100919 prm) :=
  inferInstanceAs (IsReduced (R_100919.ring (Tsub prm)))

/-- **R_100919 is left nonsingular** (`P_73`, left). -/
theorem P_73_left_R_100919 : P_73.left (R_100919 prm) := (T_43 (P_10_R_100919 prm)).1

/-- **R_100919 is right nonsingular** (`P_73`, right). -/
theorem P_73_right_R_100919 : P_73.right (R_100919 prm) := (T_43 (P_10_R_100919 prm)).2

/-- **R_100919 is semiprime** (`P_11`). -/
theorem P_11_R_100919 : P_11 (R_100919 prm) := (T_42.mp (P_10_R_100919 prm)).2

/-- **R_100919 is right FPF** (`P_79`, right). -/
theorem P_79_right_R_100919 : P_79.right (R_100919 prm) := by
  refine R_100919.P_79_right_ring (T := Tsub prm) (fun m q => ?_)
    (uniformlySimple_Tsub prm)
  classical
  obtain ⟨d, hd0, hd⟩ := exists_common_left_denom prm (Finset.univ.image q)
  exact ⟨ι prm d, fun h => hd0 (ι_injective prm (by rw [h, map_zero])),
    fun i => hd _ (Finset.mem_image_of_mem q (Finset.mem_univ i))⟩

/-- **R_100919 is not right Ore** (`P_94`, right): it has no classical right quotient ring. -/
theorem not_P_94_right_R_100919 : ¬ P_94.right (R_100919 prm) := by
  obtain ⟨c, hc⟩ := R_118.Param.exists_notMem_range_alpha prm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, map_zero _⟩
  have hX : (R_118.X prm : R_118.Gen prm) ≠ 0 := OrePoly.X_ne_zero _
  have hC : (R_118.C prm c : R_118.Gen prm) ≠ 0 := OrePoly.C_ne_zero _ hc0
  have hinj := ι_injective prm
  refine R_100919.not_oreSet_op (T := Tsub prm) (t := ι prm (R_118.X prm))
    (c := ι prm (R_118.C prm c)) ⟨_, rfl⟩ ⟨_, rfl⟩
    (fun h => hX (hinj (by rw [h, map_zero])))
    (fun h => mul_ne_zero hC hX (hinj (by rw [map_mul, h, map_zero]))) ?_
  rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ hg he
  have hg0 : g ≠ 0 := fun h => hg (by rw [h, map_zero])
  apply R_118.X_mul_ne_C_mul_X_mul prm hc (f := f) hg0
  apply hinj
  rw [map_mul, map_mul, map_mul, he, mul_assoc]

end DartLean
