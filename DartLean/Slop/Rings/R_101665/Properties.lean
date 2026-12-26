module

public import DartLean.Slop.Rings.R_101665.Def
public import DartLean.Slop.Rings.R_100919.Properties
public import DartLean.Slop.Rings.R_100919.AlmostAllProduct.MatrixNotCS
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.RingProperties.P_73.Meta
public import DartLean.Slop.RingProperties.P_79.Meta

@[expose] public section

/-! # `R_101665`: ring-property facts

`Λ = R_101665 prm = M₂(R)`, `R = R_100919 prm`.

* right nonsingular (`P_73.right`) and right FPF (`P_79.right`): both pass from `R` to matrix
  rings (`MP_2_P_73`, `MP_2_P_79`, via `RingProperty.right_matrix_of_MP_2`);
* not right CS (`¬ P_110.right`): with `a = t`, `b = c t` (`c ∉ im α`), `a T ∩ b T = 0`
  (`R_118.X_mul_ne_C_mul_X_mul`), and `R_100919.not_P_110_right_matrix` applies.

So `Λ` refutes the mirror of S. Page, *Regular FPF rings*, Pacific J. Math. **79** (1978),
Prop. 3 (right nonsingular and right FPF imply right CS). -/

namespace DartLean

open R_100919

universe u

variable (prm : R_101665.Param.{u})

/-- **R_101665 is right nonsingular** (`P_73`, right). -/
theorem P_73_right_R_101665 : P_73.right (R_101665 prm) :=
  RingProperty.right_matrix_of_MP_2 MP_2_P_73 (R := R_100919 prm) 2 (by norm_num)
    (P_73_right_R_100919 prm)

/-- **R_101665 is right FPF** (`P_79`, right). -/
theorem P_79_right_R_101665 : P_79.right (R_101665 prm) :=
  RingProperty.right_matrix_of_MP_2 MP_2_P_79 (R := R_100919 prm) 2 (by norm_num)
    (P_79_right_R_100919 prm)

/-- **R_101665 is not right CS** (`P_110`, right). -/
theorem not_P_110_right_R_101665 : ¬ P_110.right (R_101665 prm) := by
  obtain ⟨c, hc⟩ := R_118.Param.exists_notMem_range_alpha prm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, map_zero _⟩
  have hX : (R_118.X prm : R_118.Gen prm) ≠ 0 := OrePoly.X_ne_zero _
  have hinj := ι_injective prm
  refine not_P_110_right_matrix (T := Tsub prm) (a := ι prm (R_118.X prm))
    (b := ι prm (R_118.C prm c) * ι prm (R_118.X prm)) ⟨_, rfl⟩
    ((Tsub prm).mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩) (fun h => hX (hinj (by rw [h, map_zero]))) ?_
  rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ he
  have hg : g = 0 := by
    by_contra hg
    apply R_118.X_mul_ne_C_mul_X_mul prm hc (f := -f) hg
    apply hinj
    rw [map_mul, map_neg, map_mul, map_mul, mul_neg, neg_eq_iff_add_eq_zero, ← mul_assoc, he]
  subst hg
  rw [map_zero, mul_zero, add_zero] at he
  refine ⟨?_, map_zero _⟩
  rw [← map_mul] at he
  have hf : R_118.X prm * f = 0 := hinj (by rw [he, map_zero])
  rw [(mul_eq_zero.mp hf).resolve_left hX, map_zero]

end DartLean
