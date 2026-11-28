module

public import DartLean.Slop.FPF.RadicalFirstLayer

@[expose] public section

namespace DartLean.FPFDeepRadicalWidth

open FPFRadicalFirstLayer FPFRadicalWidth

variable {R : Type*} [Ring R]

local notation "J" => Ring.jacobson R

/-- The intersection of all positive powers of the Jacobson radical. -/
def deepRadical (R : Type*) [Ring R] : Ideal R :=
  ⨅ k : ℕ, (Ring.jacobson R) ^ (k + 1)

theorem mem_deepRadical {a : R} : a ∈ deepRadical R ↔ ∀ k : ℕ, a ∈ J ^ (k + 1) :=
  Submodule.mem_iInf _

instance : (deepRadical R).IsTwoSided where
  mul_mem_of_left b ha :=
    mem_deepRadical.mpr fun k => (J ^ (k + 1)).mul_mem_right b (mem_deepRadical.mp ha k)

/-- The deep radical of a matrix ring is contained in the matrix extension
of the deep radical of the base ring. -/
theorem deepRadical_matrix_le (n : ℕ) :
    deepRadical (Matrix (Fin n) (Fin n) R) ≤ (deepRadical R).matrix (Fin n) := by
  intro A hA
  rw [Ideal.mem_matrix]
  intro i j
  apply mem_deepRadical.mpr
  intro k
  have hk := mem_deepRadical.mp hA k
  rw [ring_jacobson_matrix] at hk
  have hm := matrix_ideal_pow_le J (k + 1) hk
  rw [Ideal.mem_matrix] at hm
  exact hm i j

/-- For left FPF with regular Jacobson quotient, finite left uniform dimension both
in the first layer and in the deep radical implies stable finiteness. -/
theorem isStablyFiniteRing_of_left (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.left R) (hfirst : FiniteFirstLayerWidth R)
    (hdeep : HasFiniteUniformDimension R (deepRadical R)) : IsStablyFiniteRing R := by
  apply isStablyFiniteRing_of_matrix_annihilation hreg hfpf
  intro n x y hxy j hj
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have : ((deepRadical R).matrix (Fin (n + 1))).IsTwoSided := ⟨fun B hA => by
      rw [Ideal.mem_matrix] at hA ⊢
      intro i j
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => (deepRadical R).mul_mem_right (B k j) (hA i k)⟩
    apply mul_defect_eq_zero_of_mem (finiteUniformDimension_matrix_ideal hdeep (n + 1)) hxy
    apply deepRadical_matrix_le
    exact mem_deepRadical.mpr fun k =>
      mul_mem_radical_pow_of_first_layer (FPFRegular.one_sub_mul_idem hxy)
        (fun a ha => matrix_mul_defect_mem_radical_sq hfirst 0 hxy ha) hj (k + 1)

/-- The right-FPF form, with both width hypotheses measured on right modules. -/
theorem isStablyFiniteRing_of_right (hreg : IsVonNeumannRegular (R ⧸ J))
    (hfpf : P_79.right R) (hfirst : FiniteFirstLayerWidth Rᵐᵒᵖ)
    (hdeep : HasFiniteUniformDimension Rᵐᵒᵖ (deepRadical Rᵐᵒᵖ)) : IsStablyFiniteRing R :=
  (P_42.symmetric_iff (R := R)).mpr
    (isStablyFiniteRing_of_left (P_31.symmetric hreg) hfpf hfirst hdeep)

end DartLean.FPFDeepRadicalWidth
