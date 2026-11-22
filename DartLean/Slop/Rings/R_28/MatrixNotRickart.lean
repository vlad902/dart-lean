module

public import DartLean.Slop.RingProperties.P_72.Def
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

universe u

/-! # `M₂(B)` is not left Rickart when `B` has a non-split Koszul pair

Let `a, b ∈ B` commute, `b ≠ 0`, `B` without zero divisors, such that the left kernel of the
column `(a, b)ᵀ` is `B (b, −a)` and `1 ∉ bB + aB`.  Then the left annihilator of
`X = [[a, 0], [b, 0]]` in `M₂(B)` is not a direct summand: if `L ⊕ L' = M₂(B)` and `1 = y + z`,
then `E = [[b, −a], [0, 0]] ∈ L` satisfies `E = E y`; the rows of `y` lie in `B (b, −a)`, and
the `(0,0)` entry gives `(b s₁ − a s₂) b = b`, i.e. `b s₁ − a s₂ = 1`. -/

theorem not_P_72_left_matrix_of {B : Type u} [Ring B] [NoZeroDivisors B] (a b : B) (hb : b ≠ 0)
    (hab : a * b = b * a)
    (hker : ∀ r₁ r₂ : B, r₁ * a + r₂ * b = 0 → ∃ s, r₁ = s * b ∧ r₂ = -(s * a))
    (hone : ∀ u v : B, b * u - a * v ≠ 1) : ¬ P_72.left (Matrix (Fin 2) (Fin 2) B) := by
  intro h
  obtain ⟨L', hc⟩ := h !![a, 0; b, 0]
  set L := LinearMap.ker (LinearMap.mulRight (Matrix (Fin 2) (Fin 2) B) !![a, 0; b, 0])
  have hmemL : ∀ M, M ∈ L ↔ M * !![a, 0; b, 0] = 0 := fun M => by
    simp [L, LinearMap.mem_ker, LinearMap.mulRight_apply]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) B) ∈ L ⊔ L' := by rw [hc.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  set E : Matrix (Fin 2) (Fin 2) B := !![b, -a; 0, 0]
  have hE : E ∈ L := by
    rw [hmemL, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hab]
  have hEz : E * z = 0 := by
    have hz' : E * z ∈ L' := L'.smul_mem E hz
    have hzL : E * z ∈ L := by
      have hz1 : z = 1 - y := by rw [← hyz]; abel
      have : E * z = E - E * y := by rw [hz1, mul_sub, mul_one]
      rw [this]
      exact L.sub_mem hE (L.smul_mem E hy)
    exact (Submodule.disjoint_def.mp hc.disjoint) _ hzL hz'
  have hEy : E = E * y := by
    have : E = E * y + E * z := by rw [← mul_add, hyz, mul_one]
    rw [hEz, add_zero] at this
    exact this
  have hyX : y * !![a, 0; b, 0] = 0 := (hmemL y).mp hy
  have hrow : ∀ i, y i 0 * a + y i 1 * b = 0 := fun i => by
    have := congrFun (congrFun hyX i) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  obtain ⟨s₁, h₁, h₁'⟩ := hker _ _ (hrow 0)
  obtain ⟨s₂, h₂, h₂'⟩ := hker _ _ (hrow 1)
  have h00 := congrFun (congrFun hEy 0) 0
  simp only [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h00
  rw [h₁, h₂] at h00
  have key : (b * s₁ - a * s₂ - 1) * b = 0 :=
    calc (b * s₁ - a * s₂ - 1) * b = (b * (s₁ * b) + -a * (s₂ * b)) - b := by noncomm_ring
      _ = 0 := by rw [← h00, sub_self]
  exact hone s₁ s₂ (sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hb))

end DartLean
