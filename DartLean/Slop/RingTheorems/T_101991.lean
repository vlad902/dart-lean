module

public import DartLean.Slop.FPF.FPFHullDimension
public import DartLean.Slop.RingTheorems.T_101991.GoldieOrder
public import DartLean.Slop.RingTheorems.T_120

@[expose] public section

/-! # T_101991 — left FPF with DCC on left annihilators is Goldie on both sides

Left annihilator DCC is right annihilator ACC by the annihilator Galois connection.
The FPF hull argument gives finite left uniform dimension. Faticoni's QF classical
quotient then gives the remaining Goldie conditions by clearing denominators.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_101991 : P_79.{u}.left R ∧ P_90.left R → P_86.left R ∧ P_86.right R := by
  rintro ⟨h79, h90⟩
  have h89 := T_120.mpr h90
  exact GoldieOrder.bilateralGoldie_of_finiteDim h79
    (FPFHullDimension.P_85_left_of_P_89_right h79 h89) h89

theorem T_101991_mirror : P_79.{u}.right R ∧ P_90.right R → P_86.right R ∧ P_86.left R := by
  rintro ⟨h79, h90⟩
  obtain ⟨hGoldie, hGoldieOp⟩ := T_101991 (R := Rᵐᵒᵖ) ⟨h79, h90⟩
  exact ⟨hGoldie, (RingProperty.left_iff_right_op R).mpr hGoldieOp⟩

end DartLean
