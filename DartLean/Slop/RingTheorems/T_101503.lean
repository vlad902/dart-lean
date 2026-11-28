module

public import DartLean.Slop.RingTheorems.T_101503.UniformGraph
public import DartLean.Slop.RingTheorems.T_101503.ClosedSummands
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.RingTheorems.T_100445

@[expose] public section

/-! # Two-sided serial rings with right linear compactness are left CS

A dominant column yields finitely solvable right-annihilator congruences. Right linear
compactness solves these systems, putting every uniform left ideal essentially inside a
uniserial summand. Closed left ideals then split by extracting uniform summands.

No published source is known.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

namespace SerialUniformGraph

abbrev rightAnn (a : R) : Ideal Rᵐᵒᵖ := leftAnnihilator {op a}

theorem mem_rightAnn {a x : R} : op x ∈ rightAnn a ↔ a * x = 0 :=
  mem_leftAnnihilator_singleton.trans
    ⟨fun h => congrArg unop h, fun h => unop_injective h⟩

theorem solvesMultipliers_of_compact (h : P_170.right R) : SolvesMultipliers R := by
  intro U a b hf _
  classical
  have hc (x : U) : ∃ r : R, (x : R) * a * r = (x : R) * b := by
    obtain ⟨r, hr⟩ := hf {x}
    exact ⟨r, hr x (Finset.mem_singleton_self x)⟩
  choose r hr using hc
  let J (x : U) := rightAnn ((x : R) * a)
  have hmem (x : U) (c : R) : op c - op (r x) ∈ J x ↔ (x : R) * a * c = (x : R) * b := by
    rw [← op_sub, mem_rightAnn, mul_sub, sub_eq_zero, hr x]
  obtain ⟨d, hd⟩ := h U J (fun x => op (r x)) (by
    intro s
    obtain ⟨c, hc⟩ := hf s
    exact ⟨op c, fun x hx => (hmem x c).mpr (hc x hx)⟩)
  exact ⟨d.unop, fun x hx => (hmem ⟨x, hx⟩ d.unop).mp (hd ⟨x, hx⟩)⟩

end SerialUniformGraph

/-- Two-sided seriality and right linear compactness imply left CS. -/
@[dart_ring_theorem]
theorem T_101503 : P_77.left R ∧ P_77.right R ∧ P_170.right R → P_110.left R := by
  rintro ⟨hl, hr, hc⟩ I _
  exact SerialUniformGraph.all_split_of_uniform_split (P_85_left_of_P_77_left hl)
    (SerialUniformGraph.uniform_splits hl hr (SerialUniformGraph.solvesMultipliers_of_compact hc)) I

/-- The opposite-ring form of `T_101503`. -/
theorem T_101503_right : P_77.right R ∧ P_77.left R ∧ P_170.left R → P_110.right R := by
  rintro ⟨hr, hl, hc⟩
  exact T_101503 (R := Rᵐᵒᵖ) ⟨hr, (RingProperty.left_iff_right_op R).mp hl,
    (RingProperty.left_iff_right_op R).mp hc⟩

end DartLean
