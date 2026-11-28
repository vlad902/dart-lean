module

public import DartLean.Slop.RingTheorems.T_101503
public import DartLean.Slop.RingTheorems.T_120

@[expose] public section

/-! # Two-sided serial rings with DCC on right annihilators are left CS

In the multiplier proof of the compactness variant, the congruence moduli form a chain of
principal right annihilators. A single minimal modulus then realizes all equations.

No published source is known.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

namespace SerialUniformGraph

/-- The multiplier criterion only needs well-foundedness on the principal right annihilators. -/
theorem solvesMultipliers_of_wellFounded_rightAnn
    (hwf : WellFounded (fun x y : R => rightAnn x < rightAnn y)) : SolvesMultipliers R := by
  intro U a b hf hcmp
  classical
  let J (x : U) := rightAnn ((x : R) * a)
  have hJ {x y : U} (h : Ideal.span {(x : R)} ≤ Ideal.span {(y : R)}) : J y ≤ J x := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self _))
    intro t ht
    have ht' := mem_rightAnn.mp (show op t.unop ∈ J y from ht)
    have he : (x : R) = r * (y : R) := hr.symm
    have hz : (x : R) * a * t.unop = 0 := by
      calc
        (x : R) * a * t.unop = r * ((y : R) * a * t.unop) := by simp only [he, mul_assoc]
        _ = 0 := by rw [ht', mul_zero]
    exact mem_rightAnn.mpr hz
  have wf : WellFounded (fun x y : U => J x < J y) :=
    InvImage.wf (fun x : U => (x : R) * a) hwf
  obtain ⟨y, _, hy⟩ := wf.has_min Set.univ ⟨0, Set.mem_univ _⟩
  have hle (x : U) : J y ≤ J x := by
    rcases hcmp x y with h | h
    · exact hJ h
    · exact (not_lt_iff_le_imp_ge.mp (fun hh : J x < J y => hy x (Set.mem_univ _) hh)) (hJ h)
  obtain ⟨c, hc⟩ := hf {y}
  have hcy := hc y (Finset.mem_singleton_self y)
  refine ⟨c, fun x hx => ?_⟩
  let x' : U := ⟨x, hx⟩
  obtain ⟨d, hd⟩ := hf {x', y}
  have hdy := hd y (by simp)
  have hdx := hd x' (by simp)
  have hmem : op (c - d) ∈ J y :=
    mem_rightAnn.mpr (by rw [mul_sub, hcy, hdy, sub_self])
  have hkill := mem_rightAnn.mp (hle x' hmem)
  exact (sub_eq_zero.mp (by simpa only [mul_sub] using hkill)).trans hdx

theorem solvesMultipliers_of_dcc (h : T_120.DccRann R) : SolvesMultipliers R := by
  apply solvesMultipliers_of_wellFounded_rightAnn
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  let ran (n : ℕ) := T_120.rann {f n}
  obtain ⟨n, hn⟩ := h ran (fun n => ⟨_, rfl⟩) (fun n r hr x hx => by
    have hp : op r ∈ rightAnn (f (n + 1)) :=
      mem_rightAnn.mpr (hr _ (Set.mem_singleton _))
    have hzero := mem_rightAnn.mp ((hf n).le hp)
    rwa [Set.mem_singleton_iff.mp hx])
  apply (hf n).not_ge
  intro r hr
  have he : r.unop ∈ ran n := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact mem_rightAnn.mp (show op r.unop ∈ rightAnn (f n) from hr)
  exact mem_rightAnn.mpr (hn he _ (Set.mem_singleton _))

end SerialUniformGraph

/-- Two-sided seriality and DCC on right annihilators imply left CS. -/
@[dart_ring_theorem]
theorem T_101504 : P_77.left R ∧ P_77.right R ∧ P_89.left R → P_110.left R := by
  rintro ⟨hl, hr, hc⟩ I _
  exact SerialUniformGraph.all_split_of_uniform_split (P_85_left_of_P_77_left hl)
    (SerialUniformGraph.uniform_splits hl hr
      (SerialUniformGraph.solvesMultipliers_of_dcc (T_120.accLann_iff_dccRann.mp hc))) I

/-- The opposite-ring form of `T_101504`. -/
theorem T_101504_right : P_77.right R ∧ P_77.left R ∧ P_89.right R → P_110.right R := by
  rintro ⟨hr, hl, hc⟩
  exact T_101504 (R := Rᵐᵒᵖ) ⟨hr, (RingProperty.left_iff_right_op R).mp hl, hc⟩

end DartLean
