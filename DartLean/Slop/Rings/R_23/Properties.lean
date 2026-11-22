module

public import DartLean.Slop.Rings.R_23.Elements
public import DartLean.Slop.Rings.R_23.Subsets
public import DartLean.Slop.RingTheorems.T_458
public import DartLean.RingProperties.P_43.Def

@[expose] public section

/-! # `R_23`: ring-property facts

Proofs of `P_m` facts about `R_23` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `𝔽₂[x, y]/(x, y)²` has exactly eight elements, so it is finite. -/
@[dart_ring_property]
theorem P_43_R_23 : P_43 R_23 := by
  dsimp [P_43]
  exact Finite.of_equiv _ coordEquiv_23

end

section

/-! ### `RING_000023 = 𝔽₂[x, y]/(x, y)²` is not CS (`PROP_000110`, **lacks**)

`R_23` is local, so its only direct summands are `0` and `R_23`; a local ring is CS iff it is
uniform (`T_458_mirror`), and `R_23` is not uniform: `(x) ⊓ (y) = 0`
(`span_x_inf_span_y_23`). -/

theorem span_x_inf_span_y_23 : Ideal.span {x_23} ⊓ Ideal.span {y_23} = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  rw [Submodule.mem_inf, mem_span_singleton_iff_of_ev_eq_zero ev_23_x_23,
    mem_span_singleton_iff_of_ev_eq_zero ev_23_y_23] at hz
  refine Submodule.mem_bot _ |>.mpr ?_
  obtain ⟨h1 | h1, h2 | h2⟩ := hz
  · exact h1
  · exact h1
  · exact h2
  · exact absurd (h1.symm.trans h2) x_23_ne_y_23

/-- **`RING_000023` is not left CS.** -/
@[dart_ring_property]
theorem not_P_110_left_R_23 : ¬ P_110.left R_23 := fun h => by
  have h37 : P_37 R_23 := fun e he => by
    have he' : e ∈ idempotents R_23 := he
    rw [R_23_idempotents_eq] at he'
    simpa using he'
  obtain ⟨_, hu⟩ := T_458_mirror.mp ⟨h, h37⟩
  exact hu _ _ (by simpa [Ideal.span_singleton_eq_bot] using x_23_ne_zero)
    (by simpa [Ideal.span_singleton_eq_bot] using y_23_ne_zero) span_x_inf_span_y_23

/-- **`RING_000023` is not right CS** (it is commutative). -/
@[dart_ring_property]
theorem not_P_110_right_R_23 : ¬ P_110.right R_23 := fun h =>
  not_P_110_left_R_23 ((RingProperty.left_iff_right_of_isMulCommutative P_1_R_23).mpr h)

end

end DartLean
