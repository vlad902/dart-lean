module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Dimension.GlobalDimension

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000479`: *"ring is hereditary on the left AND ring is not semisimple `<==>` has
global dimension 1 on the left."*

Side codes: `ring_deduced("has",2,70)` is `P_70` on the **left**, i.e. `P_70.left R` — every left
ideal of `R` is projective; `ring_deduced("lacks",0,5)` is two-sided (`P_5` is a
`SymmetricRingProperty`); the conclusion `ring_dim_deduced("1",2,4)` is `DIM_000004` (global
dimension) on the **left**, i.e. Mathlib's `globalDimension R` (`MathlibPRs.PR29558`).

The statement needs neither `Nontrivial` nor commutativity.

**Proof.** Both directions rest on `globalDimension_le_one_iff`, *"`gl.dim R ≤ 1` iff every left
ideal is projective"*.  Auslander's reduction to the cyclic modules `R ⧸ I` goes through the `Ext`
form of Baer's criterion, `Mathlib.Algebra.Category.ModuleCat.Ext.Baer`, which mathlib states for
an arbitrary `[Ring R]` (as is Baer's criterion itself, `Module.Baer.iff_injective`), which makes
`globalDimension_le_one_iff` — and hence this theorem — noncommutative.

* `→`: `globalDimension_eq_one_of_hereditary`, i.e. `gl.dim R ≤ 1` from hereditariness and
  `gl.dim R ≠ 0` from `globalDimension_eq_zero_iff` plus non-semisimplicity, and `1 ≤ gl.dim R`
  since `0 ≤ gl.dim R` (`zero_le_globalDimension`) and `gl.dim R ≠ 0`.
* `←`: `gl.dim R = 1` gives `gl.dim R ≤ 1`, hence hereditary, and `gl.dim R ≠ 0`, hence
  not semisimple by `globalDimension_eq_zero_iff`.
* the zero ring: `gl.dim R = ⊥ ≠ 1` (`globalDimension_eq_bot_iff`) and the zero ring *is*
  semisimple, so both sides are false and the equivalence still holds. -/
@[dart_ring_theorem]
theorem T_479 : (P_70.left R ∧ ¬ P_5 R) ↔ globalDimension.{u} R = 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · have hbot : globalDimension.{u} R = ⊥ := (globalDimension_eq_bot_iff R).mpr h
    refine ⟨fun hR ↦ absurd (inferInstance : IsSemisimpleRing R) hR.2, fun hR ↦ ?_⟩
    rw [hbot] at hR
    exact absurd hR (by simp)
  · refine ⟨fun ⟨hher, hns⟩ ↦ globalDimension_eq_one_of_hereditary R hher hns,
      fun hR ↦ ⟨?_, ?_⟩⟩
    · exact (globalDimension_le_one_iff R).mp hR.le
    · intro hss
      rw [(globalDimension_eq_zero_iff R).mpr hss] at hR
      exact absurd hR (by simp)

end DartLean
