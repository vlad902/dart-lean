module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Rings.R_152.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.PI.PIModuleFinite
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_5.Def

@[expose] public section

/-! # `R_152`: ring-property facts

Proofs of `P_m` facts about `R_152` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000152` (`Cℓ_{2,1}(ℝ) ≅ M_2(ℝ) × M_2(ℝ)`) is **not reduced** (`PROP_000010`): the
matrix unit `E₀₁` of the first factor squares to zero. -/
@[dart_ring_property]
theorem not_P_10_R_152 : ¬ P_10 R_152 := by
  dsimp [P_10]
  exact R_152_not_isReduced

end

section

/-- `RING_000152` (`Cℓ_{2,1}(ℝ) ≅ M_2(ℝ) × M_2(ℝ)`) is **not directly irreducible**
(`PROP_000038`): `(1, 0)` is a central idempotent other than `0` and `1` — the ring visibly
splits as a product of two rings. -/
@[dart_ring_property]
theorem not_P_38_R_152 : ¬ P_38 R_152 := by
  dsimp [P_38]
  intro h
  obtain ⟨e, he, hc, h0, h1⟩ := R_152_exists_central_isIdempotentElem
  rcases h e he hc with heq | heq
  · exact h0 heq
  · exact h1 heq

end

section

/-- **`PROP_000051` (polynomial identity) holds for `RING_000152`** (`Cℓ_{2,1}(ℝ)`, the geometric
algebra of Minkowski 3-space), DART's `has_on_left = true` (a symmetric property).

`R_152` is presented here as `M₂(ℝ) × M₂(ℝ)` (DART's own alternate description), which is
`8`-dimensional over the central subfield `ℝ`; `P51.P_51_of_moduleFinite` then gives the standard
identity `s₉`.

This does not go through the isomorphism `R_152_cliffordEquiv`. -/
@[dart_ring_property]
theorem P_51_R_152 : P_51 R_152 :=
  P51.P_51_of_moduleFinite ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)

end

section

/-! ### `PROP_000063` (Artinian) and `DIM_000001` for `RING_000152`, `Cℓ_{2,1}(ℝ) ≅ M₂(ℝ) × M₂(ℝ)`

A semisimple ring is Artinian on both sides, and `R_152` is a finite product of matrix rings over
a field.  DART records classical Krull dimension `0` on both sides; that is `T_544` applied to
either side. -/

@[dart_ring_property]
theorem P_63_left_R_152 : P_63.left R_152 := by
  dsimp [P_63, RingProperty.left]
  infer_instance

@[dart_ring_property]
theorem P_63_right_R_152 : P_63.right R_152 := by
  dsimp [P_63, RingProperty.right]
  infer_instance

end

section

/-- `RING_000152` (`Cℓ_{2,1}(ℝ) ≅ M_2(ℝ) × M_2(ℝ)`) is **not countable** (`PROP_000149`): it
contains a copy of `ℝ`. -/
@[dart_ring_property]
theorem not_P_149_R_152 : ¬ P_149 R_152 := by
  dsimp [P_149]
  have := R_152_uncountable
  exact not_countable

end

/-- **`PROP_000005` (semisimple) for `RING_000152`**. -/
@[dart_ring_property]
theorem P_5_R_152 : P_5 R_152 :=
  (inferInstance : IsSemisimpleRing R_152)

end DartLean
