module

public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.Rings.R_52.Def
public import DartLean.Slop.Products.PiIndicatorBaer
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.RingTheorems.T_31
public import DartLean.Slop.RingTheorems.T_60

@[expose] public section

/-! # `R_52`: ring-property facts

Proofs of `P_m` facts about `R_52` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000052` is not a Baer ring

DART's reason, verbatim: *"Use the odd-index unit vectors as a subset: its annihilator cannot be a
summand (or even f.g.)"*.

`R_52` is the Boolean ring of eventually constant sequences `ℕ → 𝔽₂`.  The left annihilator of the
odd coordinate idempotents `{δ₁, δ₃, δ₅, …}` consists of the sequences vanishing at every odd
coordinate; being eventually constant, such a sequence has eventual value `0`, i.e. finite
support.  So any single generator `e` of that annihilator has finite support, and a coordinate
idempotent `δ_j` with `j` even and beyond the support of `e` lies in the annihilator but not in
`R_52 · e`.  This is `PiIndicator.not_P_7_of_evConst`.

`P_7` is symmetric, matching DART's `has_on_left = has_on_right = false`. -/

theorem ind_mem_evConstSubring₂ (j : ℕ) :
    PiIndicator.ind (D := fun _ : ℕ => ZMod 2) {j} ∈ evConstSubring₂ :=
  ⟨0, j + 1, fun i hi => PiIndicator.ind_of_notMem (by simp only [Set.mem_singleton_iff]; omega)⟩

@[dart_ring_property]
theorem not_P_7_R_52 : ¬ P_7 R_52 := by
  refine PiIndicator.not_P_7_of_evConst (evConstSubring₂.subtype) (fun _ _ h => Subtype.ext h)
    (fun a => a.property) (fun j => ⟨⟨_, ind_mem_evConstSubring₂ j⟩, rfl⟩)

end

section

/-- `RING_000052` (the countable Boolean ring of eventually constant `𝔽₂`-sequences) is coherent:
it is von Neumann regular (`R_52_isVonNeumannRegular`), hence semihereditary (`T_31`), hence
coherent (`T_60`). -/
@[dart_ring_property]
theorem P_87_left_R_52 : P_87.left R_52 := T_60 (T_31 R_52_isVonNeumannRegular).1

end

section

/-- DART records `PROP_000152` (Boolean) as **true** for `RING_000052`: every element of `𝔽₂` is
idempotent, hence so is every sequence, coordinatewise. -/
@[dart_ring_property]
theorem P_152_R_52 : P_152 R_52 := fun a => R_52_mul_self a

end

end DartLean
