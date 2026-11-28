module

public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Dimension.CountablyPresentedFlat

@[expose] public section

universe u

namespace DartLean

/-! # `T_100454` — countable, weak global dimension `1`, not hereditary ⟹ global dimension `2`

**Citation** (`T_100454/CITE.yaml`, `T_100454/PUB.yaml`): C. U. Jensen, *On homological
dimensions of rings with countably generated ideals*, Math. Scand. **18** (1966) 97–105,
**Lemma 2 and Theorem 1** (pp. 98–100): if every left ideal of `R` is countably generated then
`l.gl.dim R ≤ w.gl.dim R + 1`.  (Restated in T. Y. Lam, *Lectures on Modules and Rings*, Remark
(5.61).)

**Proof** (`DartLean/Slop/Dimension/CountablyPresentedFlat.lean`): Jensen's Lemma 2 — a countably presented
flat module has `pd ≤ 1` via the telescope `0 → ⊕F → ⊕F → A → 0` — applied to the left ideals,
which are flat because `w.gl.dim R ≤ 1` (`isFlat_ideal_of_weakGlobalDim_le_one`) and countable
because `R` is; hence `l.gl.dim R ≤ 2`.  A non-projective left ideal forces `l.gl.dim R ≥ 2`.

**Scope.**  `T_100454_le` takes `#R ≤ ℵ₀` and `w.gl.dim R ≤ 1` (with `R` not left hereditary,
`w.gl.dim R = 0` is impossible anyway), so the tagged `T_100454` with `#R = ℵ₀` and
`w.gl.dim R = 1` is a special case.  The general `l.gl.dim ≤ w.gl.dim + 1` (any `w.gl.dim`) is
not formalized.

**Sides:** this repo's `weakGlobalDim R` is the *left* weak global dimension; the mirror
`T_100454_right` assumes `weakGlobalDim Rᵐᵒᵖ ≤ 1` (equal to it by `weakGlobalDim_op_eq_weakGlobalDim`). -/

variable {R : Type u} [Ring R]

/-- **T_100454**: a ring of cardinality `≤ ℵ₀` with weak global dimension `≤ 1` that is not left
hereditary has left global dimension exactly `2`. -/
theorem T_100454_le :
    Cardinal.mk R ≤ Cardinal.aleph0 ∧ weakGlobalDim R ≤ 1 ∧ ¬ P_70.left R →
      globalDimension.{u} R = 2 := by
  rintro ⟨hcard, hw, hher⟩
  have : Countable R := Cardinal.mk_le_aleph0_iff.mp hcard
  obtain ⟨I, hI⟩ : ∃ I : Ideal R, ¬ Module.Projective R I := not_forall.mp hher
  exact le_antisymm
    (CountablyPresentedFlat.globalDimension_le_two_of_countable_of_weakGlobalDim_le_one hw)
    (two_le_globalDimension_of_not_projective_ideal R hI)

/-- **T_100454, mirror**: the right-handed version (right weak global dimension `≤ 1`, not right
hereditary ⟹ right global dimension `2`). -/
theorem T_100454_right :
    Cardinal.mk R ≤ Cardinal.aleph0 ∧ weakGlobalDim Rᵐᵒᵖ ≤ 1 ∧ ¬ P_70.right R →
      globalDimension.{u} Rᵐᵒᵖ = 2 := by
  rintro ⟨hcard, hw, hher⟩
  refine T_100454_le ⟨?_, hw, hher⟩
  rw [Cardinal.mk_congr MulOpposite.opEquiv.symm]
  exact hcard

/-- **T_100454** (`T_100454/LOG.yaml`), the row's exact values (`ℵ₀`, `1`) of `T_100454_le`. -/
@[dart_ring_theorem]
theorem T_100454 :
    Cardinal.mk R = Cardinal.aleph0 ∧ weakGlobalDim R = 1 ∧ ¬ P_70.left R →
      globalDimension.{u} R = 2 := fun ⟨hc, hw, h⟩ => T_100454_le ⟨hc.le, hw.le, h⟩

end DartLean
