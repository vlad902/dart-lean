module

public import DartLean.Slop.CSContinuous.QuasiContinuousC2

@[expose] public section

universe u

namespace DartLean

/-! # `T_100823` — quasi-continuous (L) ∧ co-Hopfian (L) ⟹ continuous (L)

**Citation** (`T_100823/CITE.yaml`, local `PUB.yaml`): S. H. Mohamed, B. J. Müller, *Continuous
and Discrete Modules*, LMS Lecture Note Series 147, CUP 1990, **Lemma 3.14**: a quasi-continuous
module `M` is continuous iff every monomorphism `M → M` with essential image is an isomorphism.
For `M = _R R` the monomorphisms are `r ↦ r c` with `l(c) = 0`, and left co-Hopfian says every
such `c` is a unit.

**Proof** (`QCC2.isC2Ring_of_P_109_of_P_83`).  Mohamed–Müller prove 3.14 through Cor. 2.32
(isomorphic submodules of a quasi-continuous module have isomorphic closures), which in general
needs the type decomposition of injective modules.  Here left co-Hopfian makes `R` Dedekind-finite
(`x y = 1` ⟹ `l(x) = 0` ⟹ `x` a unit), and a direct route suffices.  Let `I ≅ R e` (C2 setup),
`a ∈ I` the image of `e`, so `I = R a`, and let `R f` be a closure of `I` (C1).  The internal
cancellation argument of Mohamed–Müller Theorem 2.33, run with the essential submodules
`R e ≤ₑ R e` and `I ≤ₑ R f` (`QuasiContIC.nonempty_equiv_compl_of_essential`), gives
`R (1 - e) ≅ R (1 - f)`, realized by `a₂ ∈ (1 - e) R (1 - f)` with `a₂ b = 1 - e`.  Then
`c = a + a₂` has `l(c) = 0`, hence is a unit, and `f = f c⁻¹ c` multiplied by `f` gives
`f = (f c⁻¹) a ∈ I`.  So `I = R f` is a summand: C2 holds.

The mirror `T_100823_right` is the
same statement at `Rᵐᵒᵖ`.
-/

variable {R : Type u} [Ring R]

/-- **T_100823** (matching `T_100823/LOG.yaml`, side codes `2:109 ∧ 2:83 ⟹ 2:92`):
*left quasi-continuous ∧ left co-Hopfian ⟹ left continuous.* -/
@[dart_ring_theorem]
theorem T_100823 : P_109.left R ∧ P_83.left R → P_92.left R := fun ⟨h109, h83⟩ =>
  QCC2.P_92_left_of_P_109_of_P_83 h109 h83

/-- The mirror of **T_100823**: *right quasi-continuous ∧ right co-Hopfian ⟹ right continuous.* -/
theorem T_100823_right : P_109.right R ∧ P_83.right R → P_92.right R :=
  T_100823 (R := Rᵐᵒᵖ)

end DartLean
