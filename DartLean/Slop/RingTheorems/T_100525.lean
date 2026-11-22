module

public import DartLean.RingProperties.P_13.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Regular.FIRegularUnitRegular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100525` — a von Neumann regular ring that is FI-injective on both sides is unit-regular

**No citation.**  The argument is original to this project (lemmas "N1"
and "N2"); its iteration step is Mohamed–Müller, *Continuous and Discrete Modules*, LMS Lecture
Note Series 147, CUP (1990), proof of Proposition 1.28, recast for idempotents.  Goodearl,
*Von Neumann Regular Rings* (1979), Theorem 4.1 reduces unit regularity of a regular ring to
internal cancellation; here that is Ehrlich's criterion
(`exists_unit_of_isoIdemElem_one_sub`).  The proof, in `DartLean/Slop/Regular/FIRegularUnitRegular.lean`:

* **(N1)** two-sided FI-injectivity forbids an infinite orthogonal sequence `e₀, e₁, …` with
  `R e₀ ≲ R eₙ` and `e₀ ≠ 0` (the Dedekind-finiteness argument of `T_100518`, generalized).
* **Iteration**: idempotents `c`, `d` with `c R d = 0 = d R c` and `1 - c ~ 1 - d` must have
  `c = 0`: with `K = 1 - c - d`, the equivalence `K + d ~ K + c` carries `c` to a copy inside
  `1 - c` satisfying the same hypotheses, producing an orthogonal sequence of copies of `c`.
* **Comparability** (left FI): for `e ~ f` with `R(1-e) ∩ R(1-f) = 0`, a Zorn-maximal partial
  isomorphism `R(1-e) ⊇ X ≅ Y ⊆ R(1-f)` extends (with its inverse) to right multiplications
  `t`, `u`; regularity makes `{x ∈ R(1-e) | x t u = x}` a summand `R k`, and maximality forces
  `X = R k`.  The leftovers `p₀`, `q₀` have no nonzero isomorphic cyclic submodules, so
  `p₀ R q₀ = 0 = q₀ R p₀`, and the iteration kills them.
* **Cancellation**: split off `R(1-e) ∩ R(1-f)` (a summand, by regularity) to reach the
  disjoint case.

Left FI-injectivity is used for the extensions in the comparability step and in (N1); right
FI-injectivity only in (N1). -/

variable {R : Type u} [Ring R]

/-- **T_100525** (side codes `0 ∧ 1 ⟹ 0`): *von Neumann regular ∧ FI-injective (both sides) ⟹ unit
regular*. -/
@[dart_ring_theorem]
theorem T_100525 : P_14 R ∧ P_108.left R ∧ P_108.right R → P_13 R := fun ⟨hreg, hL, hR⟩ =>
  FIRegularUnitRegular.isUnitRegular hreg hL hR

end DartLean
