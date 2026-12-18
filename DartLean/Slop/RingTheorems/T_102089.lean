module

public import DartLean.Slop.QuasiFrobenius.ACCPDual.Matching
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.RingProperties.P_81.Def

@[expose] public section

/-! # Left ACCP and right duality imply left Kasch

No published source is known; the proof is this project's own.
-/

universe u

namespace DartLean

open ACCPDual

variable {R : Type u} [Ring R]

/-- **Left ACCP and right dual imply left Kasch.**

Proof sketch (all of `ACCPDual`), writing `N` for a maximal right ideal:
* Right duality alone gives, in the homogeneous component of `R/N` in the right socle, a
  two-sided ideal `B` and a left multiplier `a₀` with `a₀ B ≅ R/N` simple and `a₀ C ≠ 0` for every
  nonzero two-sided `C ⊆ B` (`exists_good`). For a generator `x` of `a₀ B` with `r(x) = N`, every
  nonzero `b x` is brought back into `x R` by a left multiplier.
* Left ACCP makes every such return map invertible on `x R` (choose `u ∈ x R` with `R u`
  maximal), so `R x` is a minimal left ideal (`Good.lmin`). Pairwise non-isomorphic minimal left
  ideals are finite in number (`finite_of_lmin`), hence so are the simple right types.
* Modulo `P = annL x` an element `g` acts as an idempotent generating a minimal left ideal
  `≅ R x` and a faithful simple right ideal; so `P` is right primitive, and a simple left
  module with annihilator `P` embeds in `R` (`Good.kasch_of_coreL_eq`).
* The ideals `annL x` exhaust the finitely many right primitive ideals, and the annihilator of
  every simple left module is one of them, by primeness and a maximal choice
  (`exists_good_of_coreL`).

With `T_100168` the conclusion makes `R` semiperfect. -/
@[dart_ring_theorem]
theorem T_102089 : P_88.left R ∧ P_91.right R → P_81.left R := by
  rintro ⟨hacc, h91⟩
  have hd := rightDual_of_P_91_right h91
  refine p81_left_of_forall_isMaximal_ann fun T hT => ?_
  obtain ⟨N, x, a, hg, hQ⟩ := exists_good_of_coreL hacc hd hT
  exact hg.kasch_of_coreL_eq hacc hT hQ

end DartLean
