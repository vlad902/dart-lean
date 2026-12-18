module

public import DartLean.Slop.FPF.FPFSemilocalHull
public import DartLean.Slop.FPF.FPFExchangeCyclicHull

@[expose] public section

/-! # T_102262 — Semilocal left FPF rings are left CS

Let `R` be semilocal and left FPF, and let `E` be an injective hull of `R` as a left
module. By `SemilocalFPF.P_85_left`, `R` has finite left uniform dimension, and `E` has the same one
because `R` is essential in `E`. For `x ∈ E`, the module `M = R 1 + R x ⊆ E` is finitely
generated and contains `R`. The amplification argument of `T_102221`
(`SemilocalFPF.exists_surjective_of_embedding`: compare evaluation multiplicities on the
semisimple top, amplify, and bound the free multiplicity through the nonzero annihilator
of the complement given by FPF) gives a split surjection `M → R`. Its kernel has uniform
dimension `udim M - udim R ≤ 0`, so `M ≅ R` is free cyclic
(`FPFSemilocalHull.exists_generator`).

*Left CS.* For a left ideal `I`, choose a hull `U` of `I` in `E` and a complement `V`, and
take `x` to be the `V`-component of `1`. The span is free cyclic, so the surjection
`R → q(R)` splits, and its kernel `R ∩ U` is a summand of `R` in which `I` is essential
(`FPFExchangeHull.isCSRing_of_cyclic_hull`).

The Ore conclusions on both sides are `T_102221`.  No published source is known; this is this
project's own argument.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- A semilocal left FPF ring is left CS. -/
@[dart_ring_theorem]
theorem T_102262 : P_24 R ∧ P_79.left R → P_110.left R := by
  rintro ⟨h24, h79⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact P_110_of_isCSRing (FPFExchangeHull.isCSRing_of_cyclic_hull hι
    (FPFSemilocalHull.exists_generator hι h24 h79))

/-- Mirror of T_102262: a semilocal right FPF ring is right CS. -/
theorem T_102262_right : P_24 R ∧ P_79.right R → P_110.right R :=
  fun ⟨h24, h79⟩ => T_102262 (R := Rᵐᵒᵖ) ⟨P_24.symmetric h24, h79⟩

end DartLean
