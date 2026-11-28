module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Distributive.DistribSITwoPrimal
public import DartLean.Slop.Radicals.ArmendarizPrimeRadical


@[expose] public section

universe u

namespace DartLean

/-! # `T_101316` — right distributive ∧ left self-injective ⟹ 2-primal

**Statement.**  If the lattice of right ideals of `R` is distributive (`P_104.right`) and `R` is
injective as a left `R`-module (`P_80.left`), then every minimal prime of `R` is completely prime
(`P_34`).  The proof shows that every nilpotent element lies in every prime ideal.  No published
source is known.  Neither hypothesis can be dropped (ring-table counterexamples: exceptional
uniserial rings for the first, `M₂(ℚ)` for the second).

**Proof** (`DartLean/Slop/Distributive/DistribSITwoPrimal.lean`).  Idempotents are central,
Stephenson's criterion holds, and `R` is semiregular (Utumi).  Left self-injectivity gives joins of
central idempotents and gluing (Baer).
1. *Main lemma.*  A nilpotent `β` with `β = c β r β d` is zero.  Let `E x` be the largest central
   idempotent `e` with `β e ∈ R x R`.  For a suitable `k`, put `ε = E(β^k)(1 - E(β^(k+1))) ≠ 0` and
   `K = {x | E x ε = 0}`.  Then `K` is a two-sided ideal and `R ⧸ K` carries the fibred chain data
   of `FibredChain` (fibrewise primeness from `β ∈ (RβR)²`; coset compactness for full directions
   since `zR + K` is principal; central idempotents lift).  The image of `β^k` is a full
   square-zero element of `J(R ⧸ K)` (nilpotents of `R` lie in `J(R)`), which
   `FibredChain.false_of_full` excludes.
2. For nilpotent `β`, comparability and the main lemma give `c β r β d ∈ βR`, hence
   `β r β s β ∈ β² R`.  A prime containing `β²` therefore contains `β`, and by induction every
   nilpotent lies in every prime.
-/

variable {R : Type u} [Ring R]

/-- **T_101316** (side codes `3:104 ∧ 2:80 ⟹ 0:34`): *right distributive ∧ left self-injective ⟹
2-primal.*  The mirror (left distributive ∧ right self-injective) follows via `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_101316 : P_104.right R ∧ P_80.left R → P_34 R := fun ⟨h104, h80⟩ =>
  ArmendarizPrimeRadical.P_34_of_isNilpotent_mem fun _ hx => mem_primeRadical.mpr fun _ hP =>
    DistribSITwoPrimal.mem_of_isNilpotent (DistribSIRegular.hyp0_of h104 h80) hP hx

end DartLean
