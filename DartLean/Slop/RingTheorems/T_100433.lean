module

public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_100229

@[expose] public section

universe u

namespace DartLean

/-! # `T_100433` — semiprime PI: right self-injective ⟹ left self-injective

**Citation** (`T_100433/CITE.yaml`): E. P. Armendariz and S. A. Steinberg, *Regular
self-injective rings with a polynomial identity*, Trans. Amer. Math. Soc. 190 (1974), 417–425,
Corollary 3.3 (attributed there to Y. Utumi, *On quotient rings*, Osaka Math. J. 8 (1956), 1–18,
Theorem 5(1)): a regular left self-injective ring of bounded index is right self-injective.

**Proof used here** (`DartLean/Slop/PI/PIRegularSelfInjective.lean`; no structure theory of
self-injective regular rings, no maximal quotient rings):
1. semiprime PI ⟹ nonsingular (`T_100188`); self-injective ⟹ continuous (`T_89`); continuous +
   nonsingular ⟹ von Neumann regular (`T_100229`).
2. In a left self-injective ring `n` independent copies of `R f` give `n × n` matrix units, so in a
   PI ring Goodearl's halving (`exists_copies`) must stop: every nonzero idempotent dominates a
   nonzero abelian idempotent `f`.  (This replaces "bounded index".)
3. Rowen's theorem (every nonzero ideal of a semiprime PI ring meets the centre) and regularity of
   the centre give a nonzero central idempotent `v ∈ R f R`; the factor ring `R v` then has the
   full abelian idempotent `v f`, so it is right self-injective by Utumi's strongly regular case
   plus Morita invariance (`P_80_right_and_P_79_right_of_full_abelianIdem`).
4. A maximal orthogonal family of such `v` has zero annihilator, and right self-injectivity is
   glued from the factors using left self-injectivity of `R` (`injective_of_central_family`).

**Statement vs. entry.**  Same as the entry, plus the mirror.  The helper
`PIRegularSI.P_80_right_of_regular` states the von Neumann regular form (regular ∧ PI ∧ left
self-injective ⟹ right self-injective), which needs no semiprimeness hypothesis separately.
-/

variable {R : Type u} [Ring R]

/-- Mirror of **T_100433**: a semiprime PI ring that is left self-injective is right
self-injective. -/
theorem T_100433_mirror (h51 : P_51 R) (h11 : P_11 R) (h80 : P_80.left R) : P_80.right R :=
  PIRegularSI.P_80_right_of_regular h51 (T_100229_left ⟨T_89 h80, T_100188 ⟨h11, h51⟩⟩) h80

/-- **T_100433** (Armendariz–Steinberg 1974, Cor. 3.3; Utumi 1956, Thm 5(1)): a semiprime PI ring
that is right self-injective is left self-injective. -/
@[dart_ring_theorem]
theorem T_100433 :
    P_51 R ∧ P_11 R ∧ P_80.right R → P_80.left R :=
  fun ⟨h51, h11, h80⟩ => P_80.well_defined (RingEquiv.opOp R).symm
    (T_100433_mirror (R := Rᵐᵒᵖ) (P_51.symmetric h51) (P_11.symmetric h11) h80)

end DartLean
