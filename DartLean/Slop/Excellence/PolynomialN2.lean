module

public import TauCeti.RingTheory.IntegralClosure.MvPolynomial
public import DartLean.Slop.Excellence.N2Japanese
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Polynomial rings over an N-2 domain are N-2

**Stacks [032O](https://stacks.math.columbia.edu/tag/032O)** (Algebra, Lemma 10.161.13,
`lemma-polynomial-ring-N-2`): *if `R` is a Noetherian N-2 domain then `R[x]` is N-2.*  Stated for
`MvPolynomial σ R` with `σ` finite (`isN2_mvPolynomial`) and in one variable (`isN2_polynomial`);
both are TauCeti's `Ring.IsJapanese.mvPolynomial` / `.polynomial`, read through
`isN2_iff_isJapanese`.
-/

universe u

namespace DartLean

/-- **Stacks [032O](https://stacks.math.columbia.edu/tag/032O)** (Algebra, Lemma 10.161.13):
*a polynomial ring in finitely many variables over a Noetherian N-2 domain is N-2.* -/
@[stacks 032O]
theorem isN2_mvPolynomial (σ : Type u) [Finite σ] {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hR : IsN2 R) : IsN2 (MvPolynomial σ R) :=
  have := (isN2_iff_isJapanese R).mp hR
  (isN2_iff_isJapanese _).mpr inferInstance

/-- **Stacks 032O**, one variable: `R` a Noetherian N-2 domain ⟹ `R[X]` is N-2. -/
theorem isN2_polynomial {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (hR : IsN2 R) : IsN2 (Polynomial R) :=
  have := (isN2_iff_isJapanese R).mp hR
  (isN2_iff_isJapanese _).mpr inferInstance

end DartLean
