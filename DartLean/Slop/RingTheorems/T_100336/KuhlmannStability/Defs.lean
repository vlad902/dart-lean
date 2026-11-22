module

public import DartLean.Slop.Valuation.RankOneComplete
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

@[expose] public section

/-!
# Definitions for the stability theorem

* `IsGaussElement K O t` — `t` is residue-transcendental with Gauss valuation on `K(t)`.
* `IsGaussCompletion K N O` — the class `𝒞`: `N` is a complete rank-one valued field over `K` with
  the value group of `K`, containing a dense subfield `K(s)` algebraic over `K(t)` for a Gauss
  element `t`.
* `IsInertiallyGenerated K N O` — `N ∈ 𝒞` is finite unramified over the closure of `K(x)`.
-/

universe u

namespace DartLean

open IsLocalRing

/-- `t ∈ N` is a **Gauss element** over `K` for `O`: `t ∈ O` and for every nonzero `f ∈ K[X]`,
`f(t) ≠ 0` and `v(f(t)) = max_i v(fᵢ)` (multiplicative notation), i.e. `t` is
residue-transcendental and `v` restricted to `K(t)` is the Gauss valuation. -/
def IsGaussElement (K : Type u) {N : Type u} [Field K] [Field N] [Algebra K N]
    (O : ValuationSubring N) (t : N) : Prop :=
  t ∈ O ∧ ∀ f : Polynomial K, f ≠ 0 → Polynomial.aeval t f ≠ 0 ∧ ∃ i, f.coeff i ≠ 0 ∧
    (∀ j, algebraMap K N (f.coeff j / f.coeff i) ∈ O) ∧
    Polynomial.aeval t f / algebraMap K N (f.coeff i) ∈ O ∧
    algebraMap K N (f.coeff i) / Polynomial.aeval t f ∈ O

/-- The class `𝒞` of the stability argument (Kuhlmann 2010 §2.5 with
completions in place of henselizations): a complete rank-one valued field over `K` with the value
group of `K`, which is the completion of a function field of one variable `K(s)` containing a
Gauss element. -/
structure IsGaussCompletion (K N : Type u) [Field K] [Field N] [Algebra K N]
    (O : ValuationSubring N) : Prop where
  /-- `O` is complete of rank one. -/
  complete : IsRankOneComplete O
  /-- Same value group as `K` (ramification index `1` over `K`). -/
  value_eq : ∀ x : N, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
    x / algebraMap K N c ∈ O ∧ algebraMap K N c / x ∈ O
  /-- A dense subfield `K(s)`, `s` finite, algebraic over `K(t)` for a Gauss element `t`. -/
  dense_gauss : ∃ s : Finset N, ∃ t ∈ IntermediateField.adjoin K (s : Set N),
    IsGaussElement K O t ∧
    (∀ z ∈ IntermediateField.adjoin K (s : Set N), IsAlgebraic (IntermediateField.adjoin K {t}) z) ∧
    (∀ z ε : N, ε ≠ 0 → ∃ w ∈ IntermediateField.adjoin K (s : Set N), (z - w) / ε ∈ O)

/-- **Inertially generated** members of `𝒞` (Kuhlmann 2010 §2.5): `N` is a finite unramified
extension of a closed subfield `N₀ ⊇ K(x)` in which `K(x)` is dense, `x` a Gauss element.  The
degree-`p` normal forms assume this; `isInertiallyGenerated_of_isGaussCompletion` (Lemma 5.5) shows
every member of `𝒞` has it. -/
structure IsInertiallyGenerated (K N : Type u) [Field K] [Field N] [Algebra K N]
    (O : ValuationSubring N) : Prop where
  gauss : IsGaussCompletion K N O
  gen : ∃ (x : N) (N₀ : IntermediateField K N), x ∈ N₀ ∧ IsGaussElement K O x ∧
    (∀ z ∈ N₀, ∀ ε : N, ε ≠ 0 → ∃ w ∈ IntermediateField.adjoin K {x}, (z - w) / ε ∈ O) ∧
    IsRankOneComplete (O.comap (algebraMap N₀ N)) ∧ FiniteDimensional N₀ N ∧
    IsUnramifiedOver (O.comap (algebraMap N₀ N)) N

end DartLean
