module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.RingProperties.P_121.Def
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Gorenstein

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000328` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is regular `===>` ring is Gorenstein."*

Both `PROP_000116` (regular) and `PROP_000121` (Gorenstein) carry side code `0` and are
`commutative_only` `SymmetricRingProperty`s, so there is no sidedness bookkeeping.

The two properties are stated in exactly parallel "at every prime" form, which makes this rule a
prime-by-prime transfer of the corresponding *local* implication:

* `P_116` is Mathlib's `IsRegularRing R`, a class extending `IsNoetherianRing R` with the field
  `isRegularLocalRing_localization : ∀ (p : Ideal R) [p.IsPrime],
  IsRegularLocalRing (Localization.AtPrime p)`;
* `P_121` is `IsNoetherianRing R ∧ IsGorensteinRing R`, and `IsGorensteinRing` (mathlib PR #31884,
  `isGorensteinRing_def`) is *defined* as `∀ p : Ideal R, p.IsPrime →
  IsGorensteinLocalRing (Localization.AtPrime p)`.

So the `IsNoetherianRing` conjunct is a field projection out of the hypothesis (**not** an extra
hypothesis), and the content is the local statement "regular local ⟹ Gorenstein local", which is
`IsRegularLocalRing.isGorensteinLocalRing` (mathlib PR #46236,
`MathlibPRs/PR46236/RingTheory/CompleteIntersection/Gorenstein.lean`), applied at
`Localization.AtPrime p` for every prime `p`. That PR proves it from
`IsRegularLocalRing.globalDimension_eq_ringKrullDim` (PR #29534): a regular local ring has finite
global dimension, hence finite injective dimension over itself, which is `isGorensteinLocalRing_def`.

Note this deliberately does **not** route through `T_287` (`P_115 → P_129`, regular local ⟹ local
complete intersection) and `T_361` (`P_129 → P_121 ∧ P_23`), even though that chain also proves the
local step via `IsRegularLocalRing.isCompleteIntersectionLocalRing` then
`IsCompleteIntersectionLocalRing.isGorensteinLocalRing` (both PR #46236). `T_361` starts from a
single local ring and has to *promote* Gorenstein-ness at the maximal ideal to every prime
(`IsGorensteinRing.of_isGorensteinLocalRing`, PR #32035); here we already have every prime's
localization in hand from `IsRegularRing`, so no promotion step is needed and the one-lemma local
implication suffices.

**Citation.** DART records `citation: []` for this rule, i.e. asserts it with no reference at all.
The standard source is Bruns–Herzog, *Cohen-Macaulay Rings*, Prop. 3.1.20 ("a regular local ring
is Gorenstein"), together with the definition of a Gorenstein ring as one whose localizations at
all primes are Gorenstein local (Bruns–Herzog Def. 3.1.18); equivalently Matsumura, *Commutative
Ring Theory*, Thm. 18.1 (a regular local ring of dimension `n` has `injdim R = n < ∞`). -/
@[dart_ring_theorem]
theorem T_328 : P_116 R → P_121 R := by
  dsimp only [P_116, P_121, SymmetricRingProperty.ofCommRingProperty,
    SymmetricRingProperty.coe_apply]
  rintro ⟨hcomm, hreg⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsRegularRing R := hreg
  refine ⟨hcomm, inferInstance, (isGorensteinRing_def R).mpr fun p hp ↦ ?_⟩
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_localization p
  exact IsRegularLocalRing.isGorensteinLocalRing _

end DartLean
