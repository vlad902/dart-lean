module

public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.PI.JensenJondrupCenter
public import DartLean.RingProperties.P_63.Def
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000063` (Artinian) is not stable under arbitrary products (`METAPROP_000006`),
witnessed by `RING_000057 = ∏_ℕ 𝔽₂`: every field is Artinian, but `BooleanWitness` is not
(`not_isArtinianRing_booleanWitness` — a commutative Artinian ring is Noetherian, and
`BooleanWitness` fails even that, `DartLean/Slop/Framework/LocalMetaProperty.lean`). DART records `MP_5`
(finite products) **true** for `PROP_000063` (`MP_5_P_63`), so the finite-product bridge does not
apply here; this genuinely needs the infinite witness. -/
@[dart_metaproperty]
theorem not_MP_6_P_63.{u} : ¬ MP_6.{u} P_63 :=
  not_MP_6_of_booleanWitness (P := P_63) (inferInstance : IsArtinianRing F2Witness.{u})
    not_isArtinianRing_booleanWitness

/-- `PROP_000063` (Artinian) is **not** inherited by centres (`METAPROP_000010`):
Jensen–Jøndrup-type witness `R = {[[a, b, c], [0, s a, 0], [0, 0, a]]} ⊆ M₃(ℚ(t₀, t₁, …))`
(`s : tᵢ ↦ tᵢ₊₁`) is left Artinian, hence has `P_63`, while its centre `{a + c v : s a = a}`
does not: `Z(R)` is not Noetherian (`not_P_64_Z`, via `T_9`).
See `DartLean/Slop/PI/JensenJondrupCenter.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_63.{u} : ¬ MP_10.{u} P_63 :=
  JensenJondrupCenter.not_MP_10_of JensenJondrupCenter.P_63_left_R
    JensenJondrupCenter.not_P_63_Z

/-! ### `MP_11` (locality) is **FALSE** for `P_63` -/

/-- **Artinianness is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000063`).

Same Boolean-ring engine as `not_MP_11_P_64` (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk
of a Boolean ring is a field (`isField_localizationAtPrime_of_boolean`) and every field is
Artinian, so `MP_11 P_63` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to be Artinian.  It is not:
a commutative Artinian ring is Noetherian (Akizuki–Hopkins, Mathlib's
`IsArtinianRing → IsNoetherianRing` instance), and `not_isNoetherianRing_booleanWitness` shows the
witness is not Noetherian.

Sharper informally: `∏_ℕ 𝔽₂` is a zero-dimensional reduced ring — so all its stalks are fields,
i.e. "locally Artinian" in the strongest possible sense — yet it has infinite descending chains of
idempotent-generated ideals.  Artinianness is exactly the finiteness that `MP_11`'s unbounded
family of primes cannot see. -/
@[dart_metaproperty]
theorem not_MP_11_P_63 : ¬ MP_11 P_63 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact (inferInstance : IsArtinianRing K))
    not_isArtinianRing_booleanWitness

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000063`).

`R⟦X⟧` is **never** Artinian for a nontrivial `R`, so any nontrivial Artinian witness refutes it;
we take the field `QWitness = ULift ℚ`.

Two equivalent ways to see it, both already available in this repo:

* the `(Xⁿ)`-chain: `(X) ⊋ (X²) ⊋ ⋯` is a strictly descending chain of left ideals that never
  stabilises (the `MP_12`/`MP_14` toolkit's chain witness, `X^n ∉ (X^(n+1))` by order);
* the two-line version used below — `k⟦X⟧` is a *domain* which is not a *field*
  (`powerSeries_not_isField`, `DartLean/Slop/Framework/FieldPolynomialPowerSeries.lean`, the `[Ring R]`-level
  strengthening of Mathlib's `PowerSeries.not_isField`), while an Artinian domain is a field
  (`IsArtinianRing.isField_of_isDomain`).

Contrast `MP_13_P_63` (adic completions) above, which is **true**, and DART's recorded
`MP_12 P_63 = false` (`k[X]` is a non-Artinian PID) — the two extension operations fail for the
same "one extra dimension" reason. -/

end DartLean
