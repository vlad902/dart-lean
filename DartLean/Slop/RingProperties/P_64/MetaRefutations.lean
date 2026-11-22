module

public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.PI.JensenJondrupCenter
public import DartLean.Slop.Rings.R_100243.NoetherianWitness
public import Mathlib.Data.Nat.Choose.Multinomial
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000064` (Noetherian) is not stable under arbitrary products
(`METAPROP_000006`), witnessed by `RING_000057 = ∏_ℕ 𝔽₂`: every field is Noetherian, but
`BooleanWitness` is not (`not_isNoetherianRing_booleanWitness`,
`DartLean/Slop/Framework/LocalMetaProperty.lean`: the ideals of tuples vanishing past `n` form a strictly
ascending chain). DART records `MP_5` (finite products) **true** for `PROP_000064`
(`MP_5_P_64`), so the finite-product bridge does not apply; this genuinely needs the infinite
witness. -/
@[dart_metaproperty]
theorem not_MP_6_P_64.{u} : ¬ MP_6.{u} P_64 :=
  not_MP_6_of_booleanWitness (P := P_64) (inferInstance : IsNoetherianRing F2Witness.{u})
    not_isNoetherianRing_booleanWitness

/-- `PROP_000064` (Noetherian) is **not** inherited by centres (`METAPROP_000010`):
Jensen–Jøndrup-type witness `R = {[[a, b, c], [0, s a, 0], [0, 0, a]]} ⊆ M₃(ℚ(t₀, t₁, …))`
(`s : tᵢ ↦ tᵢ₊₁`) is left Artinian, hence has `P_64`, while its centre `{a + c v : s a = a}`
does not: `Z(R)` has infinite uniform dimension (`not_P_85_Z`), so is not Noetherian (`T_10`).
See `DartLean/Slop/PI/JensenJondrupCenter.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_64.{u} : ¬ MP_10.{u} P_64 :=
  JensenJondrupCenter.not_MP_10_of JensenJondrupCenter.P_64_left_R
    JensenJondrupCenter.not_P_64_Z

/-! ### `MP_11` (locality) is **FALSE** for `P_64` -/

/-- **Noetherianness is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000064`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean` — the localization of a Boolean ring is Boolean,
and a Boolean local ring is `𝔽₂`), and every field is Noetherian.  So `MP_11 P_64` would force
*every* Boolean ring to be Noetherian, which `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` is not
(`not_isNoetherianRing_booleanWitness`: the ideals of functions supported in `[0, n)` form a
strictly increasing chain).

This is the standard "Noetherian is not `Spec`-local" phenomenon: the true descent statement needs
a **finite** affine cover (`Spec R = ⋃_{i<n} D(f_i)` with each `R_{f_i}` Noetherian), which
`MP_11`'s unbounded family of prime localizations does not supply.  Bourbaki, *Commutative
Algebra* II §3.  Note that the *converse* direction
`MP_9_P_64` (Noetherianness ascends to localizations) is true and proved above — `MP_11` fails
only because no finiteness is imposed on the family of primes. -/
@[dart_metaproperty]
theorem not_MP_11_P_64 : ¬ MP_11 P_64 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact (inferInstance : IsNoetherianRing K))
    not_isNoetherianRing_booleanWitness

/-- **`I`-adic completions — REFUTED** (noncommutative `MP_13`). `T = T₂(ℚ[X])` (upper triangular
`2 × 2` matrices over `ℚ[X]`) is left (and right) Noetherian, being module-finite over its central
subring `ℚ[X]`; but its completion at the two-sided ideal `I = [[0, ℚ[X]], [0, (X)]]` is
`[[ℚ[X], ℚ⟦X⟧], [0, ℚ⟦X⟧]]`, whose left ideal `[[0, ℚ⟦X⟧], [0, 0]]` is a module over the countable
corner `ℚ[X]` only, and is uncountable, hence not finitely generated
(`R_100243.not_isNoetherianRing_completion`, via `not_isNoetherianRing_of_corner`). The ideal
`I` fails the left Artin–Rees property; in the commutative case (Atiyah–Macdonald 10.26) the
completion is Noetherian. -/
@[dart_metaproperty]
theorem not_MP_13_P_64.{u} : ¬ MP_13.{u} P_64 := fun h =>
  R_100243.not_isNoetherianRing_completion (K := ULift.{u} ℚ)
    (h (R := R_100243.T2 (ULift.{u} ℚ)) R_100243.I R_100243.I_ne_top
      R_100243.isNoetherianRing)

end DartLean
