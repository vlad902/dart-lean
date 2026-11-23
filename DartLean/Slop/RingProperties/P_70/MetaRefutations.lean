module

public import DartLean.Slop.Products.ProductNotHereditary
public import DartLean.Slop.Rings.R_100151.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Rings.R_207.P_generated
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.RingTheorems.T_20
public import DartLean.Slop.Rings.R_100210.Def
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Completion.AdicCompletionEngines
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Flat
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000070` (hereditary) is not stable under arbitrary products
(`METAPROP_000006`), citation only (`CITATION_000690` = B. Osofsky, *Noninjective cyclic
modules*, Proc. Amer. Math. Soc. 19 (1968), no. 6, 1383–1384, First Corollary on p. 1384): no
hereditary ring contains an infinite direct product of nonzero rings. DART gives no concrete
witness ring (`example: null` in `PROP_000070/metaproperties.yaml`). We use `∏_ℕ ℚ`
(lifted to universe `u`): `ℚ` is a field, hence hereditary, while by `not_P_70_left_pi` the
ideal of elements vanishing along a free ultrafilter is not projective. -/
@[dart_metaproperty]
theorem not_MP_6_P_70.{u} : ¬ MP_6.{u} P_70 := by
  intro h
  have hQ : P_70.left ℚ := fun _ => inferInstance
  exact not_P_70_left_pi (fun _ : ULift.{u} ℕ => ULift.{u} ℚ)
    (h (fun _ : ULift.{u} ℕ => ULift.{u} ℚ) (fun _ => P_70.ulift_iff.mpr hQ))

/-- `MP_10` (centre) fails for `P_70`. DART-unrecorded. Witness: `W = Tᵒᵖ` for the triangular
ring `T = [[ℚ(X)[Y] × ℚ(Y)[X], ℚ(X,Y)²], [0, ℚ(X,Y)]]` (`DartLean/Slop/
DartLean/Slop/Rings/R_100151/Def.lean`): `T` is right hereditary by Chase's criterion (hereditary
corner, field corner, flat bimodule), so `W` is left hereditary, while
`Z(T) ≅ ℚ(X)[Y] ∩ ℚ(Y)[X] = ℚ[X, Y] = R_207` is not hereditary. -/
@[dart_metaproperty]
theorem not_MP_10_P_70.{u} : ¬ MP_10.{u} P_70 :=
  R_100151.not_MP_10_of (P_70.ulift_iff.mpr R_100151.P_70_left_W)
    (fun h => not_P_71_left_R_207 (fun I _ => (P_70.ulift_iff.mp h) I))

/-! ### Power series rings (`MP_14`) — **REFUTED**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000070`).  **`MP_14 P_70` is false**, and the witness is the smallest possible one:
any **DVR**.  Take `PSDvrWitness = (ULift ℚ)⟦t⟧` (`DartLean/Slop/PowerSeries/PowerSeriesPrincipal.lean`), a
discrete valuation ring, hence a PID — so it is a principal ideal ring, a Bézout domain, left
hereditary, semihereditary and a free ideal ring all at once.  Its power series ring
`k⟦t⟧⟦X⟧ = k⟦t, X⟧` is a **two**-dimensional regular local ring, and the finitely generated ideal
`(t, X)` is not principal (`not_isPrincipal_psBadIdeal`) — the exact power-series analogue of
"`(2, X)` is not principal in `ℤ[X]`", reflecting the dimension jump `dim R⟦X⟧ = dim R + 1`.

**A field is *not* a witness here**, unlike almost everywhere else in this column: `k⟦X⟧` is a DVR,
so every property in this family survives over a field.  The failure genuinely needs a base ring of
Krull dimension `≥ 1`. -/

/-- **Power series rings — REFUTED.**  `k⟦t⟧` is left hereditary (every ideal of a PID is free,
hence projective); `k⟦t⟧⟦X⟧` is not, since `(t, X)` is not projective: `k⟦t⟧⟦X⟧` is **local**
(`isLocalRing_powerSeries`), so a finitely generated projective module over it is free
(`Module.free_of_flat_of_isLocalRing`), and a free ideal of a commutative domain is principal
(`isPrincipal_of_free_ideal`) — which `(t, X)` is not. -/
@[dart_metaproperty]
theorem not_MP_14_P_70 : ¬ MP_14.{u} P_70 := by
  intro h
  have hW : P_70.left PSDvrWitness.{u} := fun I => projective_ideal_of_isPrincipalIdealRing I
  exact not_projective_psBadIdeal (h (R := PSDvrWitness.{u}) hW psBadIdeal)

/-- **`MP_11` (locality) fails for `P_70`** (hereditary), DART-unrecorded.  Every stalk
of `BooleanWitness = ∏_ℕ 𝔽₂` is a field, hence semisimple, hence hereditary (`T_20`); but an
infinite product of nonzero rings is not hereditary (`not_P_70_left_pi`, Osofsky's non-projective
ideal `{a | a = 0 along a free ultrafilter}`).  Engine: `not_MP_11_of_boolean_witness`. -/
@[dart_metaproperty]
theorem not_MP_11_P_70.{u} : ¬ MP_11.{u} P_70 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun {K} _ hK => by
      let := hK.toField
      exact (T_20 (inferInstance : IsSemisimpleRing K)).1)
    (fun h => not_P_70_left_pi (fun _ : ℕ => ZMod 2) (P_70.ulift_iff.{0, u}.mp h))

/-! ### Adic completion (`MP_13`) — **FALSE**

`R = {s ∈ ∏ₙ ℤ_(pₙ) eventually constant}` (`pₙ` the `n`-th prime) is hereditary — its germ ring at
`∞` is the field `ℚ` — while its completion along `(pₙ eₙ : n)` is not even semihereditary
(`DartLean/Slop/Rings/R_100210/Def.lean`). -/
@[dart_metaproperty]
theorem not_MP_13_P_70.{u} : ¬ MP_13.{u} P_70 :=
  not_MP_13_of_adicCompletion_equiv.{0, u} R_100210.I R_100210.I_ne_top
    (RingEquiv.refl _) (P_70.ulift_iff.mpr R_100210.P_70_R) R_100210.not_P_70_ulift

end DartLean
