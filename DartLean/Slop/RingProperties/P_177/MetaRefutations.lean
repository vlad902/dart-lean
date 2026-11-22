module

public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Rings.R_100196.Def
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesSocle
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- A field is semi-Artinian: its only proper ideal is `⊥`, and `⊤` is minimal above it. Same
argument as `P_177_qWitness` (`DartLean/Slop/RingProperties/P_177/Meta.lean`), specialized to
`F2Witness`. -/
theorem P_177_f2Witness : P_177.left F2Witness.{u} := by
  intro N hN
  rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
  · exact ⟨⊤, le_top, top_ne_bot, fun M' _ _ => IsSimpleOrder.eq_bot_or_eq_top M'⟩
  · exact absurd rfl hN

/-- DaRT: `PROP_000177` (semi-Artinian) is not stable under arbitrary products
(`METAPROP_000006`), witnessed by `RING_000057 = ∏_ℕ 𝔽₂`: `𝔽₂` is semi-Artinian
(`P_177_f2Witness`), but `BooleanWitness` is not — the ideal of finitely-supported elements is
proper, and no ideal is minimal over it (`not_P_177_left_R_57`,
`DartLean/Slop/Rings/R_57/Properties.lean`, transported along `P_177.ulift_iff`). DaRT's own witness
for this row is `RING_000052`, but `R_52` is the *countable* subring of eventually-constant
sequences, not a literal product `∀ i, R i` — it does not typecheck as an `MP_6` witness, so
`R_57` is used instead. -/
@[dart_metaproperty]
theorem not_MP_6_P_177.{u} : ¬ MP_6.{u} P_177 :=
  not_MP_6_of_booleanWitness (P := P_177) P_177_f2Witness
    (fun h => not_P_177_left_R_57 (P_177.ulift_iff.mp h))

section

universe u
open PowerSeries

/-- **`R⟦X⟧` is never semi-Artinian**, for any nontrivial ring `R`: already the quotient by `⊥`
(i.e. `R⟦X⟧` itself) has no minimal left ideal, since `socle R⟦X⟧ = ⊥`
(`not_isSimpleModule_ideal_powerSeries`). -/
theorem not_P_177_powerSeries {R : Type u} [Ring R] [Nontrivial R] : ¬ P_177.left R⟦X⟧ := by
  intro h
  obtain ⟨M, -, hMne, hmin⟩ := h ⊥ bot_ne_top
  have hatom : IsAtom M :=
    ⟨hMne, fun b hb => (hmin b bot_le hb.le).resolve_right (ne_of_lt hb)⟩
  exact not_isSimpleModule_ideal_powerSeries M (isSimpleModule_iff_isAtom.mpr hatom)

/-- A field is semi-Artinian: its only proper ideal is `⊥`, and `⊤` is minimal above it. -/
theorem P_177_qWitness : P_177.left QWitness.{u} := by
  intro N hN
  rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
  · exact ⟨⊤, le_top, top_ne_bot, fun M' _ _ => IsSimpleOrder.eq_bot_or_eq_top M'⟩
  · exact absurd rfl hN

end

/-- **`MP_11` ("is local") is FALSE for `P_177`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_177` (`P_177_of_isField`), but `∏_ℕ 𝔽₂` is not semi-Artinian (`not_P_177_left_R_57`: `∏/⊕` has no
minimal ideal). -/
@[dart_metaproperty]
theorem not_MP_11_P_177.{u} : ¬ MP_11.{u} P_177 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_177_of_isField hK)
    not_P_177_left_booleanWitness

/-- **`MP_13` (adic completion) — REFUTED.**  DaRT-unrecorded.  The local ring
`R = 𝔽₂ ⊕ ⨁ₘ (t)/(t^((m+1)²))` (finite principal ideals of nonunits, hence semi-Artinian) has an
`𝔪`-adic completion containing the non-nilpotent Jacobson element `Σⱼ t^(j+1) eⱼ`, and a
commutative semi-Artinian ring has nil Jacobson radical.  See
`DartLean/Slop/Rings/R_100196/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_177.{u} : ¬ MP_13.{u} P_177 :=
  not_MP_13_of_adicCompletion_equiv SemiArtinianCompletion.𝔪
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top (RingEquiv.refl _)
    (P_177.ulift_iff.mpr SemiArtinianCompletion.P_177_S)
    (fun h => SemiArtinianCompletion.not_P_177_completion (P_177.ulift_iff.mp h))

end DartLean
