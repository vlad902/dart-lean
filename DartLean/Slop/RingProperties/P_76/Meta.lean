module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.NCAdicCompletion.Chain
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-!
DART records a single positive metaproperty for `PROP_000076` ("uniserial ring"):
`METAPROP_000004` (passes to quotient rings).

The argument: identify `I.ringCon.Quotient` with the ordinary quotient `R ⧸ I.asIdeal` via
`TwoSidedIdeal.ringConQuotientRingEquiv`, then transfer any two ideals `J K : Ideal (R ⧸ I.asIdeal)`
back to `R` via `Ideal.comap`/`Ideal.map` along the surjective quotient map: comparability of
`J.comap π` and `K.comap π` in `R` (from the hypothesis on `R`) pushes forward to comparability of
`J = map π (comap π J)` and `K` via monotonicity of `Ideal.map`.
-/

@[dart_metaproperty]
theorem MP_4_P_76 : MP_4 P_76 := by
  dsimp [MP_4]
  intro R _ I hI h
  apply P_76.well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
  dsimp [P_76] at h ⊢
  intro J K
  set π := Ideal.Quotient.mk I.asIdeal with hπ
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  rcases h (J.comap π) (K.comap π) with hle | hle
  · left
    have hmono := Ideal.map_mono (f := π) hle
    rwa [Ideal.map_comap_of_surjective π hsurj, Ideal.map_comap_of_surjective π hsurj] at hmono
  · right
    have hmono := Ideal.map_mono (f := π) hle
    rwa [Ideal.map_comap_of_surjective π hsurj, Ideal.map_comap_of_surjective π hsurj] at hmono

/-! ### Corners (`MP_7`, `MP_8`) -/

/-- **Every corner of a uniserial ring is uniserial** — DART-unrecorded (`METAPROP_000007` and
`METAPROP_000008` both have no record for `PROP_000076`).

`P_76` is a *purely lattice-theoretic* condition on `Ideal R` ("any two left ideals are
comparable"), so it rides the left-ideal correspondence of `DartLean/Slop/Matrix/CornerMorita.lean` —
and only through its **fullness-free half**, so this is the stronger `MP_7`, not merely `MP_8`
(compare `P_88`, `P_89`, `P_90`, `P_104`, `P_176`).

Given left ideals `K`, `K'` of `eRe`, compare `R·K` and `R·K'` in `R` (`Corner.spanIdeal`), then
come back down with `Corner.cornerIdeal` (`N ↦ N ∩ eRe`), which is monotone and satisfies
`Corner.cornerIdeal_spanIdeal : (R·K) ∩ eRe = K` with no hypothesis on `e` whatsoever.

The degenerate case `e = 0` is harmless: the corner is then the zero ring, whose ideal lattice is
a single point.

Classical: a chain ring is a corner of a chain ring — the ideal lattices of `R` and `eRe` are
related by an adjunction that is a lattice *isomorphism* onto `[⊥, Re]` when `e` is full
(Stephenson, Proc. LMS **28** (1974) 291–310; Puninski, *Serial Rings*, Kluwer 2001, Ch. 1). -/
@[dart_metaproperty]
theorem MP_7_P_76 : MP_7 P_76 := by
  dsimp [MP_7, P_76, RingProperty.left]
  intro R _ e he h K K'
  rcases h (Corner.spanIdeal he K) (Corner.spanIdeal he K') with hle | hle
  · left
    have := Corner.cornerIdeal_mono he hle
    rwa [Corner.cornerIdeal_spanIdeal, Corner.cornerIdeal_spanIdeal] at this
  · right
    have := Corner.cornerIdeal_mono he hle
    rwa [Corner.cornerIdeal_spanIdeal, Corner.cornerIdeal_spanIdeal] at this

/-- **The full-idempotent corner**, a free specialization of `MP_7_P_76`. -/
@[dart_metaproperty]
theorem MP_8_P_76 : MP_8 P_76 := MP_8_of_MP_7 MP_7_P_76

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000076`).

The extended-ideal bridge again: comparability of two ideals of `S⁻¹R` is read off comparability
of their contractions, since extension is monotone and every ideal of a localization is extended
(`ideal_le_total_localization`, `DartLean/Slop/Framework/LocalizationMetaProperty.lean`).  No hypothesis on
`S` is needed.  Classical: a localization of a chain ring is a chain ring — Bourbaki,
*Commutative Algebra* VI §1; Stephenson, Proc. LMS **28** (1974) 291–310. -/
@[dart_metaproperty]
theorem MP_9_P_76 : MP_9 P_76 := by
  dsimp [MP_9, P_76, RingProperty.left]
  intro R _ S _ h
  exact ideal_le_total_localization S h

/-! ### Adic completions (`MP_13`) -/

/-- **`MP_13` for `P_76`** (left uniserial ring), over noncommutative rings; DART-unrecorded.
For any proper two-sided `I`, any two `x, y ∈ R̂` are comparable under left divisibility
(`NCAdicCompletion.Chain.comparable` with `e₀ = 1`): lifts `Xₙ, Yₙ` are comparable in `R`; once
`X_N ∉ I^N`, `I^N ⊆ R Xₙ` for `n ≥ N`, so solutions of `Yₙ ≡ cₙ Xₙ` can be corrected into an
`I`-adic Cauchy sequence.  No finiteness of `I` is needed. -/
@[dart_metaproperty]
theorem MP_13_P_76 : MP_13.{u} P_76 := by
  intro R _ I _ _ hR
  have hchain : ∀ J K : Ideal R, J ≤ Ideal.span {(1 : R)} → K ≤ Ideal.span {1} →
      J ≤ K ∨ K ≤ J := fun J K _ _ ↦ hR J K
  intro J K
  refine NCAdicCompletion.Chain.chain_of_elements ⊤ (fun a _ b _ ↦ ?_) J K le_top le_top
  exact NCAdicCompletion.Chain.comparable I IsIdempotentElem.one hchain a b
    (by rw [map_one, mul_one]) (by rw [map_one, mul_one])

end DartLean
