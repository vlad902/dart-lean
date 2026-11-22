module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_173.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.Valuation.GillLocalization
public import DartLean.Slop.RingProperties.P_76.Meta
public import DartLean.Slop.NCAdicCompletion.Uniserial
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_173` ("valuation ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000173`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000173`).

`PROP_000173` ("valuation ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_173.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_173 : MP_10 P_173 := MP_10_of_isMulCommutative P_173 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000173`).

`PROP_000173` ("valuation ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_173.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_173 : MP_8 P_173 := MP_8_of_isMulCommutative P_173 fun ⟨h, _⟩ ↦ h

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000173`).

For a commutative `R` the corner `eRe` is the quotient `R ⧸ (1 - e)`
(`Corner.commQuotientEquiv`), and `PreValuationRing` — "for all `a b` there is `c` with
`a * c = b` or `b * c = a`", equivalently that divisibility is total — is manifestly inherited by
**any** surjective ring homomorphism: lift `a`, `b`, solve upstairs, push the solution down.  No
properness hypothesis is needed, so the degenerate `e = 0` case (the zero ring, where `c = 0`
works) is covered and `MP_7_of_quotient_of_isMulCommutative` applies.

Note DART's `PROP_000173` is spelled without a domain hypothesis (Mathlib's `PreValuationRing`,
not `ValuationRing`), which is exactly what makes this true: `ValuationRing` bundles `IsDomain`,
and a quotient of a valuation *domain* need not be a domain, so the `IsDomain`-bundled reading
would fail on `MP_7` outright by `DartLean/Slop/Matrix/CornerZero.lean`.  Bourbaki, *Commutative
Algebra* VI §1; Fuchs–Salce, *Modules over Non-Noetherian Domains*, Ch. II. -/
@[dart_metaproperty]
theorem MP_7_P_173 : MP_7 P_173 := by
  refine MP_7_of_quotient_of_isMulCommutative P_173 (fun ⟨h, _⟩ ↦ h) ?_
  intro R _ I h
  obtain ⟨hcomm, hval⟩ := h
  have := hval
  refine ⟨inferInstance, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
  · exact ⟨Ideal.Quotient.mk I c, .inl (by rw [← map_mul, hc])⟩
  · exact ⟨Ideal.Quotient.mk I c, .inr (by rw [← map_mul, hc])⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000173`).

`PROP_000173` ("valuation ring") is spelled with Mathlib's `PreValuationRing`: *divisibility is
total*, i.e. for all `a b` there is `c` with `a * c = b` or `b * c = a` (no domain hypothesis; see
`P_173/Def.lean`).  That condition passes to **every** localization by clearing denominators: given
`a/s` and `b/t`, solve the problem for the numerators `a`, `b` upstairs and rescale the solution by
the missing denominator.  No side condition on `S` is used at all — not even `MP_9`'s standing
`Nontrivial (Localization S)`.

The work is already done in this repo: `DartLean.Kaplansky.preValuationRing_localization`
(`DartLean/Slop/Valuation/GillLocalization.lean`), proved there for an arbitrary `IsLocalization M T` as the
first step of Gill's Lemma 2.  Classical: valuation rings are stable under localization, and for a
valuation *domain* every localization is `R_𝔭` for a prime `𝔭` — Bourbaki, *Commutative Algebra*
VI §1 no. 2; Fuchs–Salce, *Modules over Non-Noetherian Domains*, Ch. II §3; Stacks
[00IB](https://stacks.math.columbia.edu/tag/00IB). -/
@[dart_metaproperty]
theorem MP_9_P_173 : MP_9 P_173 := by
  dsimp [MP_9, P_173, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hval⟩ := h
  have := hval
  exact ⟨inferInstance, Kaplansky.preValuationRing_localization (T := Localization S) S⟩

/-! ### Quotients (`MP_4`) -/

/-- `PreValuationRing` — "for all `a b` there is `c` with `a * c = b` or `b * c = a`" — is a
purely *existential* condition on elements, so it passes along any surjective ring homomorphism:
lift the two elements, apply the condition upstairs, and push the witness `c` forward. -/
theorem preValuationRing_of_surjective {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (h : PreValuationRing R) :
    PreValuationRing S where
  cond' x y := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    obtain ⟨c, hc | hc⟩ := @PreValuationRing.cond R _ h a b
    · exact ⟨f c, .inl (by rw [← map_mul, hc])⟩
    · exact ⟨f c, .inr (by rw [← map_mul, hc])⟩

/-- **Quotients (`MP_4`) — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000173`).

A quotient of a valuation ring is a valuation ring.  This is the classical fact that the ideals
of `R ⧸ I` are exactly the ideals of `R` above `I`, so the ideal lattice stays a chain; but with
this repo's definition (`PreValuationRing`, the divisibility form) it is even more direct — the
condition is existential in the elements, so `preValuationRing_of_surjective` applies to the
quotient map `I.ringCon.mk'`.

`MP_4`'s properness hypothesis `I ≠ ⊤` is **not needed**: the zero ring is trivially a
`PreValuationRing`.  Note also that no `IsDomain` hypothesis is in play — DART's
`PROP_000173` is formalized here as `PreValuationRing` (which does not bake in `IsDomain`), and
that is essential for this metaproperty: a quotient of a valuation *domain* is generally not a
domain (e.g. `k⟦x⟧ ⧸ (x²)`), so the domain-carrying reading of "valuation ring" would fail
`MP_4`.  This is the reason DART's `PROP_000160`/`PROP_000161`
(valuation *domain*) and `PROP_000173` must diverge on `METAPROP_000004`. -/
@[dart_metaproperty]
theorem MP_4_P_173 : MP_4 P_173 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I _ h
  obtain ⟨hcomm, hval⟩ := h
  exact ⟨I.ringCon.mk'_surjective.isMulCommutative,
    preValuationRing_of_surjective I.ringCon.mk' I.ringCon.mk'_surjective hval⟩

/-- **`I`-adic completions (`MP_13`) — TRUE.**  DaRT-unrecorded.  A commutative `PreValuationRing`
is a commutative ring with totally ordered ideals (`PreValuationRing.iff_ideal_total`), so its
completion is uniserial (`MP_13_P_76`) and commutative (`NCAdicCompletion.Uniserial.isMulCommutative`),
hence again a `PreValuationRing`. -/
@[dart_metaproperty]
theorem MP_13_P_173 : MP_13 P_173 := by
  intro R _ I _ hI hR
  obtain ⟨hcomm, hval⟩ := hR
  let _ : CommRing R := IsMulCommutative.instCommRing
  have h76 : P_76.left R := fun J K ↦ (PreValuationRing.iff_ideal_total.mp hval).total J K
  have h76' := MP_13_P_76 I hI h76
  have hc := NCAdicCompletion.Uniserial.isMulCommutative I hcomm
  refine ⟨hc, ?_⟩
  let _ : CommRing (NCAdicCompletion I R) := IsMulCommutative.instCommRing
  exact PreValuationRing.iff_ideal_total.mpr ⟨h76'⟩


end DartLean
