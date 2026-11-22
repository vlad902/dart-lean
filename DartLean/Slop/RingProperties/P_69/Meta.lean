module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_69.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.ChainConditions.PolynomialUniform
public import Mathlib.RingTheory.OreLocalization.OreSet

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_69` ("Ore domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000069`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000069`).

`Z(R)` is a subring of `R`, so it inherits `IsDomain` from `R`; being commutative it then
satisfies the Ore condition for free (`OreLocalization.oreSetComm`).  Only the domain half of the
hypothesis is used — the Ore condition on `R` itself is irrelevant. -/
@[dart_metaproperty]
theorem MP_10_P_69 : MP_10 P_69 := by
  dsimp [MP_10, P_69, RingProperty.left]
  rintro R _ ⟨hdom, -⟩
  have := hdom
  exact ⟨inferInstance, ⟨inferInstance⟩⟩

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000069`).

`P_69` is `IsDomain R ∧ Nonempty (OreSet (nonZeroDivisors R))`, and a domain has no idempotents besides `0` and `1` (`x * (x - 1) = 0` and no zero
divisors).  A *full* idempotent cannot be `0` (that would force `1 ∈ ⊥`), so `e = 1` and the corner
`eRe` is `R` itself.  See `DartLean.MP_8_of_isDomain`.

Note the fullness hypothesis is genuinely doing work here: without it `e = 0` is legal and `0R0` is
the zero ring, which is not a domain — so the corresponding `MP_7` statement is **false** for this
property. -/
@[dart_metaproperty]
theorem MP_8_P_69 : MP_8 P_69 := MP_8_of_isDomain P_69 fun h ↦ h.1

theorem P_69_qWitness : P_69.left QWitness.{u} := by dsimp [P_69]; exact ⟨inferInstance, ⟨OreLocalization.oreSetComm _⟩⟩

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000069`).

The commutative shadow of "Ore domain" is simply **"domain"**: every commutative monoid is an Ore
set (Mathlib's `OreLocalization.oreSetComm`), so the Ore conjunct is free, and the domain
conjunct localizes exactly as in `MP_9_P_8` (`le_nonZeroDivisors_of_nontrivial_localization` +
`IsLocalization.isDomain_of_le_nonZeroDivisors`, with `Nontrivial (Localization S)`
load-bearing).  Goodearl–Warfield, *An Introduction to Noncommutative Noetherian Rings*, Ch. 6. -/
@[dart_metaproperty]
theorem MP_9_P_69 : MP_9 P_69 := by
  dsimp [MP_9, P_69, RingProperty.left]
  intro R _ S _ h
  have := h.1
  have hdom : IsDomain (Localization S) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (le_nonZeroDivisors_of_nontrivial_localization S)
  exact ⟨hdom, ⟨inferInstance⟩⟩

/-! ### Polynomial rings (`MP_12`) — **TRUE**, see `MP_12_P_69` below -/

open Polynomial in
/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000069`).

A domain is left Ore **iff** it is uniform as a left module over itself (`Ra ⊓ Rb ≠ 0` for all
nonzero `a, b`) — Lam, *Lectures on Modules and Rings* (10.21); Goodearl–Warfield, *An
Introduction to Noncommutative Noetherian Rings*, Ch. 6.  Both directions are immediate from
Mathlib's `OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors`, whose right-hand side
`∃ r' s', ↑s' * r = r' * ↑s` *is* the left Ore condition, since in a domain a nonzero left
multiple is automatically a nonzero element and a nonzero element is automatically a
non-zero-divisor.

So this reduces to `MP_12_P_105` (uniformity passes to `R[X]`), i.e. to Shock's Proposition 2.4
(`Shock.isUniformSubmodule_top_polynomial`, `DartLean/Slop/ChainConditions/PolynomialUniform.lean`) — no division
ring of fractions and no common-denominator lemma are needed, which is what the earlier
"effort wall" note here had assumed.  `R[X]` is a domain by
`Polynomial.instIsDomain`. -/
@[dart_metaproperty]
theorem MP_12_P_69 : MP_12 P_69 := by
  dsimp [MP_12, P_69, RingProperty.left]
  rintro R _ ⟨hdom, ⟨ore⟩⟩
  have := hdom
  -- `R` uniform, from the Ore condition
  have huni : ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
    intro I J hI hJ hcon
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff _).mp hI
    obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff _).mp hJ
    obtain ⟨r', s', hrs⟩ := OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mp ⟨ore⟩ a
      ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb0⟩
    have hs0 : (s' : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s'.property
    have hmem : (s' : R) * a ∈ I ⊓ J := ⟨I.smul_mem _ haI, hrs ▸ J.smul_mem _ hbJ⟩
    rw [hcon] at hmem
    exact mul_ne_zero hs0 ha0 ((Submodule.mem_bot _).mp hmem)
  -- transfer along Shock, then read the Ore condition back off
  have huniX := Shock.isUniformSubmodule_top_polynomial huni
  refine ⟨inferInstance, ?_⟩
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  have hs0 : (s : R[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, 1, by simp⟩
  · have hmeet := huniX (Ideal.span {r}) (Ideal.span {(s : R[X])})
      (by simpa [Ideal.span_singleton_eq_bot] using hr0)
      (by simp [hs0])
    obtain ⟨c, hcmem, hc0⟩ := (Submodule.ne_bot_iff _).mp hmeet
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hcmem.1
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp hcmem.2
    rw [smul_eq_mul] at hu hv
    have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at hu; exact hc0 hu.symm
    exact ⟨v, ⟨u, mem_nonZeroDivisors_iff_ne_zero.mpr hu0⟩, by rw [hu, hv]⟩

end DartLean
