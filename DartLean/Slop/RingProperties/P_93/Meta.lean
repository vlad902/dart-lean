module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.RingTheorems.T_142
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.RingProperties.P_15.FreeIdeal
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_93` ("free ideal ring", fir: every left ideal is free, plus IBN)

DART records no positive metaproperty for `PROP_000093` that this file needs to carry; the
results below are DART-unrecorded findings.
-/

/-- **`MP_8` for `PROP_000093` (fir)** — DART-unrecorded (`METAPROP_000008` has no record for
`PROP_000093`).

A fir is in particular a semifir (freeness of *every* left ideal implies freeness of the finitely
generated ones), and semifirs are **domains** — DART's own `LOG_000142`, formalized here as
`T_142` (Cohn, *Free Ideal Rings and Localization in General Rings*, CUP NMM 3 (2006), §1.4).
So a fir has no idempotents besides `0` and `1`, a full idempotent cannot be `0` in a nontrivial
ring, and `eRe = R` on the nose — `MP_8_of_isDomain`
(`DartLean/Slop/Matrix/CornerMetaProperty.lean`).

**Consistency with DART.** DART records `METAPROP_000001`/`METAPROP_000002` as **false** for
`PROP_000093` (`M₂(k)` is not a domain), and `MP_1 ↔ MP_2 ∧ MP_8`, so the Morita failure is
entirely on the matrix leg. -/
@[dart_metaproperty]
theorem MP_8_P_93 : MP_8 P_93 :=
  MP_8_of_isDomain P_93 fun h => T_142 ⟨fun I _ => h.1 I, h.2⟩

/-! ### Localizations (`MP_9`) -/

/-- **`MP_9` for `PROP_000093` (fir)** — DART-unrecorded (`METAPROP_000009` has no record for
`PROP_000093`).

**The commutative shadow of "fir" is "PID".**  A fir is a semifir, so `T_142` (`LOG_000142`,
Cohn, *Free Ideal Rings and Localization in General Rings*, CUP NMM **3** (2006), §1.4) makes `R`
a domain; and in a commutative domain a *free* ideal is principal
(`P15.exists_span_singleton_of_free` — any two basis vectors `x`, `y` satisfy the relation
`y·x - x·y = 0`).  So `R` is a principal ideal domain.

The extended-ideal bridge then does the rest with no hypothesis on `S`: every ideal `J` of
`Localization S` is `(J ∩ R)·S⁻¹R` (`IsLocalization.map_under`), the contraction is `span {a}`,
hence `J = span {a/1}` is principal, and a principal ideal of a domain is free
(`P15.free_span_singleton`).  `Localization S` is a domain because `Nontrivial (Localization S)`
forces `S ≤ R⁰`.  The `P_44` (IBN) conjunct is free for any nontrivial commutative ring.

Note the contrast with `MP_9_P_15` (semifir): there the ideal had to be finitely generated first
(`exists_fg_ideal_map_eq`), because only f.g. ideals of `R` are known to be free; for a fir every
contraction is already free, so the plain `IsLocalization.map_under` suffices. -/
@[dart_metaproperty]
theorem MP_9_P_93 : MP_9 P_93 := by
  dsimp [MP_9, P_93, P_44, RingProperty.left]
  intro R _ S _ h
  have hdom : IsDomain R := T_142 ⟨fun I _ => h.1 I, h.2⟩
  have hle : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have hdomT : IsDomain (Localization S) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  refine ⟨fun J ↦ ?_, invariantBasisNumber_of_nontrivial_of_commRing⟩
  obtain ⟨a, ha⟩ := P15.exists_span_singleton_of_free (J.under R) (h.1 _)
  have hJ : J = Ideal.span {algebraMap R (Localization S) a} := by
    conv_lhs => rw [← IsLocalization.map_under (M := S) (S := Localization S) J, ha]
    rw [Ideal.map_span, Set.image_singleton]
  rw [hJ]
  exact P15.free_span_singleton _

end DartLean
