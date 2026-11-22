module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_15.Def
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

/-! # Metaproperties of `P_15`
-/

/-- **`MP_8` for `PROP_000015` (semifir)** — DART-unrecorded (`METAPROP_000008` has no record for
`PROP_000015`).

A semifir is a **domain** — that is DART's own `LOG_000142`, already formalized here as
`T_142` (`DartLean/Slop/RingTheorems/T_142.lean`), following Cohn, *Free Ideal Rings and
Localization in General Rings*, CUP New Math. Monographs 3 (2006), §1.4. A domain has no
idempotents besides `0` and `1`, and a full idempotent cannot be `0` in a nontrivial ring, so the
only full idempotent of a semifir is `1` and `eRe = R` on the nose: exactly the shape of the
repo's `MP_8_of_isDomain` (`DartLean/Slop/Matrix/CornerMetaProperty.lean`).

**Consistency with DART.** DART records `METAPROP_000001` (Morita) and `METAPROP_000002` (matrix)
as **false** for `PROP_000015` — `M₂(k)` is not a domain, let alone a semifir, though `k` is. Since
`MP_1 ↔ MP_2 ∧ MP_8`, the failure is entirely on the matrix leg; `MP_8` holds in the strong
(vacuous) sense that a semifir has no nontrivial full idempotents at all. -/
@[dart_metaproperty]
theorem MP_8_P_15 : MP_8 P_15 := MP_8_of_isDomain P_15 fun h => T_142 h

/-! ### Localizations (`MP_9`)

`P15.exists_span_singleton_of_free`/`P15.free_span_singleton` — "free ideal of a commutative
domain is principal" — now live in `RingProperties/P_15/FreeIdeal.lean`. -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000015`).

A *commutative* semifir is exactly a **Bézout domain** (Cohn, *Free Ideal Rings and Localization in
General Rings*, CUP NMM 3 (2006), §1.4; Cohn, *Bezout rings and their subrings*, Math. Proc. Camb.
Phil. Soc. **64** (1968) 251–264), and Bézout domains localize.  The Lean proof is exactly that,
in three steps:

* `T_142` (`LOG_000142`, semifir ⟹ domain) makes `R` a domain, and
  `IsLocalization.isDomain_of_le_nonZeroDivisors` makes `Localization S` one — the standing
  `Nontrivial (Localization S)` supplying `S ≤ R⁰`;
* a finitely generated ideal `J` of `Localization S` is extended from a finitely generated ideal
  `I` of `R` (`exists_fg_ideal_map_eq`), `I` is free by hypothesis, hence *principal*
  (`P15.exists_span_singleton_of_free`: a basis of an ideal of a commutative domain has at most one
  element, since `y·x - x·y = 0` is a relation between any two basis vectors), so `J` is principal
  too and therefore free (`P15.free_span_singleton`);
* the `P_44` (IBN) conjunct is free for *any* nontrivial commutative ring
  (`invariantBasisNumber_of_nontrivial_of_commRing`).

Note the whole argument is one-sided-free: `P_15` is symmetric and `MP_9` only tests commutative
rings, so no `Rᵐᵒᵖ` bookkeeping arises. -/
@[dart_metaproperty]
theorem MP_9_P_15 : MP_9 P_15 := by
  dsimp [MP_9, P_15, P_44, RingProperty.left]
  intro R _ S _ h
  have hdom : IsDomain R := T_142 h
  have hle : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have hdomT : IsDomain (Localization S) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  refine ⟨fun J hJ ↦ ?_, invariantBasisNumber_of_nontrivial_of_commRing⟩
  obtain ⟨I, hIfg, rfl⟩ := exists_fg_ideal_map_eq S hJ
  obtain ⟨a, ha⟩ := P15.exists_span_singleton_of_free I (h.1 I hIfg)
  rw [ha, Ideal.map_span, Set.image_singleton]
  exact P15.free_span_singleton _

end DartLean
