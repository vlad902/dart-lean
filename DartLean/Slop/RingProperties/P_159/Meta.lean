module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Distributive.DistributiveHelpers
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Distributive.Arithmetical
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import DartLean.Slop.Products.PiSpectrum

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_159` ("arithmetical")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000159`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000159`).

`PROP_000159` ("arithmetical") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_159.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_159 : MP_10 P_159 := MP_10_of_isMulCommutative P_159 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000159`).

`PROP_000159` ("arithmetical") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_159.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_159 : MP_8 P_159 := MP_8_of_isMulCommutative P_159 fun ⟨h, _⟩ ↦ h

/-- **Localization.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000159`).

A localization of an arithmetical ring is arithmetical.  With DART's *second* (equivalent)
description of `PROP_000159` — the one this repo takes as the definition — the statement is
"the ideal lattice of `S⁻¹R` is distributive", and it follows from the corresponding fact for `R`:
ideal extension `I ↦ I·S⁻¹R` is surjective onto the ideals of `S⁻¹R` (`IsLocalization.map_under`)
and preserves `⊔` (`Ideal.map_sup`) and `⊓` (`IsLocalization.map_inf`, flatness), so the
distributive law transports.  See `distrib_of_isLocalization` (`DartLean/Slop/Distributive/Arithmetical.lean`),
which is also `MP_9_P_104`.

Consistency check against DART's *first* description ("localized at every maximal ideal it is
uniserial"): `distrib_iff_forall_localization_total` (Jensen's theorem, same file) says the two
descriptions agree, and the localization stability is transparent from the first one too, since
localizing `S⁻¹R` at a maximal ideal is again a localization of `R`.

`Localization S` is commutative whenever `R` is, so the `IsMulCommutative` witness that
`SymmetricRingProperty.ofCommRingProperty` wraps around the predicate is supplied by instance
search. -/
@[dart_metaproperty]
theorem MP_9_P_159 : MP_9 P_159 := by
  dsimp [MP_9, P_159, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, h⟩ := h
  exact ⟨inferInstance, Arithmetical.distrib_of_isLocalization S h⟩

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000159`).

Free from `MP_9_P_159` via `MP_7_of_MP_9_of_isMulCommutative`: for a commutative `R` the corner
`eRe` is the localization `R[e⁻¹] ≅ R ⧸ (1 - e)` (`Corner.commAwayEquiv`).

(Here the quotient bridge would also work — the ideal lattice of `R ⧸ I` is the interval
`[I, ⊤]` of `Ideal R`, and a sublattice of a distributive lattice is distributive — but the
localization route reuses `MP_9_P_159` verbatim and needs nothing new.)  Remaining obligation:
the zero ring has a one-element ideal lattice, which is trivially distributive. -/
@[dart_metaproperty]
theorem MP_7_P_159 : MP_7 P_159 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_159 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_159
  intro R _ hs
  have : Subsingleton R := hs
  refine ⟨⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩, ?_⟩
  have hall : ∀ I : Ideal R, I = ⊤ := fun I ↦ by
    refine (Ideal.eq_top_iff_one I).mpr ?_
    have h0 := I.zero_mem
    rwa [Subsingleton.elim (0 : R) 1] at h0
  intro I J K
  simp [hall I, hall J, hall K]

/-! ## `MP_15` (finitely generated algebras) is **FALSE** for `P_159` — derived by the closure

DART-unrecorded (`METAPROP_000015` has no record for `PROP_000159`).

**Rule I.** `MP_15` is *strictly stronger* than `MP_12` and `MP_4` restricted to commutative
rings: both `R[X]` and every quotient `R ⧸ I` are finite-type `R`-algebras (and `MP_15`, unlike
`MP_4`, has no properness hypothesis on `I`). So any **commutative** counterexample to either
metaproperty is automatically a counterexample to `MP_15`.  `PROP_000159` is `commutative_only` in DART, so the witness for
its recorded `METAPROP_000012` (polynomial rings) **false** is automatically commutative.

**Witness: `k` any field, `A = k[x, y]`.**  `A` is a finite-type `k`-algebra; `k`'s ideal lattice
is `{⊥, ⊤}`, trivially distributive.  In `A` distributivity fails at `I = (x)`, `J = (y)`,
`K = (x + y)`: `J ⊔ K = (x, y)` so `I ⊓ (J ⊔ K) = (x)`, while `I ⊓ J = (xy)` and
`I ⊓ K = (x(x+y))`, whose join is `(xy, x²)`, and `x ∉ (xy, x²)`.

Equivalently in DART's own localization phrasing: `A` localized at `(x, y)` is a two-dimensional
regular local ring, in which `(x)` and `(y)` are incomparable, so it is not a chain ring.

Generic machinery: `DartLean/Slop/Framework/FiniteTypeMetaProperty.lean` (`not_MP_15_of_polynomial`,
`not_MP_15_of_quotient`, `not_MP_15_of_fails_on_subsingleton`). -/

/-- **Arithmeticity is a local property.**  DART-unrecorded (`METAPROP_000011` has no record for
`PROP_000159`).

This is essentially definitional once Jensen's theorem
(`distrib_iff_forall_localization_total` / `P_159_iff_commRing`,
`DartLean/Slop/Distributive/Arithmetical.lean`) is available: DART's own primary definition of *arithmetical*
**is** "`R_𝔪` is a chain ring for every maximal `𝔪`", so the metaproperty just has to convert the
hypothesis "`R_𝔪` is arithmetical" into "`R_𝔪` is a chain ring".  That conversion is the local
half of Jensen's theorem, `Arithmetical.total_of_isLocalRing`: a *local* ring with distributive
ideal lattice has linearly ordered ideals.

C. U. Jensen, *Arithmetical rings*, Acta Math. Acad. Sci. Hungar. **17** (1966), 115–123. -/
@[dart_metaproperty]
theorem MP_11_P_159 : MP_11 P_159 :=
  MP_11_of_maximal P_159 fun {R} _ H =>
    (P_159_iff_commRing R).mpr fun m hm => by
      obtain ⟨_, hdist⟩ := @H m hm
      exact Arithmetical.total_of_isLocalRing hdist

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Arbitrary products — TRUE.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000159`).

An arbitrary product of arithmetical rings is arithmetical, with *no* hypothesis on the index type
(neither `Finite` nor `Nonempty` is used — the empty product, the zero ring, is arithmetical too).

The proof goes through the **elementwise criterion** `1 ∈ ((a) : b) + ((b) : a)`
(`DartLean/Slop/Distributive/ArithmeticalCriterion.lean`, `distrib_iff_arithCriterion`): distributivity of the
ideal lattice is equivalent to

> for all `a b` there exist `s t u v` with `s + t = 1`, `s * b = u * a` and `t * a = v * b`,

which is a `∀∃` statement whose every equation is checked coordinatewise, so it lifts to `∏ᵢ Rᵢ`
by classical choice (`arithCriterion_pi`).  C. U. Jensen, *Arithmetical rings*, Acta Math. Acad.
Sci. Hungar. **17** (1966), 115–123.

This is exactly where the criterion earns its keep.  The direct ideal-lattice argument would want
`Ideal (∀ i, R i) ≃o ∀ i, Ideal (R i)` (`PiIdeal.piIdealOrderIso`,
`DartLean/Slop/Products/PiIdealLattice.lean`), which is **false** for an infinite index type; and DART's own
localization definition would want control of the localizations of `∏ᵢ Rᵢ` at its non-principal
(ultrafilter) primes, which the criterion sidesteps entirely.

`PROP_000159` is `commutative_only`, so the `IsMulCommutative` witness that
`SymmetricRingProperty.ofCommRingProperty` wraps around the predicate is supplied by
`PiSpec.isMulCommutative_pi`. -/
@[dart_metaproperty]
theorem MP_6_P_159 : MP_6.{u} P_159 := by
  classical
  dsimp [MP_6, P_159, RingProperty.left]
  intro ι _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  refine fun I J K => distrib_of_arithCriterion ?_ I J K
  intro a b
  choose s t u v hst hsb hta using fun i => arithCriterion_of_distrib (h i) (a i) (b i)
  exact ⟨s, t, u, v, funext hst, funext hsb, funext hta⟩

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000159`).

Immediate from `MP_6_P_159` via `MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_159 : MP_5.{u} P_159 := MP_5_of_MP_6 MP_6_P_159

/-! ### Quotients (`MP_4`) -/

/-- `Ideal.comap` along a **surjective** ring homomorphism preserves `⊔`.  (Mathlib only has the
one-sided `Ideal.le_comap_sup` in general.)  Proof: `A ⊔ B = (A.comap f ⊔ B.comap f).map f`
(`Ideal.map_sup_comap_of_surjective`), and `comap f (map f I) = I ⊔ ker f`
(`Ideal.comap_map_of_surjective`), with `ker f ≤ A.comap f`. -/
theorem ideal_comap_sup_of_surjective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (A B : Ideal S) :
    (A ⊔ B).comap f = A.comap f ⊔ B.comap f := by
  have hker : RingHom.ker f ≤ A.comap f := fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact A.zero_mem
  conv_lhs => rw [← Ideal.map_sup_comap_of_surjective f hf A B]
  rw [Ideal.comap_map_of_surjective f hf]
  exact sup_eq_left.mpr (hker.trans le_sup_left)

/-- **A distributive ideal lattice descends along a surjective ring homomorphism.**

`Ideal.comap f` is injective (`Ideal.comap_injective_of_surjective`) and preserves both `⊓`
(`Ideal.comap_inf`) and `⊔` (`ideal_comap_sup_of_surjective`), so it embeds `Ideal S` into
`Ideal R` as a sublattice; a sublattice of a distributive lattice is distributive. -/
theorem ideal_distrib_of_surjective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (h : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K) (I J K : Ideal S) :
    I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  apply Ideal.comap_injective_of_surjective f hf
  simp only [Ideal.comap_inf, ideal_comap_sup_of_surjective f hf]
  exact h _ _ _

/-- **Quotients (`MP_4`) — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000159`).

A quotient of an arithmetical ring is arithmetical.  With this repo's definition of
`PROP_000159` — DART's own second, equivalent description, "the ideal lattice is distributive" —
this is pure lattice theory: `Ideal (R ⧸ A)` embeds into `Ideal R` as the sublattice of ideals
above `A`, via `Ideal.comap`, which is injective and preserves `⊓` and `⊔`
(`ideal_distrib_of_surjective`).  A sublattice of a distributive lattice is distributive.

Cross-check against DART's *first* description ("`R` localized at each maximal ideal is
uniserial", Jensen's theorem — `distrib_iff_forall_localization_total` in
`DartLean/Slop/Distributive/Arithmetical.lean`): the maximal ideals of `R ⧸ A` are the maximal ideals of `R`
containing `A`, and `(R ⧸ A)_{𝔪/A} ≃ R_𝔪 ⧸ A R_𝔪`, a quotient of a uniserial ring, hence
uniserial — so the two descriptions agree on this metaproperty too.

`MP_4`'s properness hypothesis `A ≠ ⊤` is not needed: the zero ring has a one-element ideal
lattice.  (C. U. Jensen, *Arithmetical rings*, Acta Math. Acad. Sci. Hungar. **17** (1966)
115–123.) -/
@[dart_metaproperty]
theorem MP_4_P_159 : MP_4 P_159 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ A _ h
  obtain ⟨hcomm, hd⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hcommQ : IsMulCommutative A.ringCon.Quotient :=
    A.ringCon.mk'_surjective.isMulCommutative
  refine ⟨hcommQ, ?_⟩
  let _ : CommRing A.ringCon.Quotient := IsMulCommutative.instCommRing
  exact ideal_distrib_of_surjective A.ringCon.mk' A.ringCon.mk'_surjective hd

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_159` is the class of nontrivial rings satisfying two
equation systems (variables numbered in order of quantification, `X 0` outermost): commutativity
and Stephenson's criterion for distributivity. -/
@[dart_metaproperty]
theorem MP_16_P_159 : MP_16 P_159 := by
  refine ⟨{.all (.all (.eqs {X 0 * X 1 - X 1 * X 0})),
    .all (.all (.ex (.ex (.ex (.eqs {X 2 * X 0 - X 3 * X 1, (1 - X 2) * X 1 - X 4 * X 0})))))},
    fun {R} _ _ ↦ ?_⟩
  have key : P_159.left R ↔ (∀ x y : R, x * y = y * x) ∧
      ∀ x y : R, ∃ α, (∃ c, α * x = c * y) ∧ ∃ d, (1 - α) * y = d * x := by
    refine ⟨fun ⟨hc, hd⟩ ↦ ⟨hc.is_comm.comm, fun x y ↦ ?_⟩, fun ⟨hc, hs⟩ ↦ ⟨⟨⟨hc⟩⟩, ?_⟩⟩
    · obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson (R := R) hd x y
      exact ⟨α, ⟨c, h1⟩, ⟨d, h2⟩⟩
    · refine DuoDistributive.distrib_of_exists_mul_mem (R := R) fun x y ↦ ?_
      obtain ⟨α, ⟨c, h1⟩, ⟨d, h2⟩⟩ := hs y x
      exact ⟨α, Ideal.mem_span_singleton'.mpr ⟨c, h1.symm⟩,
        Ideal.mem_span_singleton'.mpr ⟨d, h2.symm⟩⟩
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
