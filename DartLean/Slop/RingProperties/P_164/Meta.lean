module

public import DartLean.RingMetaProperty
public import DartLean.Slop.Valuation.GillLocalization
public import DartLean.Slop.RingProperties.P_164.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.RingProperties.P_76.Meta
public import DartLean.Slop.Completion.AdicCompletionLinearlyCompact
public import DartLean.Slop.RingTheorems.T_531
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_164` ("maximal valuation ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000164`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000164`).

`PROP_000164` ("maximal valuation ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_164.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_164 : MP_10 P_164 := MP_10_of_isMulCommutative P_164 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000164`).

`PROP_000164` ("maximal valuation ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_164.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_164 : MP_8 P_164 := MP_8_of_isMulCommutative P_164 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000164`).

**Gill 1971, Lemma 2 (maximal case): a localization of a maximal valuation ring is a maximal
valuation ring** — D. T. Gill, *Almost maximal valuation rings*, J. London Math. Soc. (2) **4**
(1971) 140–146.  Both clauses of `P_164` localize:

* the uniserial clause via `Kaplansky.preValuationRing_localization` + `Kaplansky.ideal_le_total`
  (the ideals of a valuation ring are totally ordered, and being a valuation ring is preserved);
* `CongruenceSolvable` via `Kaplansky.congruenceSolvable_localization`, whose `[Nontrivial T]`
  hypothesis is exactly `MP_9`'s standing side condition.

Both live in `DartLean/Slop/Valuation/GillLocalization.lean`, written for the FGC classification; this is a
three-line application of them.

**Contrast with `P_171`/`P_174` (maximal / almost maximal *ring*), which are `MP_9`-false.**  Those
were refuted by localizing a complete Noetherian local ring of dimension `≥ 2` so as to open up
infinitely many maximal ideals.  That mechanism cannot run here: the uniserial clause makes `R`
local, a localization of a uniserial ring is uniserial (hence still local), and indeed every
localization of a valuation ring is `R_𝔭` for the largest prime `𝔭` disjoint from `S`, because the
primes are totally ordered.  So the valuation half of DART's "maximal" family behaves *oppositely*
to the general half on this metaproperty. -/
@[dart_metaproperty]
theorem MP_9_P_164 : MP_9 P_164 := by
  dsimp [MP_9, P_164, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, huni, hcong⟩ := h
  have hpv : PreValuationRing R := PreValuationRing.iff_ideal_total.mpr ⟨fun A B ↦ huni A B⟩
  have hpvT : PreValuationRing (Localization S) :=
    Kaplansky.preValuationRing_localization (T := Localization S) S
  exact ⟨inferInstance, fun A B ↦ Kaplansky.ideal_le_total (Localization S) A B,
    Kaplansky.congruenceSolvable_localization (T := Localization S) S hcong⟩

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000164`).

`PROP_000164` is `commutative_only`, so the corner is not a hard object: for a commutative `R` and
any idempotent `e` one has `eRe ≅ R ⧸ (1 - e) ≅ R[e⁻¹] = Localization (Submonoid.powers e)`
(`Corner.commAwayEquiv`).  The gating question is therefore the single one that decides the whole
commutative half of this column — *does the property hold on the zero ring?* — and here it does:
the zero ring has a one-point ideal lattice (uniserial), and `x = 0` solves every system of
congruences.  So `MP_7_of_MP_9_of_isMulCommutative` turns the already-proved `MP_9_P_164` (Gill
1971, Lemma 2) into `MP_7`.

Contrast `MP_7_P_171` / `not_MP_9_P_171`: the *general* maximal-ring family loses `MP_9`
(localization manufactures maximal ideals) but keeps `MP_7`; the *valuation* family keeps both,
because a
uniserial ring is local and every localization of it is again local. -/
@[dart_metaproperty]
theorem MP_7_P_164 : MP_7 P_164 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_164 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_164
  intro R _ hs
  refine ⟨⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩, fun I J ↦ Or.inl ?_, ?_⟩
  · intro x _
    rw [Subsingleton.elim x 0]
    exact J.zero_mem
  · intro ι b r _
    refine ⟨0, fun i ↦ ?_⟩
    rw [Subsingleton.elim (0 - r i) 0]
    exact (b i).zero_mem

/-! ### Products (`MP_5`/`MP_6`) — **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000164`). -/

/-- **Congruence solvability is automatic when every ideal is `⊥` or `⊤`** — in particular for a
field, and for the zero ring.

If some `b i₀ = ⊥` then `x := r i₀` works: for any other index `i` with `b i = ⊥`, pairwise
solvability of `{i₀, i}` produces a `y` equal to both `r i₀` and `r i`, so `r i₀ - r i = 0`; and
the indices with `b i = ⊤` impose nothing.  If no `b i` is `⊥` then all are `⊤` and `x := 0`
works. -/
theorem CongruenceSolvable.of_ideal_eq_bot_or_top {R : Type u} [Ring R]
    (h : ∀ I : Ideal R, I = ⊥ ∨ I = ⊤) : CongruenceSolvable R := by
  classical
  intro ι b r hpair
  by_cases hex : ∃ i, b i = ⊥
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨r i₀, fun i => ?_⟩
    rcases h (b i) with hbi | hbi
    · obtain ⟨y, hy₀, hyi⟩ := hpair i₀ i
      rw [hi₀, Submodule.mem_bot, sub_eq_zero] at hy₀
      rw [hbi, Submodule.mem_bot, sub_eq_zero] at hyi
      rw [hbi, Submodule.mem_bot, sub_eq_zero, ← hy₀, hyi]
    · rw [hbi]; trivial
  · push Not at hex
    refine ⟨0, fun i => ?_⟩
    rcases h (b i) with hbi | hbi
    · exact absurd hbi (hex i)
    · rw [hbi]; trivial

/-- A field has only the ideals `⊥` and `⊤`, which are comparable. -/
theorem P_164_uniserial_qWitness : P_76.left QWitness.{u} := by
  intro I J
  rcases I.eq_bot_or_top with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

/-! ### Quotients (`MP_4`) -/

/-- **`CongruenceSolvable` passes along any surjective ring homomorphism.**

Given a system `x ≡ r i (mod b i)` over `S` and a surjection `f : R →+* S`, pull it back to the
system `x ≡ r' i (mod (b i).comap f)` over `R`, where `f (r' i) = r i`.  Pairwise solvability
lifts (a solution `y` of the `i, j` pair in `S` is `f x` for some `x`, and `f (x - r' i) = y - r i`),
so a simultaneous solution `x` over `R` exists, and `f x` solves the original system.

This is the "quotients of linearly compact rings are linearly compact" half of Kaplansky's
maximality machinery, in its congruence-solvability formulation. -/
theorem CongruenceSolvable.of_surjective {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (h : CongruenceSolvable R) :
    CongruenceSolvable S := by
  classical
  intro ι b r hpair
  choose r' hr' using fun i => hf (r i)
  have hpair' : ∀ i j, ∃ x : R, x - r' i ∈ (b i).comap f ∧ x - r' j ∈ (b j).comap f := by
    intro i j
    obtain ⟨y, hyi, hyj⟩ := hpair i j
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨x, ?_, ?_⟩
    · rw [Ideal.mem_comap, map_sub, hr']; exact hyi
    · rw [Ideal.mem_comap, map_sub, hr']; exact hyj
  obtain ⟨x, hx⟩ := h ι (fun i => (b i).comap f) r' hpair'
  refine ⟨f x, fun i => ?_⟩
  have hi := hx i
  rw [Ideal.mem_comap, map_sub, hr'] at hi
  exact hi

/-- **Quotients (`MP_4`) — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000164`).

A quotient of a maximal valuation ring is a maximal valuation ring.  Both halves of
`PROP_000164` descend along the quotient surjection `I.ringCon.mk'`:

* uniserial (`P_76`) — `MP_4_P_76`, the ideals of `R ⧸ I` are the ideals of `R` above `I`;
* `CongruenceSolvable` — `CongruenceSolvable.of_surjective` above.

This is the classical statement that linear compactness passes to (Hausdorff) quotients; in the
congruence formulation no closedness hypothesis on the ideal is needed, because the ideal
topology of `R ⧸ I` is *defined* by the images of the ideals of `R`.  Kaplansky, *Modules over
Dedekind rings and valuation rings*, Trans. AMS **72** (1952) 327–340, §III; Gill, *Almost
maximal valuation rings*, J. London Math. Soc. (2) **4** (1971) 140–146.

`MP_4`'s properness hypothesis `I ≠ ⊤` is not needed: the zero ring is uniserial and every
congruence system over it is solvable. -/
@[dart_metaproperty]
theorem MP_4_P_164 : MP_4 P_164 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I hI h
  obtain ⟨hcomm, huni, hcs⟩ := h
  exact ⟨I.ringCon.mk'_surjective.isMulCommutative, MP_4_P_76 I hI huni,
    CongruenceSolvable.of_surjective I.ringCon.mk' I.ringCon.mk'_surjective hcs⟩

/-- **`MP_13` (adic completion) is TRUE for `P_164` (maximal valuation ring).**  DaRT-unrecorded.
A maximal valuation ring is linearly compact and a chain ring (`T_531`), so
`R̂ ≅ R ⧸ ⋂ₙ Iⁿ` (`adicCompletionEquivOfP_170`), and both conditions pass to quotients. -/
@[dart_metaproperty]
theorem MP_13_P_164 : MP_13 P_164 := fun {R} _ I _ _ h => by
  have := h.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_164.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨⟨_, h171⟩, ⟨_, h173⟩⟩ := T_531.mpr h
  have e := adicCompletionEquivOfP_170 h171 I
  refine T_531.mp ⟨⟨inferInstance, P_170.well_defined e (P_170_left_quotient h171 _)⟩,
    P_173.well_defined e ⟨inferInstance, DartLean.Kaplansky.preValuationRing_quotient _⟩⟩

end DartLean
