module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_165.Def
public import DartLean.Slop.RingProperties.P_164.Meta
public import DartLean.Slop.NCAdicCompletion.Uniserial

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_165` ("almost maximal valuation ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000165`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000165`).

`PROP_000165` ("almost maximal valuation ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_165.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_165 : MP_10 P_165 := MP_10_of_isMulCommutative P_165 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000165`).

`PROP_000165` ("almost maximal valuation ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_165.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_165 : MP_8 P_165 := MP_8_of_isMulCommutative P_165 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000165`).

**Gill 1971, Lemma 2 (almost maximal case): a localization of an almost maximal valuation ring is
an almost maximal valuation ring** — D. T. Gill, *Almost maximal valuation rings*, J. London Math.
Soc. (2) **4** (1971) 140–146.  This is `Kaplansky.isAlmostMaximalValuation_localization`
(`DartLean/Slop/Valuation/GillLocalization.lean`), already proved in this repo for the FGC classification and
stated directly in terms of `IsAlmostMaximalValuation`, i.e. `P_165`'s own predicate; the proof
there reduces to the maximal case (`MP_9_P_164`) by observing that a proper quotient of a
localization is a localization of the corresponding proper quotient of the base.

**Contrast with `P_174` (almost maximal *ring*), which is `MP_9`-false** — see `not_MP_9_P_174` and the
`MP_9` note in `P_164/Meta.lean`: the uniserial clause keeps every localization local, so
the "localization manufactures maximal ideals" refutation cannot run in the valuation family. -/
@[dart_metaproperty]
theorem MP_9_P_165 : MP_9 P_165 := by
  dsimp [MP_9, P_165, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hamv⟩ := h
  exact ⟨inferInstance,
    Kaplansky.isAlmostMaximalValuation_localization (T := Localization S) hamv S⟩

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000165`).

Same route as `MP_7_P_164`: `PROP_000165` is `commutative_only`, a commutative corner is the
localization `R[e⁻¹]` (`Corner.commAwayEquiv`), and the property holds on the zero ring — its ideal
lattice is a single point, so it is uniserial, and the "for every **nonzero** ideal `I`" clause is
vacuous there (every ideal of a subsingleton ring is `⊥`).  So the already-proved `MP_9_P_165`
(Gill, *Almost maximal valuation rings*, J. LMS (2) **4** (1971) 140–146, Lemma 2) upgrades to
`MP_7` through `MP_7_of_MP_9_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_7_P_165 : MP_7 P_165 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_165 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_165
  intro R _ hs
  refine ⟨⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩, fun I J ↦ Or.inl ?_, ?_⟩
  · intro x _
    rw [Subsingleton.elim x 0]
    exact J.zero_mem
  · intro I hI
    exact absurd (Submodule.eq_bot_iff I |>.2 fun x _ ↦ Subsingleton.elim _ _) hI

/-! ### Quotients (`MP_4`) -/

/-- **"Almost maximal valuation" passes along any surjective ring homomorphism.**

Both halves descend.  Uniseriality: `Ideal.map f` carries the comparable pullbacks
`I.comap f`, `J.comap f` back onto `I`, `J`.  The quotient clause: a nonzero ideal `J` of `S`
pulls back to a nonzero ideal `J' = J.comap f` of `R` (nonzero because `J = J'.map f`), and
`S ⧸ J` is a quotient of `R` by `J'` — the composite `R →+* S →+* S ⧸ J` is surjective with
kernel exactly `J'`, so `R ⧸ J' ≃+* S ⧸ J` and `CongruenceSolvable` transports along that
isomorphism.

Note this needs **no** properness hypothesis on the kernel of `f`, and in particular it makes
`MP_4` and `MP_7` for `PROP_000165` both immediate. -/
theorem IsAlmostMaximalValuation.of_surjective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (h : IsAlmostMaximalValuation R) :
    IsAlmostMaximalValuation S := by
  refine ⟨fun I J => ?_, fun J hJ => ?_⟩
  · rcases h.1 (I.comap f) (J.comap f) with hle | hle
    · left
      have hm := Ideal.map_mono (f := f) hle
      rwa [Ideal.map_comap_of_surjective _ hf, Ideal.map_comap_of_surjective _ hf] at hm
    · right
      have hm := Ideal.map_mono (f := f) hle
      rwa [Ideal.map_comap_of_surjective _ hf, Ideal.map_comap_of_surjective _ hf] at hm
  · have hmap : Ideal.map f (J.comap f) = J := Ideal.map_comap_of_surjective _ hf J
    have hJ'ne : J.comap f ≠ ⊥ := fun hc => hJ (by rw [← hmap, hc, Ideal.map_bot])
    have hsurj : Function.Surjective ((Ideal.Quotient.mk J).comp f) :=
      Ideal.Quotient.mk_surjective.comp hf
    have hker : RingHom.ker ((Ideal.Quotient.mk J).comp f) = J.comap f := by
      ext x
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
    exact CongruenceSolvable.of_ringEquiv
      ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))
      (h.2 _ hJ'ne)

/-- **Quotients (`MP_4`) — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000165`).

A quotient of an almost maximal valuation ring is an almost maximal valuation ring.  The point
that could have gone wrong is the *iterated* quotient that `MP_4` really asks about: `P_165` is
already a statement about all proper quotients, so `MP_4` needs `(R ⧸ A) ⧸ I` to be a maximal
valuation ring for every nonzero `I`.  The third isomorphism theorem turns that double quotient
into the single quotient `R ⧸ I'` for `I' = I.comap (mk A) ⊇ A`, and `I ≠ ⊥` forces `I' ≠ ⊥`
(if `I' = ⊥` then `I = I'.map (mk A) = ⊥`) — **regardless of whether `A` itself is zero**, which
is where DART's `I ≠ 0` side condition could have bitten.  See
`IsAlmostMaximalValuation.of_surjective`.

`MP_4`'s properness hypothesis `A ≠ ⊤` is not needed.  Gill, *Almost maximal valuation rings*,
J. London Math. Soc. (2) **4** (1971) 140–146. -/
@[dart_metaproperty]
theorem MP_4_P_165 : MP_4 P_165 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ A _ h
  obtain ⟨hcomm, hamv⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hcommQ : IsMulCommutative A.ringCon.Quotient :=
    A.ringCon.mk'_surjective.isMulCommutative
  refine ⟨hcommQ, ?_⟩
  let _ : CommRing A.ringCon.Quotient := IsMulCommutative.instCommRing
  exact IsAlmostMaximalValuation.of_surjective A.ringCon.mk' A.ringCon.mk'_surjective hamv

/-- **`I`-adic completions (`MP_13`) — TRUE.**  DaRT-unrecorded.  If some `Iᴺ = 0` the filtration
stabilizes and `R̂ ≅ R` (`left_completion_of_MP_4_of_pow_stable`).  Otherwise every `Iⁿ ≠ 0`, so
every `R ⧸ Iⁿ` is a maximal valuation ring.  `R̂` is commutative and uniserial (`MP_13_P_76`), so a
nonzero ideal `J` of `R̂`, being comparable with every `Kₙ = ker (R̂ → R ⧸ Iⁿ)` while
`⋂ Kₙ = 0`, contains some `Kₙ` (`NCAdicCompletion.Uniserial.exists_ker_evalRingHom_le`); then
`R̂ ⧸ J` is a quotient of `R̂ ⧸ Kₙ ≅ R ⧸ Iⁿ`, and congruence-solvability passes to quotients.
(No case split on `⋂ Iⁿ`; this is the "almost maximal ⟹ completion maximal" direction of
E. Matlis, *Injective modules over Prüfer rings*, Nagoya Math. J. 15 (1959) 57–69, Thm 9, in the
`I`-adic setting.) -/
@[dart_metaproperty]
theorem MP_13_P_165 : MP_13 P_165 := by
  intro R _ I _ hI hR
  by_cases hnil : ∃ N, I ^ N = ⊥
  · obtain ⟨N, hN⟩ := hnil
    refine left_completion_of_MP_4_of_pow_stable MP_4_P_165 I hI hR N fun n hn ↦ ?_
    rw [hN]
    exact eq_bot_iff.mpr (hN ▸ Ideal.pow_le_pow_right hn)
  push Not at hnil
  obtain ⟨hcomm, h76, hcs⟩ := hR
  have h76' : P_76.left (NCAdicCompletion I R) := MP_13_P_76 I hI h76
  have hc := NCAdicCompletion.Uniserial.isMulCommutative I hcomm
  refine ⟨hc, ?_⟩
  let _ : CommRing (NCAdicCompletion I R) := IsMulCommutative.instCommRing
  refine ⟨h76', fun J hJ ↦ ?_⟩
  obtain ⟨n, hn⟩ := NCAdicCompletion.Uniserial.exists_ker_evalRingHom_le I h76' hJ
  have hK : (I ^ n • ⊤ : Ideal R) ≠ ⊥ := by
    rw [NCAdicCompletion.smul_top_eq_pow]
    exact hnil n
  have hker : ∀ x : NCAdicCompletion I R, x.val n = 0 → x ∈ J := fun x hx ↦
    hn (RingHom.mem_ker.mpr hx)
  let f : R →+* NCAdicCompletion I R ⧸ J :=
    (Ideal.Quotient.mk J).comp (NCAdicCompletion.ofRingHom I)
  have hf : ∀ a ∈ (I ^ n • ⊤ : Ideal R), f a = 0 := fun a ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hker _ (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
  let g := Ideal.Quotient.lift (I ^ n • ⊤ : Ideal R) f hf
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    change Ideal.Quotient.mk J (NCAdicCompletion.ofRingHom I r) = Ideal.Quotient.mk J x
    refine Ideal.Quotient.eq.mpr (hker _ ?_)
    rw [NCAdicCompletion.val_sub_apply, ← hr]
    exact sub_self _
  exact CongruenceSolvable.of_surjective g hg (hcs _ hK)


end DartLean
