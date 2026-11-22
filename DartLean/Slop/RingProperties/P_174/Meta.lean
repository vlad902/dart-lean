module

public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.RingProperties.P_171.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_174` ("almost maximal ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000174`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000174`).

`PROP_000174` ("almost maximal ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_174.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_174 : MP_10 P_174 := MP_10_of_isMulCommutative P_174 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000174`).

`PROP_000174` ("almost maximal ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_174.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_174 : MP_8 P_174 := MP_8_of_isMulCommutative P_174 fun ⟨h, _⟩ ↦ h

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000174`).

For a commutative `R` the corner `eRe` is the quotient `R ⧸ (1 - e)`
(`Corner.commQuotientEquiv`), and "almost maximal" passes to **arbitrary** quotients, with no
properness hypothesis, for a purely bookkeeping reason: an ideal `I'` of `R ⧸ J` is
`I = I'.comap (mk J)` pushed forward, `I` automatically contains `J`, and

* `I' ≠ ⊥` forces `I ≠ ⊥` (if `I = ⊥` then `I' = I.map (mk J) = ⊥`) — **regardless of whether
  `J` itself is zero**, which is the only point where DART's `I ≠ 0` side condition could have
  caused trouble;
* `(R ⧸ J) ⧸ I' ≃+* R ⧸ I` (`DoubleQuot.quotQuotEquivQuotOfLE`), so the maximal-ring conclusion
  `P_171 (R ⧸ I)` supplied by the hypothesis transports.

Hence `MP_7_of_quotient_of_isMulCommutative` applies.  The degenerate `e = 0` corner is the zero
ring, where the only ideal is `⊥ = ⊤`, so the hypothesis `I ≠ ⊥` is never satisfiable and the
property holds vacuously.  Warfield, *Decomposability of finitely presented modules*, Proc. AMS
**25** (1970) 167–172; Gill, *Almost maximal valuation rings*, J. LMS **4** (1971) 140–146. -/
@[dart_metaproperty]
theorem MP_7_P_174 : MP_7 P_174 := by
  refine MP_7_of_quotient_of_isMulCommutative P_174 (fun ⟨h, _⟩ ↦ h) ?_
  intro R _ J h
  obtain ⟨hcomm, hq⟩ := h
  refine ⟨inferInstance, ?_⟩
  intro I' hI'
  set I : Ideal R := I'.comap (Ideal.Quotient.mk J) with hIdef
  have hle : J ≤ I := fun a ha ↦ by
    have h0 : Ideal.Quotient.mk J a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change Ideal.Quotient.mk J a ∈ I'
    rw [h0]
    exact I'.zero_mem
  have hmap : Ideal.map (Ideal.Quotient.mk J) I = I' :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I'
  have hIne : I ≠ ⊥ := fun hc ↦ hI' (by rw [← hmap, hc, Ideal.map_bot])
  have e : ((R ⧸ J) ⧸ I') ≃+* (R ⧸ I) := by
    rw [← hmap]
    exact DoubleQuot.quotQuotEquivQuotOfLE hle
  exact P_171.well_defined e.symm (hq I hIne)

/-! ### Products (`MP_5`, `MP_6`) — **REFUTED already at two factors**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000174`).

The witness is `ℤ × ℤ`.  `ℤ` **is** almost maximal: every quotient `ℤ ⧸ I` by a nonzero ideal is
finite, and a finite ring is linearly compact (`P_170_of_finite`).  But `ℤ × ℤ` is **not**: the
kernel of the first projection is a nonzero ideal whose quotient is `ℤ` itself, and `ℤ` is not
linearly compact (`not_P_170_intWitness` — the `2`-adic system `x ≡ (4^k - 1)/3 (mod 2^k)` is
finitely solvable with no integer solution).

The precise obstruction: `P_174` for a product `R × S` demands `P_171` of
`(R × S) ⧸ (I × J)` for **every** nonzero `I × J`, and `I = ⊥`, `J = ⊤` is allowed.  That quotient
is `R` itself, so `P_174 (R × S) → P_171 R`.  In other words `P_174` is only product-stable on the
subclass of rings that are already maximal, which is strictly smaller — `MP_5` is false as stated.
-/

/-- **`ℤ` is almost maximal.**  A nonzero ideal of `ℤ` is `nℤ` with `n ≠ 0`, so the quotient is
`ZMod |n|`, which is finite; and a finite ring is linearly compact (`P_170_of_finite`). -/
theorem P_174_intWitness : P_174.left IntWitness.{u} := by
  refine ⟨inferInstance, ?_⟩
  intro I hI
  have hfin : Finite (IntWitness.{u} ⧸ I) := finite_quotient_intWitness I hI
  exact ⟨inferInstance, P_170_of_finite⟩

/-! ### Quotients (`MP_4`) -/

/-- **"Almost maximal" passes along any surjective ring homomorphism.**

A nonzero ideal `J` of `S` pulls back to a nonzero ideal `J' = J.comap f` of `R` (nonzero because
`J = J'.map f`), and the composite `R →+* S →+* S ⧸ J` is surjective with kernel exactly `J'`, so
`R ⧸ J' ≃+* S ⧸ J` and the maximal-ring conclusion `P_171` transports along that isomorphism.

This is the surjective-image version of the argument already used inside `MP_7_P_174`; no
properness hypothesis on `ker f` is needed. -/
theorem P_174_quotients_of_surjective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (h : ∀ I : Ideal R, I ≠ ⊥ → P_171 (R ⧸ I)) (J : Ideal S) (hJ : J ≠ ⊥) : P_171 (S ⧸ J) := by
  have hmap : Ideal.map f (J.comap f) = J := Ideal.map_comap_of_surjective _ hf J
  have hJ'ne : J.comap f ≠ ⊥ := fun hc => hJ (by rw [← hmap, hc, Ideal.map_bot])
  have hsurj : Function.Surjective ((Ideal.Quotient.mk J).comp f) :=
    Ideal.Quotient.mk_surjective.comp hf
  have hker : RingHom.ker ((Ideal.Quotient.mk J).comp f) = J.comap f := by
    ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
  exact P_171.well_defined
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))
    (h _ hJ'ne)

/-- **Quotients (`MP_4`) — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000174`).

A quotient of an almost maximal ring is an almost maximal ring.  As for `P_165`, the content is
that the *iterated* quotient `(R ⧸ A) ⧸ I` is again a single quotient `R ⧸ I'` of `R`, with
`I' = I.comap (mk A)` nonzero as soon as `I` is — independently of whether `A = ⊥`, which is the
only place DART's `I ≠ 0` side condition could have caused trouble.  See
`P_174_quotients_of_surjective`.

`MP_4`'s properness hypothesis `A ≠ ⊤` is not needed.  Warfield, *Decomposability of finitely
presented modules*, Proc. AMS **25** (1970) 167–172; Gill, *Almost maximal valuation rings*,
J. London Math. Soc. (2) **4** (1971) 140–146. -/
@[dart_metaproperty]
theorem MP_4_P_174 : MP_4 P_174 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ A _ h
  obtain ⟨hcomm, hq⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hcommQ : IsMulCommutative A.ringCon.Quotient :=
    A.ringCon.mk'_surjective.isMulCommutative
  refine ⟨hcommQ, ?_⟩
  let _ : CommRing A.ringCon.Quotient := IsMulCommutative.instCommRing
  exact P_174_quotients_of_surjective A.ringCon.mk' A.ringCon.mk'_surjective hq

/-! ### Polynomial rings (`METAPROP_000012`) and power series rings (`METAPROP_000014`) —
**REFUTED**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000174`).  Both are **false**, and the obstruction is structural rather than
witness-specific:

> `R[X] ⧸ (X) ≅ R` and `R⟦X⟧ ⧸ (X) ≅ R`, and `(X) ≠ 0`, so
> **`P_174 R[X] → P_171 R` and `P_174 R⟦X⟧ → P_171 R`**.

That is, `MP_12`/`MP_14` for "almost maximal" would force *almost maximal ⟹ maximal*, collapsing
`PROP_000174` into `PROP_000171`.  The two differ (`T_537` and DART's own ring table record rings
that are almost maximal but not maximal), and the cheapest separator is already in this repo:
`ℤ` is almost maximal (`P_174_intWitness`: every proper quotient is finite, hence linearly
compact) but not linearly compact (`not_P_170_intWitness`: the `2`-adic system
`x ≡ (4ᵏ - 1)/3 (mod 2ᵏ)` is finitely solvable with no integer solution).  So `ℤ[X]` and `ℤ⟦X⟧`
are not almost maximal, although `ℤ` is.

Same shape as the `MP_5`/`MP_6` refutation above (there the offending quotient was a coordinate
projection, here it is the "constant term" projection), and it is the general reason a
"every proper quotient is `Q`" property is essentially never stable under polynomial or power
series extension: the new variable manufactures a nonzero ideal whose quotient is the *original*
ring.  Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90;
Brandal, *Almost maximal integral domains and finitely generated modules*, Trans. AMS **183**
(1973) 203–222. -/

/-- **Engine.**  If `S` surjects onto `B` with nonzero kernel and `B` is not a maximal ring, then
`S` is not almost maximal.  (`P_174` applied to the kernel, then `P_171` transported along
`S ⧸ ker ≅ B`.) -/
theorem not_P_174_of_surjective {S B : Type u} [CommRing S] [CommRing B] (π : S →+* B)
    (hπ : Function.Surjective π) (hker : RingHom.ker π ≠ ⊥) (hB : ¬ P_171.left B) :
    ¬ P_174.left S := by
  rintro ⟨hcomm, hq⟩
  exact hB (P_171.well_defined (RingHom.quotientKerEquivOfSurjective hπ) (hq _ hker))

/-- `ℤ[X]` is not almost maximal: `ℤ[X] ⧸ (X) ≅ ℤ`, which is not linearly compact. -/
theorem not_P_174_polynomial_intWitness : ¬ P_174.left (Polynomial IntWitness.{u}) := by
  refine not_P_174_of_surjective (Polynomial.evalRingHom (0 : IntWitness.{u}))
    (fun r => ⟨Polynomial.C r, by simp⟩) (fun hbot => ?_) not_P_171_intWitness
  have hX : (Polynomial.X : Polynomial IntWitness.{u}) ∈
      RingHom.ker (Polynomial.evalRingHom (0 : IntWitness.{u})) := by simp [RingHom.mem_ker]
  rw [hbot, Ideal.mem_bot] at hX
  exact Polynomial.X_ne_zero hX

/-- `ℤ⟦X⟧` is not almost maximal: `ℤ⟦X⟧ ⧸ (X) ≅ ℤ`, which is not linearly compact. -/
theorem not_P_174_powerSeries_intWitness : ¬ P_174.left (PowerSeries IntWitness.{u}) := by
  refine not_P_174_of_surjective (PowerSeries.constantCoeff (R := IntWitness.{u}))
    (fun r => ⟨PowerSeries.C r, by simp⟩) (fun hbot => ?_) not_P_171_intWitness
  have hX : (PowerSeries.X : PowerSeries IntWitness.{u}) ∈
      RingHom.ker (PowerSeries.constantCoeff (R := IntWitness.{u})) := by simp [RingHom.mem_ker]
  rw [hbot, Ideal.mem_bot] at hX
  exact PowerSeries.X_ne_zero hX

end DartLean
