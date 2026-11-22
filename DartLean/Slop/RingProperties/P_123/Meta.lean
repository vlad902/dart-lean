module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_123` (GCD domain)

DART records exactly one positive metaproperty for `PROP_000123`: `METAPROP_000012`
(polynomial rings). Morita invariance, matrix rings, subrings, quotients and (finite or arbitrary)
products are all recorded as false.
-/

/-- **Polynomial rings.** `R` a GCD domain `⟹` `R[X]` a GCD domain. This is Gauss's theorem, proved
via the content/primitive-part decomposition and Gauss's lemma on primitive polynomials (see e.g.
Gilmer, *Multiplicative Ideal Theory*, §34). Mathlib has it in
`Mathlib.RingTheory.Polynomial.Content`: the `NormalizedGCDMonoid R[X]` construction
`Polynomial.normalizedGcdMonoid` is built from `Polynomial.exists_primitive_lcm_of_isPrimitive`,
and the un-normalized `instance [IsGCDMonoid R] : IsGCDMonoid R[X]` is derived from it by
`Classical.arbitrary`-choosing a normalization on `R` — which is exactly the `GCDMonoid` ⟶
`NormalizedGCDMonoid` gap, and is why the instance is noncomputable. Note `IsGCDMonoid` in this
Mathlib already bundles `IsCancelMulZero`, so no domain hypothesis has to be threaded separately;
`IsDomain R[X]` is the standard `Polynomial` instance. This closes by instance search. -/
@[dart_metaproperty]
theorem MP_12_P_123 : MP_12 P_123 := by
  dsimp [MP_12, P_123, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hdom, hgcd⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000123`).

`PROP_000123` ("GCD domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_123.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_123 : MP_10 P_123 := MP_10_of_isMulCommutative P_123 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000123`).

`PROP_000123` ("GCD domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_123.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_123 : MP_8 P_123 := MP_8_of_isMulCommutative P_123 fun ⟨h, _⟩ ↦ h

/-- **Divisibility descends along an injective localization map, up to a denominator.**
If `f : R → S⁻¹R` is injective (e.g. `R` a domain and `0 ∉ S`) and `f a ∣ f b`, then `a ∣ b·v`
for some `v ∈ S`: clear the denominator of the witness quotient and use injectivity. -/
theorem dvd_mul_mem_of_map_dvd_map {R : Type u} [CommRing R] (S : Submonoid R)
    (hinj : Function.Injective (algebraMap R (Localization S))) {a b : R}
    (h : algebraMap R (Localization S) a ∣ algebraMap R (Localization S) b) :
    ∃ v : S, a ∣ b * (v : R) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨⟨w₀, v⟩, hwv⟩ := IsLocalization.surj S w
  refine ⟨v, w₀, hinj ?_⟩
  rw [map_mul, map_mul, hw, mul_assoc, hwv]

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000123`).

"A localization of a GCD domain is a GCD domain", with the *same* gcds: Gilmer,
*Multiplicative Ideal Theory*, §16; Anderson, *GCD domains, Gauss\' lemma, and contents of
polynomials*, §1; Kaplansky, *Commutative Rings*, §III.2.

The proof, via `isGCDMonoid_iff_exists_gcd`: write `x · f s = f a` and `y · f t = f b`
(`IsLocalization.surj`), so `x ~ f a` and `y ~ f b` since `f s`, `f t` are units.  Then
`f (gcd a b)` is a gcd of `x` and `y` in `S⁻¹R`:

* it divides both, because `gcd a b ∣ a` and `gcd a b ∣ b` in `R`;
* conversely, if `d ∣ x` and `d ∣ y`, write `d ~ f d₀`; clearing denominators
  (`dvd_mul_mem_of_map_dvd_map`, which needs `f` injective, i.e. `0 ∉ S`) gives `d₀ ∣ a·v` and
  `d₀ ∣ b·v\'` in `R`, hence `d₀ ∣ gcd (V·a) (V·b)` for `V = v v\'`, which by `gcd_mul_left'` is
  associated to `V · gcd a b`; pushing forward, `f V` is a unit, so `d ∣ f (gcd a b)`.

`MP_9`\'s `Nontrivial (Localization S)` side condition **is** used, twice: it gives `0 ∉ S`, hence
`S ≤ nonZeroDivisors R`, hence both `IsDomain (S⁻¹R)` and injectivity of `f`. -/
@[dart_metaproperty]
theorem MP_9_P_123 : MP_9 P_123 := by
  dsimp [MP_9, P_123, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hdom, hgcd⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsDomain R := hdom
  have hS : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have hinj : Function.Injective (algebraMap R (Localization S)) :=
    IsLocalization.injective (Localization S) hS
  have hdomT : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  refine ⟨inferInstance, hdomT, ?_⟩
  obtain ⟨inst⟩ := hgcd
  let _ := inst
  rw [isGCDMonoid_iff_exists_gcd]
  refine ⟨inferInstance, fun x y => ?_⟩
  obtain ⟨⟨a, s⟩, hxa⟩ := IsLocalization.surj S x
  obtain ⟨⟨b, t⟩, hyb⟩ := IsLocalization.surj S y
  have hax : Associated (algebraMap R (Localization S) a) x :=
    hxa ▸ associated_mul_unit_left x _ (IsLocalization.map_units (Localization S) s)
  have hby : Associated (algebraMap R (Localization S) b) y :=
    hyb ▸ associated_mul_unit_left y _ (IsLocalization.map_units (Localization S) t)
  refine ⟨algebraMap R (Localization S) (gcd a b), fun d => ?_⟩
  constructor
  · rintro ⟨hdx, hdy⟩
    obtain ⟨⟨d₀, u⟩, hdu⟩ := IsLocalization.surj S d
    have hdd : Associated (algebraMap R (Localization S) d₀) d :=
      hdu ▸ associated_mul_unit_left d _ (IsLocalization.map_units (Localization S) u)
    obtain ⟨v, hv⟩ :=
      dvd_mul_mem_of_map_dvd_map S hinj (hax.dvd_iff_dvd_right.mpr (hdd.dvd.trans hdx))
    obtain ⟨v', hv'⟩ :=
      dvd_mul_mem_of_map_dvd_map S hinj (hby.dvd_iff_dvd_right.mpr (hdd.dvd.trans hdy))
    have hVa : d₀ ∣ ((v : R) * (v' : R)) * a := by
      have h' := hv.mul_right (v' : R)
      rwa [show a * (v : R) * (v' : R) = ((v : R) * (v' : R)) * a by ring] at h'
    have hVb : d₀ ∣ ((v : R) * (v' : R)) * b := by
      have h' := hv'.mul_right (v : R)
      rwa [show b * (v' : R) * (v : R) = ((v : R) * (v' : R)) * b by ring] at h'
    have hVg : d₀ ∣ ((v : R) * (v' : R)) * gcd a b :=
      (gcd_mul_left' ((v : R) * (v' : R)) a b).dvd_iff_dvd_right.mp (dvd_gcd hVa hVb)
    have hunitV : IsUnit (algebraMap R (Localization S) ((v : R) * (v' : R))) := by
      rw [map_mul]
      exact (IsLocalization.map_units (Localization S) v).mul
        (IsLocalization.map_units (Localization S) v')
    have hmapped := map_dvd (algebraMap R (Localization S)) hVg
    rw [map_mul] at hmapped
    exact hdd.symm.dvd.trans
      ((associated_unit_mul_left _ _ hunitV).dvd_iff_dvd_right.mp hmapped)
  · intro hd
    exact ⟨hd.trans (hax.dvd_iff_dvd_right.mp
        (map_dvd (algebraMap R (Localization S)) (gcd_dvd_left a b))),
      hd.trans (hby.dvd_iff_dvd_right.mp
        (map_dvd (algebraMap R (Localization S)) (gcd_dvd_right a b)))⟩

theorem P_123_qWitness : P_123 QWitness.{u} := by dsimp [P_123]; exact ⟨inferInstance, inferInstance, inferInstance⟩

end DartLean
