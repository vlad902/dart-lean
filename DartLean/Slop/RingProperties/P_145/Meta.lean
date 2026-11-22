module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_145.Def
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_145` (Goldman domain)

DART records `MP_9` (localization) for `PROP_000145`. `P_1` (commutative) doesn't have `MP_9`
recorded/proved either, so — as flagged in the worklist — this is a genuinely fresh argument, not a
reuse of anything: commutativity alone says nothing about fraction fields, and the whole content is
specific to the Goldman/G-domain condition `Frac(R) = R[u⁻¹]`.

**The mathematics.** If `R` is a Goldman domain via `u`, and `Sm ⊆ R` a multiplicative set with
`Localization Sm` nontrivial (forcing `0 ∉ Sm`, hence `Sm ⊆ R \ {0}`), then `Localization Sm` is
again a Goldman domain, via the *same* element `u` (now viewed inside `Localization Sm`). This is
the classical fact that G-domains localize (Kaplansky, *Commutative Rings*, rev. ed. (1974), the
discussion of G-domains/G-ideals in §1-3). The key point is that `Frac(R) = R[u⁻¹]` already
contains the inverse of *every* nonzero element of `R`, in particular of every `s ∈ Sm`, so
localizing at `Sm` first and then inverting `u` again reaches exactly the same field:
`Frac(Localization Sm) ≅ Frac(R) = (Localization Sm)[u⁻¹]`.

**The proof below is a direct, from-scratch verification** of `IsLocalization
(Submonoid.powers u') (FractionRing R)` (`u'` the image of `u` in `S := Localization Sm`), using an
algebra structure `S → FractionRing R` built by `IsLocalization.lift` (every element of `Sm` is
already inverted in the field `FractionRing R`, since `Sm`'s elements are nonzero, hence
nonzerodivisors of the domain `R`). The three `IsLocalization` fields for the submonoid
`Submonoid.powers u'` are:
* `map_units`: powers of `u'` map to powers of `algebraMap R (FractionRing R) u`, units by
  hypothesis;
* `surj`: transport a `FractionRing R`-surjectivity witness for `powers u` (the hypothesis) along
  the scalar tower;
* `exists_of_eq`: the one substantive step — clear `S`-denominators to reduce an equality in
  `FractionRing R` to one in `R`, apply the hypothesis's `eq_iff_exists` at `powers u` there, then
  push the resulting witness back up and cancel the (nonzero, since `S` is a domain) denominators.

Finally, `FractionRing R` (with this algebra structure) and `FractionRing (Localization Sm)` are
both models of "the fraction field of `S`" (`IsFractionRing.isFractionRing_of_isDomain_of_isLocalization`
gives the former), so `IsLocalization.algEquiv`/`isLocalization_of_algEquiv` transport the fact
proved for `FractionRing R` across to the DART-required, canonical `FractionRing S`. -/

@[dart_metaproperty]
theorem MP_9_P_145 : MP_9 P_145 := by
  dsimp [MP_9, P_145, RingProperty.left]
  intro R _ Sm _ h
  obtain ⟨hcomm, hdom, u, hu, hloc⟩ := h
  have := hdom
  -- `0 ∉ Sm`, from nontriviality of the localization.
  have h0 : (0 : R) ∉ Sm := fun h0mem =>
    not_subsingleton (Localization Sm)
      ((IsLocalization.subsingleton_iff (M := Sm) (S := Localization Sm)).mpr h0mem)
  have hSmnzd : Sm ≤ nonZeroDivisors R := by
    intro s hs
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hz => h0 (hz ▸ hs)
  have hdomS : IsDomain (Localization Sm) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hSmnzd
  set S := Localization Sm with hSdef
  set K := FractionRing R with hKdef
  set u' : S := algebraMap R S u with hu'def
  have hSinj : Function.Injective (algebraMap R S) := IsLocalization.injective S hSmnzd
  have hu' : u' ≠ 0 := by
    intro he
    apply hu
    apply hSinj
    rw [← hu'def, he, map_zero]
  -- The algebra structure `S → K`, since every element of `Sm` is already a unit in the field `K`.
  have hg : ∀ y : Sm, IsUnit (algebraMap R K (y : R)) := fun y =>
    IsLocalization.map_units K (⟨(y : R), hSmnzd y.property⟩ : nonZeroDivisors R)
  let Salg : Algebra S K := (IsLocalization.lift (S := S) hg).toAlgebra
  have hlift_eq : ∀ r : R, algebraMap S K (algebraMap R S r) = algebraMap R K r :=
    IsLocalization.lift_eq (S := S) hg
  have hscalar : IsScalarTower R S K :=
    IsScalarTower.of_algebraMap_eq (fun r => (hlift_eq r).symm)
  -- `IsLocalization (powers u') K`, by hand.
  have hIsLoc : IsLocalization (Submonoid.powers u') K := {
    map_units := by
      rintro ⟨c, hc⟩
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
      have hval : algebraMap S K (u' ^ n) = algebraMap R K (u ^ n) := by
        rw [hu'def, ← map_pow, hlift_eq]
      rw [hval]
      exact IsLocalization.map_units K (⟨u ^ n, n, rfl⟩ : Submonoid.powers u)
    surj := by
      intro z
      obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (M := Submonoid.powers u) (S := K) z
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.property
      refine ⟨⟨algebraMap R S r, ⟨u' ^ n, n, rfl⟩⟩, ?_⟩
      change z * algebraMap S K (u' ^ n) = algebraMap S K (algebraMap R S r)
      have hval : algebraMap S K (u' ^ n) = algebraMap R K (u ^ n) := by
        rw [hu'def, ← map_pow, hlift_eq]
      rw [hval, hn, hlift_eq]
      exact e
    exists_of_eq := by
      rintro x y hxy
      obtain ⟨⟨rx, sx⟩, ex⟩ := IsLocalization.surj Sm x
      obtain ⟨⟨ry, sy⟩, ey⟩ := IsLocalization.surj Sm y
      simp only at ex ey
      have hxyK : algebraMap S K x = algebraMap S K y := hxy
      -- Clear `S`-denominators: an equality of images of `rx * sy` and `ry * sx` in `K`.
      have step1 : algebraMap R K rx * algebraMap R K sy = algebraMap R K ry * algebraMap R K sx := by
        have e1 : algebraMap S K x * algebraMap R K (sx : R) = algebraMap R K rx := by
          have h1 : algebraMap S K (x * algebraMap R S (sx : R)) = algebraMap S K (algebraMap R S rx) :=
            congrArg (algebraMap S K) ex
          simpa only [map_mul, hlift_eq] using h1
        have e2 : algebraMap S K y * algebraMap R K (sy : R) = algebraMap R K ry := by
          have h2 : algebraMap S K (y * algebraMap R S (sy : R)) = algebraMap S K (algebraMap R S ry) :=
            congrArg (algebraMap S K) ey
          simpa only [map_mul, hlift_eq] using h2
        calc algebraMap R K rx * algebraMap R K sy
            = (algebraMap S K x * algebraMap R K sx) * algebraMap R K sy := by rw [e1]
          _ = (algebraMap S K x * algebraMap R K sy) * algebraMap R K sx := by ring
          _ = (algebraMap S K y * algebraMap R K sy) * algebraMap R K sx := by rw [hxyK]
          _ = algebraMap R K ry * algebraMap R K sx := by rw [e2]
      have hcross : algebraMap R K (rx * sy) = algebraMap R K (ry * sx) := by
        rw [map_mul, map_mul]; exact step1
      obtain ⟨c0, hc0⟩ := (IsLocalization.eq_iff_exists (M := Submonoid.powers u) (S := K)).mp hcross
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp c0.property
      have hRlevel : u ^ n * (rx * sy) = u ^ n * (ry * sx) := by rw [hn]; exact hc0
      have hSlevel : u' ^ n * (algebraMap R S rx * algebraMap R S sy)
          = u' ^ n * (algebraMap R S ry * algebraMap R S sx) := by
        have hkey := congrArg (algebraMap R S) hRlevel
        simp only [map_mul, map_pow, ← hu'def] at hkey
        exact hkey
      -- substitute `algebraMap R S rx = x * algebraMap R S sx`, `algebraMap R S ry = y * algebraMap R S sy`
      have hSlevel' : u' ^ n * x * (algebraMap R S sx * algebraMap R S sy)
          = u' ^ n * y * (algebraMap R S sx * algebraMap R S sy) := by
        have hrw1 : algebraMap R S rx = x * algebraMap R S sx := ex.symm
        have hrw2 : algebraMap R S ry = y * algebraMap R S sy := ey.symm
        calc u' ^ n * x * (algebraMap R S sx * algebraMap R S sy)
            = u' ^ n * (x * algebraMap R S sx) * algebraMap R S sy := by ring
          _ = u' ^ n * (algebraMap R S rx) * algebraMap R S sy := by rw [hrw1]
          _ = u' ^ n * (algebraMap R S rx * algebraMap R S sy) := by ring
          _ = u' ^ n * (algebraMap R S ry * algebraMap R S sx) := hSlevel
          _ = u' ^ n * (algebraMap R S ry) * algebraMap R S sx := by ring
          _ = u' ^ n * (y * algebraMap R S sy) * algebraMap R S sx := by rw [hrw2]
          _ = u' ^ n * y * (algebraMap R S sx * algebraMap R S sy) := by ring
      have hsxne : algebraMap R S (sx : R) ≠ 0 := fun he => h0 (by
        have : (sx : R) = 0 := hSinj (by rw [he, map_zero])
        exact this ▸ sx.property)
      have hsyne : algebraMap R S (sy : R) ≠ 0 := fun he => h0 (by
        have : (sy : R) = 0 := hSinj (by rw [he, map_zero])
        exact this ▸ sy.property)
      have hprodne : algebraMap R S (sx : R) * algebraMap R S (sy : R) ≠ 0 :=
        mul_ne_zero hsxne hsyne
      have hfinal : u' ^ n * x = u' ^ n * y := mul_right_cancel₀ hprodne hSlevel'
      exact ⟨⟨u' ^ n, n, rfl⟩, hfinal⟩ }
  -- Transport to the canonical `FractionRing S`.
  have hfrac1 : IsFractionRing S K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Sm S K
  set e : FractionRing S ≃ₐ[S] K := IsLocalization.algEquiv (nonZeroDivisors S) (FractionRing S) K
    with hedef
  have hAway : IsLocalization (Submonoid.powers u') (FractionRing S) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers u') e.symm
  exact ⟨inferInstance, hdomS, u', hu', hAway⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000145`).

`PROP_000145` ("Goldman domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_145.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_145 : MP_10 P_145 := MP_10_of_isMulCommutative P_145 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000145`).

`PROP_000145` ("Goldman domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_145.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_145 : MP_8 P_145 := MP_8_of_isMulCommutative P_145 fun ⟨h, _⟩ ↦ h

end DartLean
