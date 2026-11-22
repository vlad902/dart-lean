module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_126.Def
public import DartLean.Slop.Divisibility.Schreier
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.RingProperties.P_127.Meta
public import DartLean.Slop.Matrix.CornerZero

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_126` (Schreier domain)

DART records exactly one positive metaproperty for `PROP_000126`: `METAPROP_000012` (polynomial
rings), cited to Cohn, *Bezout rings and their subrings*, Math. Proc. Camb. Phil. Soc. **64**
(1968), Theorem 2.7. Morita invariance, matrix rings, subrings, quotients and products are all
recorded as false.
-/

/-- **Polynomial rings.** `R` a Schreier domain `⟹` `R[X]` a Schreier domain (Cohn 1968, Thm 2.7).

The normal-domain (`P_127`) half is free from Mathlib: `IsDomain R[X]` is the standard `Polynomial`
instance and `IsIntegrallyClosed R[X]` is the instance in
`Mathlib.RingTheory.Polynomial.IsIntegral` (which is exactly Cohn's "It is well known that `R[x]`
is again an integrally closed integral domain").

The primality half is Cohn's Theorem 2.7 proper; it is proved in `DartLean.Slop.Divisibility.Schreier` as
`isPrimal_polynomial`, via Kronecker's lemma (`dvd_coeff_mul_coeff_of_C_dvd_mul`, obtained from
Gauss's lemma for valuations plus the description of an integrally closed domain as an intersection
of valuation subrings), Riesz interpolation in a decomposition monoid
(`exists_mul_eq_of_forall_dvd_mul₂`), and a descent from `Frac(R)[X]`, which is a UFD.

Note that *both* halves of `P_126` are
genuinely needed as hypotheses here: by Zafrullah, *On a property of pre-Schreier domains*, Comm.
Algebra **15** (1987), Remark 4.6(1), there is a pre-Schreier domain `D = ℚ + (P)T` that is not
integrally closed with `D[Y]` *not* pre-Schreier. So — unlike `LOG_000294`, where the
integral-closure conjunct of `P_126` turned out to be unused — DART's `PROP_000126`
`METAPROP_000012` record cannot be strengthened to the pre-Schreier property alone. -/
@[dart_metaproperty]
theorem MP_12_P_126 : MP_12 P_126 := by
  dsimp [MP_12, P_126, P_127, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hP127, hprimal⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨hcomm2, hdom, hic⟩ := hP127
  have _ : IsDomain R := hdom
  have _ : IsIntegrallyClosed R := hic
  have _ : DecompositionMonoid R := ⟨fun a b c hbc ↦ by
    obtain ⟨b', c', heq, hb, hc⟩ := hprimal a b c hbc
    exact ⟨b', c', hb, hc, heq⟩⟩
  refine ⟨inferInstance, ⟨inferInstance, inferInstance, inferInstance⟩, ?_⟩
  intro a b c hbc
  obtain ⟨b', c', hb, hc, heq⟩ := isPrimal_polynomial a hbc
  exact ⟨b', c', heq, hb, hc⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000126`).

`PROP_000126` ("Schreier domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_126.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_126 : MP_10 P_126 := MP_10_of_isMulCommutative P_126 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000126`).

`PROP_000126` ("Schreier domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_126.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_126 : MP_8 P_126 := MP_8_of_isMulCommutative P_126 fun ⟨h, _⟩ ↦ h

theorem P_126_qWitness : P_126 QWitness.{u} := by
  refine ⟨inferInstance, ⟨inferInstance, inferInstance, inferInstance⟩, fun a b c habc => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rcases mul_eq_zero.1 (zero_dvd_iff.1 habc) with rfl | rfl
    · exact ⟨0, 1, by ring, dvd_rfl, one_dvd _⟩
    · exact ⟨1, 0, by ring, one_dvd _, dvd_rfl⟩
  · exact ⟨a, 1, by ring, (isUnit_iff_ne_zero.2 ha).dvd, one_dvd _⟩

/-! ### Localizations (`MP_9`) -/

section PrimalLocalization

variable {R : Type u} [CommRing R]

/-- A denominator is invertible: if `w · f m = f r` in `Localization S` (`f = algebraMap`,
`m ∈ S`), then `f r` divides `w`. -/
theorem map_dvd_of_mul_map_eq (S : Submonoid R) {w : Localization S} {r : R} {m : S}
    (h : w * algebraMap R (Localization S) (m : R) = algebraMap R (Localization S) r) :
    algebraMap R (Localization S) r ∣ w :=
  (IsLocalization.map_units (Localization S) m).dvd_mul_right.mp ⟨1, by rw [h, mul_one]⟩

/-- **Primality of elements passes to every localization of a commutative ring.**

This is the "every element is primal" half of a Schreier domain (`PROP_000126`), i.e. Mathlib's
`DecompositionMonoid`, spelled as `P_126/Def.lean` spells it.  No hypothesis on `R` or on `S` is
needed — not even a domain hypothesis, and not `MP_9`'s standing `Nontrivial (Localization S)`.

The proof is *clearing denominators*.  Given `x ∣ y * z` in `S⁻¹R`, write `x = a/s`, `y = b/t`,
`z = c/u`; the denominators are units, so `f a ∣ f b · f c`, and pushing the cofactor's own
denominator through `IsLocalization.eq_iff_exists` turns this into an honest divisibility
`a ∣ (w v b) · c` in `R` for some `w, v ∈ S`.  Primality of `a` in `R` splits `a = b' c'` with
`b' ∣ w v b` and `c' ∣ c`; the units `f w`, `f v` are then discarded and `b'`, `c'` (rescaled by
`1/s`) are the required factors of `x`.

Cohn, *Bezout rings and their subrings*, Math. Proc. Camb. Phil. Soc. **64** (1968) 251–264,
§2 (Schreier domains are closed under localization); Anderson–Anderson–Zafrullah, *Factorization
in integral domains*, J. Pure Appl. Algebra **69** (1990) 1–19, §2. -/
theorem primal_localization (S : Submonoid R)
    (h : ∀ a b c : R, a ∣ b * c → ∃ b' c' : R, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c) :
    ∀ x y z : Localization S, x ∣ y * z →
      ∃ y' z' : Localization S, x = y' * z' ∧ y' ∣ y ∧ z' ∣ z := by
  intro x y z hxyz
  set f := algebraMap R (Localization S) with hf
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj S x
  obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj S y
  obtain ⟨⟨c, u⟩, hc⟩ := IsLocalization.surj S z
  have hs := IsLocalization.map_units (Localization S) s
  -- Step 1: `f a ∣ f b * f c`, since the denominators are units.
  have hfa : f a ∣ f b * f c := by
    rw [← ha, ← hb, ← hc, hs.mul_right_dvd,
      show y * f (t : R) * (z * f (u : R)) = y * z * (f (t : R) * f (u : R)) by ring]
    exact hxyz.mul_right _
  -- Step 2: clear the cofactor's denominator to land back in `R`.
  obtain ⟨q, hq⟩ := hfa
  obtain ⟨⟨d, v⟩, hd⟩ := IsLocalization.surj S q
  have hmap : f (b * c * (v : R)) = f (a * d) := by
    rw [hf] at hq ⊢
    rw [map_mul, map_mul, map_mul, hq, mul_assoc, hd]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp hmap
  have hdvdR : a ∣ ((w : R) * (v : R) * b) * c :=
    ⟨(w : R) * d, by
      calc ((w : R) * (v : R) * b) * c = (w : R) * (b * c * (v : R)) := by ring
        _ = (w : R) * (a * d) := hw
        _ = a * ((w : R) * d) := by ring⟩
  -- Step 3: split in `R` and discard the units `f w`, `f v`.
  obtain ⟨b', c', hbc, hb', hc'⟩ := h a ((w : R) * (v : R) * b) c hdvdR
  have hfb' : f b' ∣ f b := by
    have hmapb : f b' ∣ f (w : R) * f (v : R) * f b := by
      simpa [hf, map_mul] using map_dvd f hb'
    rw [show f (w : R) * f (v : R) * f b = f b * (f (w : R) * f (v : R)) by ring,
      ((IsLocalization.map_units (Localization S) w).mul
        (IsLocalization.map_units (Localization S) v)).dvd_mul_right] at hmapb
    exact hmapb
  have hfc' : f c' ∣ f c := by simpa [hf] using map_dvd f hc'
  -- Step 4: assemble, dividing the first factor by `s`.
  refine ⟨f b' * ((hs.unit⁻¹ : (Localization S)ˣ) : Localization S), f c', ?_, ?_, ?_⟩
  · have hsinv : f (s : R) * ((hs.unit⁻¹ : (Localization S)ˣ) : Localization S) = 1 :=
      hs.mul_val_inv
    calc x = x * (f (s : R) * ((hs.unit⁻¹ : (Localization S)ˣ) : Localization S)) := by
            rw [hsinv, mul_one]
      _ = f a * ((hs.unit⁻¹ : (Localization S)ˣ) : Localization S) := by rw [← mul_assoc, ha]
      _ = f b' * ((hs.unit⁻¹ : (Localization S)ˣ) : Localization S) * f c' := by
            rw [hbc, map_mul]; ring
  · exact (hs.unit⁻¹.isUnit.mul_right_dvd).mpr (hfb'.trans (map_dvd_of_mul_map_eq S hb))
  · exact hfc'.trans (map_dvd_of_mul_map_eq S hc)

end PrimalLocalization

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000126`).

`P_126 = P_127 ∧ "every element is primal"`, and both conjuncts localize:

* `P_127` (normal domain) is the already-proved `MP_9_P_127` (integrally closed domains localize —
  Bourbaki CA V §1 no. 5 Prop. 16; Stacks [00GY](https://stacks.math.columbia.edu/tag/00GY));
* primality is `primal_localization` above, which needs no hypotheses at all.

So a localization of a Schreier domain is a Schreier domain — P. M. Cohn, *Bezout rings and their
subrings*, Math. Proc. Camb. Phil. Soc. **64** (1968) 251–264, §2. -/
@[dart_metaproperty]
theorem MP_9_P_126 : MP_9 P_126 := by
  dsimp [MP_9, P_126, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, h127, hprimal⟩ := h
  exact ⟨inferInstance, MP_9_P_127 S h127, primal_localization S hprimal⟩

end DartLean
