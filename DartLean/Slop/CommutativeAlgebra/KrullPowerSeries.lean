module

public import DartLean.Slop.CommutativeAlgebra.KrullValuationFamily
public import DartLean.Slop.CommutativeAlgebra.RegularLocalUFD
public import DartLean.Slop.RingTheorems.T_394
public import MathlibPRs.PR35561.RingTheory.RegularLocalRing.PowerSeries

/-!
# The power series ring over a Krull domain is a Krull domain

For a Krull domain `A` (`IsKrullDomainPred A`) we exhibit a finite-character defining family of
discrete valuations on `A⟦X⟧` (`KrullFam.IsKrullFamily`), whence `A⟦X⟧` is Krull by
`KrullFam.isKrullDomainPred`.  The family (Bourbaki, *Commutative Algebra* Ch. VII §1 no. 9;
Fossum, *The Divisor Class Group of a Krull Domain*, §1):

* the `X`-adic order `f ↦ ord_X f`;
* for every height-one prime `P` of `A` and every height-one prime `(π)` of the UFD `A_P⟦X⟧`
  other than `(X)`, the `π`-adic multiplicity of the image of `f` in `A_P⟦X⟧`.

`A_P` is a DVR, hence a regular local ring, so `A_P⟦X⟧` is regular local
(`MathlibPRs.PR35561`), hence a UFD (`uniqueFactorizationMonoid_of_isRegularLocalRing`).

* finite character: write `f = X^k g` with `g(0) = a ≠ 0`; for `a ∉ P` the image of `g` is a unit
  of `A_P⟦X⟧`, so only `(X)` can contain `f`; `a` lies in finitely many `P`, and a nonzero element
  of a UFD in finitely many height-one primes;
* defining: if every valuation of `g` is at most that of `f`, then `g ∣ f` in each UFD
  `A_P⟦X⟧` and in `K⟦X⟧`; the quotient in `K⟦X⟧` has all coefficients in every `A_P`, hence
  in `A`.
-/

@[expose] public section

universe u

namespace DartLean

namespace KrullPS

open PowerSeries

/-! ### Multiplicities as `ℕ`-valued valuations -/

section W

variable {B : Type*} [CommRing B]

/-- The `ℕ`-valued multiplicity of `π` in `y` (junk value `0` when infinite). -/
noncomputable def w (π y : B) : ℕ := (emultiplicity π y).toNat

theorem w_mul [IsDomain B] {π : B} (hπ : Prime π) {x y : B} (hx : emultiplicity π x ≠ ⊤)
    (hy : emultiplicity π y ≠ ⊤) : w π (x * y) = w π x + w π y := by
  unfold w
  rw [emultiplicity_mul hπ, ENat.toNat_add hx hy]

theorem w_add {π : B} {x y : B} (hx : emultiplicity π x ≠ ⊤) (hy : emultiplicity π y ≠ ⊤)
    (hxy : emultiplicity π (x + y) ≠ ⊤) : min (w π x) (w π y) ≤ w π (x + y) := by
  unfold w
  have h := min_le_emultiplicity_add (p := π) (a := x) (b := y)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hx
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hy
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hxy
  rw [← hm, ← hn, ← hk] at h ⊢
  simp only [ENat.toNat_natCast]
  rw [min_le_iff] at h ⊢
  exact_mod_cast h

theorem w_le_iff {π : B} {x y : B} (hx : emultiplicity π x ≠ ⊤) (hy : emultiplicity π y ≠ ⊤) :
    w π x ≤ w π y ↔ emultiplicity π x ≤ emultiplicity π y := by
  unfold w
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hx
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hy
  rw [← hm, ← hn]
  simp

theorem dvd_of_w_ne_zero {π y : B} (h : w π y ≠ 0) : π ∣ y := by
  by_contra hd
  apply h
  unfold w
  rw [emultiplicity_eq_zero.mpr hd]
  rfl

end W

/-! ### The `X`-adic order -/

section XOrder

variable {R : Type*} [CommRing R]

theorem emultiplicity_X_ne_top {f : R⟦X⟧} (hf : f ≠ 0) : emultiplicity (X : R⟦X⟧) f ≠ ⊤ := by
  rw [← order_eq_emultiplicity_X]
  exact fun h ↦ hf (order_eq_top.mp h)

theorem X_pow_dvd_map_iff {S : Type*} [CommRing S] {φ : R →+* S} (hφ : Function.Injective φ)
    {f : R⟦X⟧} {n : ℕ} : (X : S⟦X⟧) ^ n ∣ map φ f ↔ (X : R⟦X⟧) ^ n ∣ f := by
  rw [X_pow_dvd_iff, X_pow_dvd_iff]
  refine forall₂_congr fun m _ ↦ ?_
  rw [coeff_map]
  exact ⟨fun h ↦ hφ (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

theorem emultiplicity_X_map {S : Type*} [CommRing S] {φ : R →+* S} (hφ : Function.Injective φ)
    (f : R⟦X⟧) : emultiplicity (X : S⟦X⟧) (map φ f) = emultiplicity (X : R⟦X⟧) f :=
  le_antisymm (emultiplicity_le_emultiplicity_iff.mpr fun _ h ↦ (X_pow_dvd_map_iff hφ).mp h)
    (emultiplicity_le_emultiplicity_iff.mpr fun _ h ↦ (X_pow_dvd_map_iff hφ).mpr h)

end XOrder

/-! ### The index set and the family -/

variable {A : Type u} [CommRing A] [IsDomain A]

/-- Height-one primes of `A`. -/
abbrev HtOne (A : Type u) [CommRing A] := {P : Ideal A // P.IsPrime ∧ P.height = 1}

instance (P : HtOne A) : P.val.IsPrime := P.property.1

/-- `A_P` for a height-one prime `P`. -/
abbrev Loc (P : HtOne A) := Localization.AtPrime P.val

/-- `A⟦X⟧ → A_P⟦X⟧`. -/
noncomputable abbrev iota (P : HtOne A) : A⟦X⟧ →+* (Loc P)⟦X⟧ :=
  PowerSeries.map (algebraMap A (Loc P))

/-- Principal prime ideals of `A_P⟦X⟧` other than `(X)`. -/
abbrev PIdeal (P : HtOne A) :=
  {Q : Ideal (Loc P)⟦X⟧ // ∃ π, Prime π ∧ Q = Ideal.span {π} ∧ (X : (Loc P)⟦X⟧) ∉ Q}

/-- A chosen prime generator. -/
noncomputable def gen {P : HtOne A} (Q : PIdeal P) : (Loc P)⟦X⟧ := Q.property.choose

omit [IsDomain A] in
theorem gen_prime {P : HtOne A} (Q : PIdeal P) : Prime (gen Q) := Q.property.choose_spec.1

omit [IsDomain A] in
theorem gen_span {P : HtOne A} (Q : PIdeal P) : Q.val = Ideal.span {gen Q} := Q.property.choose_spec.2.1

omit [IsDomain A] in
theorem X_notMem {P : HtOne A} (Q : PIdeal P) : (X : (Loc P)⟦X⟧) ∉ Q.val := Q.property.choose_spec.2.2

/-- The index type of the family: `none` is the `X`-adic valuation. -/
abbrev Idx (A : Type u) [CommRing A] := Option (Σ P : HtOne A, PIdeal P)

/-- The family of valuations on `A⟦X⟧`. -/
noncomputable def val : Idx A → A⟦X⟧ → ℕ
  | none, f => w X f
  | some ⟨P, Q⟩, f => w (gen Q) (iota P f)

theorem iota_injective (P : HtOne A) : Function.Injective (iota P) :=
  map_injective _ (IsLocalization.injective (Loc P) P.val.primeCompl_le_nonZeroDivisors)

theorem iota_ne_zero (P : HtOne A) {f : A⟦X⟧} (hf : f ≠ 0) : iota P f ≠ 0 :=
  fun h ↦ hf (iota_injective P (by rw [h, map_zero]))

/-! ### The family for a Krull domain `A` -/

section Krull

variable (hA : IsKrullDomainPred A)
include hA

theorem isDVR_loc (P : HtOne A) : IsDiscreteValuationRing (Loc P) := hA.1 P.val P.property.1 P.property.2

/-- `A_P⟦X⟧` is a UFD: `A_P` is a DVR, hence regular local, so `A_P⟦X⟧` is regular local. -/
theorem ufd (P : HtOne A) : UniqueFactorizationMonoid (Loc P)⟦X⟧ := by
  have := isDVR_loc hA P
  exact uniqueFactorizationMonoid_of_isRegularLocalRing _

theorem emult_gen_ne_top {P : HtOne A} (Q : PIdeal P) {y : (Loc P)⟦X⟧} (hy : y ≠ 0) :
    emultiplicity (gen Q) y ≠ ⊤ := by
  have := ufd hA P
  exact (emultiplicity_lt_top.mpr (FiniteMultiplicity.of_not_isUnit (gen_prime Q).not_isUnit hy)).ne

/-- **Finite character.** -/
theorem finite_support {f : A⟦X⟧} (hf : f ≠ 0) : {i : Idx A | val i f ≠ 0}.Finite := by
  classical
  set k := f.order.toNat with hk
  set g := divXPowOrder f with hg
  have hfg : X ^ k * g = f := X_pow_order_mul_divXPowOrder
  set a := constantCoeff g with ha_def
  have ha : a ≠ 0 := by
    rw [ha_def, hg, constantCoeff_divXPowOrder]
    exact coeff_order hf
  set SP : Set (HtOne A) := {P | a ∈ P.val} with hSPdef
  have hSP : SP.Finite :=
    (Set.Finite.preimage Subtype.val_injective.injOn (hA.2.2 a ha)).subset
      fun P hP ↦ show P.val ∈ {P : Ideal A | P.IsPrime ∧ P.height = 1 ∧ a ∈ P} from
        ⟨P.property.1, P.property.2, hP⟩
  have hSQ : ∀ P : HtOne A, {Q : PIdeal P | gen Q ∣ iota P f}.Finite := by
    intro P
    have := ufd hA P
    refine (Set.Finite.preimage Subtype.val_injective.injOn
      (T_394.finite_height_one_primes (iota_ne_zero P hf))).subset ?_
    intro Q hQ
    have hsp := gen_span Q
    refine ⟨?_, ?_, ?_⟩
    · rw [hsp]; exact (Ideal.span_singleton_prime (gen_prime Q).ne_zero).mpr (gen_prime Q)
    · rw [hsp]; exact T_394.height_span_singleton_of_prime (gen_prime Q)
    · rw [hsp]; exact Ideal.mem_span_singleton.mpr hQ
  refine ((Set.finite_singleton (none : Idx A)).union ((hSP.biUnion fun P _ ↦ (hSQ P).image
    (fun Q ↦ (⟨P, Q⟩ : Σ P : HtOne A, PIdeal P))).image some)).subset ?_
  rintro (_ | ⟨P, Q⟩) hi
  · exact Or.inl rfl
  · right
    have hdvd : gen Q ∣ iota P f := dvd_of_w_ne_zero hi
    refine ⟨⟨P, Q⟩, Set.mem_biUnion (x := P) ?_ ⟨Q, hdvd, rfl⟩, rfl⟩
    by_contra haP
    have hunit : IsUnit (iota P g) := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply]
      exact IsLocalization.map_units (Loc P) (⟨a, haP⟩ : P.val.primeCompl)
    have hXk : gen Q ∣ X ^ k := by
      rw [← hfg, map_mul, map_pow, map_X] at hdvd
      exact hunit.dvd_mul_right.mp hdvd
    exact X_notMem Q ((gen_span Q) ▸
      Ideal.mem_span_singleton.mpr ((gen_prime Q).dvd_of_dvd_pow hXk))

/-- **The family defines `A⟦X⟧`.** -/
theorem dvd_of_le {f g : A⟦X⟧} (hf : f ≠ 0) (hg : g ≠ 0) (h : ∀ i, val i g ≤ val i f) :
    g ∣ f := by
  have hX : emultiplicity (X : A⟦X⟧) g ≤ emultiplicity X f :=
    (w_le_iff (emultiplicity_X_ne_top hg) (emultiplicity_X_ne_top hf)).mp (h none)
  -- divisibility in every `A_P⟦X⟧`
  have hP : ∀ P : HtOne A, iota P g ∣ iota P f := by
    intro P
    have := ufd hA P
    have hinj : Function.Injective (algebraMap A (Loc P)) :=
      IsLocalization.injective (Loc P) P.val.primeCompl_le_nonZeroDivisors
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (iota_ne_zero P hg)]
    intro π hπ
    by_cases hXπ : (X : (Loc P)⟦X⟧) ∈ Ideal.span {π}
    · have hass : Associated π X := hπ.irreducible.associated_of_dvd prime_X.irreducible
        (Ideal.mem_span_singleton.mp hXπ)
      rw [← emultiplicity_eq_of_associated_left hass, ← emultiplicity_eq_of_associated_left hass,
        emultiplicity_X_map hinj, emultiplicity_X_map hinj]
      exact hX
    · let Q : PIdeal P := ⟨Ideal.span {π}, π, hπ, rfl, hXπ⟩
      have hass : Associated π (gen Q) :=
        Ideal.span_singleton_eq_span_singleton.mp (gen_span Q)
      have hi' := (w_le_iff (emult_gen_ne_top hA Q (iota_ne_zero P hg))
        (emult_gen_ne_top hA Q (iota_ne_zero P hf))).mp (h (some ⟨P, Q⟩))
      rwa [emultiplicity_eq_of_associated_left hass, emultiplicity_eq_of_associated_left hass]
        at hi'
  -- divisibility in `K⟦X⟧`
  set K := FractionRing A
  let φK : A⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (algebraMap A K)
  have hKinj : Function.Injective φK := map_injective _ (IsFractionRing.injective A K)
  have hsplit : ∀ y : A⟦X⟧, φK y = X ^ y.order.toNat * φK (divXPowOrder y) := by
    intro y
    conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := y)]
    rw [map_mul, map_pow, map_X]
  obtain ⟨H, hH⟩ : φK g ∣ φK f := by
    rw [hsplit g, hsplit f]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (IsUnit.dvd ?_)
    · rw [order_eq_emultiplicity_X, order_eq_emultiplicity_X]
      exact ENat.toNat_le_toNat hX (emultiplicity_X_ne_top hf)
    · rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_divXPowOrder]
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ coeff_order hg ?_
      exact IsFractionRing.injective A K (by rw [h0, map_zero])
  -- the quotient has coefficients in every `A_P`, hence in `A`
  have hg0 : φK g ≠ 0 := fun h0 ↦ hg (hKinj (by rw [h0, map_zero]))
  have hcoeff : ∀ n, ∃ r : A, algebraMap A K r = coeff n H := by
    intro n
    refine hA.2.1 (coeff n H) fun P hPp hPh ↦ ?_
    let P' : HtOne A := ⟨P, hPp, hPh⟩
    obtain ⟨hPq, hPeq⟩ := hP P'
    let ψ : (Loc P')⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (algebraMap (Loc P') K)
    have hcomp : ∀ y, ψ (iota P' y) = φK y := by
      intro y
      simp only [ψ, φK, iota]
      rw [← RingHom.comp_apply, ← map_comp, ← IsScalarTower.algebraMap_eq]
    have hEq : H = ψ hPq := by
      apply mul_left_cancel₀ hg0
      rw [← hH, ← hcomp, ← hcomp, hPeq, map_mul]
    exact KrullPoly.memAt_of_mem_range ⟨coeff n hPq, by rw [hEq, coeff_map]⟩
  choose r hr using hcoeff
  refine ⟨PowerSeries.mk r, hKinj ?_⟩
  rw [hH, map_mul]
  congr 1
  ext n
  simp [φK, coeff_map, hr]

/-- The family of valuations on `A⟦X⟧` is a finite-character defining family. -/
theorem isKrullFamily_val : KrullFam.IsKrullFamily (val (A := A)) where
  v_mul i a b ha hb := by
    rcases i with _ | ⟨P, Q⟩
    · exact w_mul prime_X (emultiplicity_X_ne_top ha) (emultiplicity_X_ne_top hb)
    · change w (gen Q) (iota P (a * b)) = w (gen Q) (iota P a) + w (gen Q) (iota P b)
      rw [map_mul]
      exact w_mul (gen_prime Q) (emult_gen_ne_top hA Q (iota_ne_zero P ha))
        (emult_gen_ne_top hA Q (iota_ne_zero P hb))
  v_add i a b ha hb hab := by
    rcases i with _ | ⟨P, Q⟩
    · exact w_add (emultiplicity_X_ne_top ha) (emultiplicity_X_ne_top hb)
        (emultiplicity_X_ne_top hab)
    · change min (w (gen Q) (iota P a)) (w (gen Q) (iota P b)) ≤ w (gen Q) (iota P (a + b))
      rw [map_add]
      exact w_add (emult_gen_ne_top hA Q (iota_ne_zero P ha))
        (emult_gen_ne_top hA Q (iota_ne_zero P hb))
        (emult_gen_ne_top hA Q (by rw [← map_add]; exact iota_ne_zero P hab))
  finite ha := finite_support hA ha
  dvd ha hb h := dvd_of_le hA ha hb h

/-- **The power series ring over a Krull domain is a Krull domain.** -/
theorem isKrullDomainPred_powerSeries : IsKrullDomainPred A⟦X⟧ :=
  KrullFam.isKrullDomainPred (isKrullFamily_val hA)

end Krull

end KrullPS

end DartLean
