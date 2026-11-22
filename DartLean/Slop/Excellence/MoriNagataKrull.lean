module

public import DartLean.Slop.Excellence.MoriNagataDepth
public import DartLean.Slop.CommutativeAlgebra.NishimuraKrull

@[expose] public section

/-! # The Mori–Nagata theorem: the normalization of a Noetherian domain is a Krull domain

**Mori–Nagata** (Nagata, *Local Rings* (1962), (33.10); Huneke–Swanson, *Integral Closure of Ideals,
Rings, and Modules*, Theorem 4.10.5): if `B` is a Noetherian domain with fraction field `K`, the
integral closure `B'` of `B` in `K` is a Krull domain (`isKrullDomainPred_integralClosure`).

Proof: a finite-character defining family of discrete valuations on `B'`
(`KrullFam.isKrullDomainPred`).  The family is indexed by pairs `(p, P)` with `p` a prime of `B` and
`P` a minimal prime of the completion `Â_p` of `A = B_p` whose normalization `N_P` of `Â_p ⧸ P` is a
DVR; the valuation is that of `N_P`, via `B' → A' → N_P` (`toNormQuot`).

* *Defining* (`isIntegral_div_of_local`, then induction on `ht p`): if `v(b) ≤ v(a)` for the whole
  family, then `a / b` is integral over every `B_p`.  At `p`, by the local Mori–Nagata description
  `A' = K ∩ ⋂_P N_P` (`isIntegral_of_forall_minimalPrimes_localCompletion`) it suffices that
  `b ∣ a` in every `N_P`, which is checked at the associated primes `𝔔` of `N_P ⧸ b N_P`: if `𝔔` is
  the maximal ideal (`N_P` is local, `DartLean/Slop/Excellence/MoriNagataDepth.lean`), `N_P` is a DVR (Stacks 031T) and
  `(p, P)` is in the family; otherwise `𝔔` lies over a prime `q ⊊ p` and induction applies.
* *Finite character*: if `v_{(p,P)}(x) > 0` for `0 ≠ x ∈ B`, then `dim Â_p ⧸ P = 1`, so
  `depth B_p ≤ 1` and `p ∈ Ass(B ⧸ xB)` (`maximalIdeal_mem_associatedPrimes_of_minimalPrimes`),
  a finite set; each `Â_p` has finitely many minimal primes.

**Elaboration-performance notes** (the first version of this file took > 15 minutes and did not
finish):
* The instance search for `IsDomain (NormQuot P)` took ~80 s; `isDomain_normQuot` gives it
  directly.
* Storing the proof `IsDiscreteValuationRing (NormQuot P)` inside the index type and then using it
  as the instance of `DVRVal.val` made kernel checking of the definition hang.  The family
  therefore has index `Σ p, minimalPrimes (Â_p)`, and the valuation is `normVal`, which tests the
  DVR property by `dite`.
* A `rw`/`exact` whose unification has to see through the projections `i.1`, `i.2` of an
  index `i : MNIndex B` into `localCompletion (Localization.AtPrime _)` types times out.
  Destructure `i` first (`obtain ⟨⟨p, hp⟩, ⟨P, hP⟩⟩ := i`), pass `P, hP` explicitly, and put the
  valuation arithmetic in the `Local` section (`normVal_mul`, `normVal_add`, …), where the types
  are variables and unification is cheap.
-/

namespace DartLean

universe u

open IsLocalRing
open scoped nonZeroDivisors

section Local

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]

local notation "Â" => localCompletion A

/-- The normalization `N_P` of `Â ⧸ P`. -/
abbrev NormQuot (P : Ideal Â) [P.IsPrime] : Type u :=
  integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))

instance isDomain_normQuot (P : Ideal Â) [P.IsPrime] : IsDomain (NormQuot P) :=
  inferInstanceAs (IsDomain (integralClosure (Â ⧸ P) (FractionRing (Â ⧸ P))))

instance isNoetherianRing_normQuot (P : Ideal Â) [P.IsPrime] : IsNoetherianRing (NormQuot P) :=
  IsNoetherianRing.of_finite (Â ⧸ P) _

instance isIntegrallyClosed_normQuot (P : Ideal Â) [P.IsPrime] :
    IsIntegrallyClosed (NormQuot P) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing (Â ⧸ P))

/-- A local domain whose localization at the maximal ideal is a DVR is a DVR. -/
private theorem isDiscreteValuationRing_of_atPrime_maximalIdeal {S : Type u} [CommRing S]
    [IsDomain S] [IsLocalRing S]
    (h : IsDiscreteValuationRing (Localization.AtPrime (maximalIdeal S))) :
    IsDiscreteValuationRing S :=
  let e : S ≃ₐ[S] Localization.AtPrime (maximalIdeal S) :=
    IsLocalization.atUnits _ (maximalIdeal S).primeCompl fun y hy =>
      (IsUnit.mem_submonoid_iff y).mpr (IsLocalRing.notMem_maximalIdeal.mp hy)
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

omit [IsDomain A] in
/-- If the maximal ideal of `N_P` is associated to some `N_P ⧸ tN_P`, then `N_P` is a DVR. -/
theorem isDiscreteValuationRing_normQuot_of_mem (P : Ideal Â) [P.IsPrime] {t : NormQuot P}
    (ht : t ≠ 0) (h : maximalIdeal (NormQuot P) ∈
      associatedPrimes (NormQuot P) (NormQuot P ⧸ Ideal.span {t})) :
    IsDiscreteValuationRing (NormQuot P) :=
  isDiscreteValuationRing_of_atPrime_maximalIdeal
    (isDiscreteValuationRing_localization_of_mem_associatedPrimes ht _ h)

open Classical in
/-- The valuation of `N_P` when it is a DVR (and `0` otherwise). -/
noncomputable def normVal (P : Ideal Â) [P.IsPrime] (z : NormQuot P) : ℕ :=
  if h : IsDiscreteValuationRing (NormQuot P) then
    @DVRVal.val _ _ _ _ _ h (RingHom.id (NormQuot P)) z
  else 0

omit [IsDomain A] [IsNoetherianRing A] in
theorem normVal_eq (P : Ideal Â) [P.IsPrime] [h : IsDiscreteValuationRing (NormQuot P)]
    (z : NormQuot P) : normVal P z = DVRVal.val (RingHom.id (NormQuot P)) z := by
  simp [normVal, h]

omit [IsDomain A] [IsNoetherianRing A] in
theorem normVal_eq_zero_of_not (P : Ideal Â) [P.IsPrime]
    (h : ¬ IsDiscreteValuationRing (NormQuot P)) (z : NormQuot P) : normVal P z = 0 := by
  simp [normVal, h]

omit [IsDomain A] [IsNoetherianRing A] in
theorem normVal_mul (P : Ideal Â) [P.IsPrime] {a b : NormQuot P} (ha : a ≠ 0) (hb : b ≠ 0) :
    normVal P (a * b) = normVal P a + normVal P b := by
  by_cases h : IsDiscreteValuationRing (NormQuot P)
  · rw [normVal_eq, normVal_eq, normVal_eq]
    exact DVRVal.val_mul (RingHom.id _) ha hb
  · rw [normVal_eq_zero_of_not P h, normVal_eq_zero_of_not P h, normVal_eq_zero_of_not P h]

omit [IsDomain A] [IsNoetherianRing A] in
theorem normVal_add (P : Ideal Â) [P.IsPrime] {a b : NormQuot P} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) : min (normVal P a) (normVal P b) ≤ normVal P (a + b) := by
  by_cases h : IsDiscreteValuationRing (NormQuot P)
  · rw [normVal_eq, normVal_eq, normVal_eq]
    exact DVRVal.val_add (RingHom.id _) ha hb hab
  · rw [normVal_eq_zero_of_not P h, normVal_eq_zero_of_not P h, normVal_eq_zero_of_not P h,
      min_self]

omit [IsDomain A] [IsNoetherianRing A] in
theorem dvd_of_normVal_le (P : Ideal Â) [P.IsPrime] [IsDiscreteValuationRing (NormQuot P)]
    {a b : NormQuot P} (ha : a ≠ 0) (hb : b ≠ 0) (h : normVal P b ≤ normVal P a) : b ∣ a := by
  rw [normVal_eq, normVal_eq] at h
  exact (DVRVal.val_le_iff_dvd (RingHom.id _) ha hb).mp h

omit [IsDomain A] [IsNoetherianRing A] in
theorem isDiscreteValuationRing_of_normVal_ne_zero (P : Ideal Â) [P.IsPrime] {a : NormQuot P}
    (h : normVal P a ≠ 0) : IsDiscreteValuationRing (NormQuot P) := by
  by_contra hn
  exact h (normVal_eq_zero_of_not P hn a)

omit [IsDomain A] [IsNoetherianRing A] in
theorem not_isUnit_of_normVal_ne_zero (P : Ideal Â) [P.IsPrime] {a : NormQuot P} (ha : a ≠ 0)
    (h : normVal P a ≠ 0) : ¬ IsUnit a := fun hu => by
  have := isDiscreteValuationRing_of_normVal_ne_zero P h
  rw [normVal_eq] at h
  exact h ((DVRVal.val_eq_zero_iff (RingHom.id _) ha).mpr hu)

variable {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]

theorem toNormQuot_ne_zero (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â)
    {y : integralClosure A K} (hy : y ≠ 0) : toNormQuot P hP y ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  rw [coe_toNormQuot, ZeroMemClass.coe_zero] at h'
  exact hy (Subtype.ext ((map_eq_zero_iff _ (toFracQuot K P hP).toRingHom.injective).mp h'))

private theorem normVal_toNormQuot_mul (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â)
    {x y z : integralClosure A K} (hz : z = x * y) (hx : x ≠ 0) (hy : y ≠ 0) :
    normVal P (toNormQuot P hP z) =
      normVal P (toNormQuot P hP x) + normVal P (toNormQuot P hP y) := by
  rw [hz, map_mul]
  exact normVal_mul P (toNormQuot_ne_zero P hP hx) (toNormQuot_ne_zero P hP hy)

private theorem normVal_toNormQuot_add (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â)
    {x y z : integralClosure A K} (hz : z = x + y) (hx : x ≠ 0) (hy : y ≠ 0) (hz0 : z ≠ 0) :
    min (normVal P (toNormQuot P hP x)) (normVal P (toNormQuot P hP y)) ≤
      normVal P (toNormQuot P hP z) := by
  have h3 := toNormQuot_ne_zero P hP hz0
  rw [hz, map_add] at h3 ⊢
  exact normVal_add P (toNormQuot_ne_zero P hP hx) (toNormQuot_ne_zero P hP hy) h3

private theorem dvd_toNormQuot_of_normVal_le (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â)
    (hdvr : IsDiscreteValuationRing (NormQuot P)) {x y : integralClosure A K} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : normVal P (toNormQuot P hP y) ≤ normVal P (toNormQuot P hP x)) :
    toNormQuot P hP y ∣ toNormQuot P hP x :=
  dvd_of_normVal_le P (toNormQuot_ne_zero P hP hx) (toNormQuot_ne_zero P hP hy) h

omit [IsDomain A] in
/-- A prime of an integral extension `S` of `Â ⧸ P` lying over the maximal ideal of `A` is
maximal (stated over an abstract `S`: instance search on `NormQuot P` is slow). -/
private theorem isMaximal_of_comap_eq_maximalIdeal (P : Ideal Â) [P.IsPrime] {S : Type*}
    [CommRing S] [Algebra (Â ⧸ P) S] [Algebra A S] [IsScalarTower A (Â ⧸ P) S]
    [Algebra.IsIntegral (Â ⧸ P) S] (𝔔 : Ideal S) [h𝔔p : 𝔔.IsPrime]
    (hqm : 𝔔.comap (algebraMap A S) = maximalIdeal A) : 𝔔.IsMaximal := by
  have hR : 𝔔.comap (algebraMap (Â ⧸ P) S) = maximalIdeal (Â ⧸ P) := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top _ h𝔔p.ne_top)) ?_
    intro d hd
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hloc : IsLocalHom (Ideal.Quotient.mk P) :=
      IsLocalHom.of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    have ht : t ∈ maximalIdeal Â := by
      by_contra h
      rw [IsLocalRing.notMem_maximalIdeal] at h
      exact (IsLocalRing.mem_maximalIdeal _).mp hd (h.map _)
    rw [AdicCompletion.maximalIdeal_eq_map] at ht
    have hle : (maximalIdeal A).map (algebraMap A Â) ≤
        (𝔔.comap (algebraMap (Â ⧸ P) S)).comap (Ideal.Quotient.mk P) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [← hqm, Ideal.mem_comap] at hr
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
      rwa [IsScalarTower.algebraMap_apply A (Â ⧸ P) S,
        IsScalarTower.algebraMap_apply A Â (Â ⧸ P), Ideal.Quotient.algebraMap_eq] at hr
    exact hle ht
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (fun x => Algebra.IsIntegral.isIntegral x) 𝔔 (by rw [hR]; infer_instance)

/-- The local half of the finite character of the Mori–Nagata family: if `v_P(z) > 0` and
`w z = x ∈ A`, then `𝔪 ∈ Ass(A ⧸ xA)`. -/
private theorem maximalIdeal_mem_associatedPrimes_of_normVal_ne_zero (P : Ideal Â) [P.IsPrime]
    (hP : P ∈ minimalPrimes Â) {z w : integralClosure A K} {x : A} (hz : z ≠ 0) (hw : w ≠ 0)
    (hx : w * z = algebraMap A _ x) (hx0 : x ≠ 0) (hi : normVal P (toNormQuot P hP z) ≠ 0) :
    maximalIdeal A ∈ associatedPrimes A (A ⧸ Ideal.span {x}) := by
  have hdvr : IsDiscreteValuationRing (NormQuot P) :=
    isDiscreteValuationRing_of_normVal_ne_zero P hi
  have hxne : algebraMap A (integralClosure A K) x ≠ 0 := by
    rw [← hx]; exact mul_ne_zero hw hz
  have hvx : normVal P (toNormQuot P hP (algebraMap A (integralClosure A K) x)) ≠ 0 := by
    rw [normVal_toNormQuot_mul P hP hx.symm hw hz]
    omega
  have hnu := not_isUnit_of_normVal_ne_zero P (toNormQuot_ne_zero P hP hxne) hvx
  have hxp : x ∈ maximalIdeal A := by
    by_contra hnm
    rw [IsLocalRing.notMem_maximalIdeal] at hnm
    apply hnu
    rw [AlgHom.commutes]
    exact hnm.map _
  exact maximalIdeal_mem_associatedPrimes_of_minimalPrimes P hP
    (fun Q hQ => eq_bot_or_eq_maximalIdeal_of_isDiscreteValuationRing P Q) hx0 hxp

/-- **The local step of Mori–Nagata.**  Let `a, b ∈ A'` with `b ≠ 0`.  If `b ∣ a` in every `N_P`
that is a DVR, and `a / b` is integral over `A` up to a factor `s ∉ q` for every non-maximal prime
`q`, then `a / b` is integral over `A`. -/
theorem isIntegral_div_of_local {a b : integralClosure A K} (hb : b ≠ 0)
    (hdvr : ∀ (P : Ideal Â) [P.IsPrime] (hP : P ∈ minimalPrimes Â),
      IsDiscreteValuationRing (NormQuot P) → toNormQuot P hP b ∣ toNormQuot P hP a)
    (hlow : ∀ q : Ideal A, q.IsPrime → q ≠ maximalIdeal A →
      ∃ s ∉ q, IsIntegral A (algebraMap A K s * ((a : K) / b))) :
    IsIntegral A ((a : K) / b) := by
  refine isIntegral_of_forall_minimalPrimes_localCompletion K _ fun P _ hP => ?_
  set a' := toNormQuot (K := K) P hP a
  set b' := toNormQuot (K := K) P hP b
  have hb' : b' ≠ 0 := toNormQuot_ne_zero P hP hb
  have hval : toFracQuot K P hP ((a : K) / b) = (a' : FractionRing (Â ⧸ P)) / b' := by
    rw [map_div₀, coe_toNormQuot, coe_toNormQuot]
  suffices hd : b' ∣ a' by
    obtain ⟨w, hw⟩ := hd
    have hb'' : (b' : FractionRing (Â ⧸ P)) ≠ 0 := fun h => hb' (Subtype.ext h)
    rw [hval, hw, MulMemClass.coe_mul, mul_div_cancel_left₀ _ hb'']
    exact w.property
  rw [← Ideal.mem_span_singleton]
  have key := mem_map_of_forall_mem_associatedPrimes (R := NormQuot P) (S := NormQuot P)
    (Ideal.span {b'}) a' ?_
  · rwa [Algebra.algebraMap_self, Ideal.map_id] at key
  intro 𝔔 h𝔔
  have h𝔔p : 𝔔.IsPrime := by rcases h𝔔 with ⟨h, -⟩; exact h
  rw [Algebra.algebraMap_self]
  simp only [RingHom.id_apply, Ideal.map_id]
  by_cases hmax : 𝔔 = maximalIdeal (NormQuot P)
  · subst hmax
    have := isDiscreteValuationRing_normQuot_of_mem P hb' h𝔔
    obtain ⟨w, hw⟩ := hdvr P hP this
    refine ⟨1, fun h => (maximalIdeal (NormQuot P)).ne_top_iff_one.mp h𝔔p.ne_top h, ?_⟩
    simpa only [one_mul] using Ideal.mem_span_singleton.mpr (⟨w, hw⟩ : b' ∣ a')
  -- `𝔔` lies over a non-maximal prime `q` of `A`
  set q := 𝔔.comap (algebraMap A (NormQuot P)) with hq
  have hqp : q.IsPrime := Ideal.comap_isPrime _ _
  have hqm : q ≠ maximalIdeal A := by
    intro hqm
    apply hmax
    have : 𝔔.IsMaximal := isMaximal_of_comap_eq_maximalIdeal P 𝔔 (hq.symm.trans hqm)
    exact IsLocalRing.eq_maximalIdeal this
  obtain ⟨s, hs, hsint⟩ := hlow q hqp hqm
  let y : integralClosure A K := ⟨_, hsint⟩
  refine ⟨algebraMap A (NormQuot P) s, hs, ?_⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨toNormQuot (K := K) P hP y, Subtype.ext ?_⟩
  have e1 : ((algebraMap A (NormQuot P) s : NormQuot P) : FractionRing (Â ⧸ P)) =
      toFracQuot K P hP (algebraMap A K s) := by
    rw [AlgHom.commutes]; rfl
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, e1, coe_toNormQuot, coe_toNormQuot,
    coe_toNormQuot, ← map_mul, ← map_mul]
  congr 1
  have hbK : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
  change algebraMap A K s * a = b * (algebraMap A K s * ((a : K) / b))
  field_simp

end Local

section Global

variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
  (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]

/-- `K` as an algebra over `B_p`. -/
@[instance_reducible]
noncomputable def atPrimeAlgebra (p : Ideal B) [p.IsPrime] : Algebra (Localization.AtPrime p) K :=
  (IsLocalization.lift (M := p.primeCompl) (S := Localization.AtPrime p) (g := algebraMap B K)
    fun y => IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
      fun h0 => y.property (h0 ▸ p.zero_mem))).toAlgebra

attribute [local instance] atPrimeAlgebra

omit [IsDomain B] [IsNoetherianRing B] in
theorem isScalarTower_atPrime (p : Ideal B) [p.IsPrime] :
    IsScalarTower B (Localization.AtPrime p) K :=
  IsScalarTower.of_algebraMap_eq fun b =>
    (IsLocalization.lift_eq (M := p.primeCompl) (S := Localization.AtPrime p) _ b).symm

attribute [local instance] isScalarTower_atPrime

omit [IsNoetherianRing B] in
theorem isFractionRing_atPrime (p : Ideal B) [p.IsPrime] :
    IsFractionRing (Localization.AtPrime p) K :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ K

attribute [local instance] isFractionRing_atPrime

/-- The inclusion `B' → B'_p` of normalizations. -/
noncomputable def toAtPrime (p : Ideal B) [p.IsPrime] :
    integralClosure B K →+* integralClosure (Localization.AtPrime p) K where
  toFun y := ⟨y, IsIntegral.tower_top (A := Localization.AtPrime p) y.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsDomain B] [IsNoetherianRing B] in
theorem coe_toAtPrime (p : Ideal B) [p.IsPrime] (y : integralClosure B K) :
    ((toAtPrime K p y : integralClosure (Localization.AtPrime p) K) : K) = y := rfl

omit [IsDomain B] [IsNoetherianRing B] in
theorem toAtPrime_algebraMap (p : Ideal B) [p.IsPrime] (x : B) :
    toAtPrime K p (algebraMap B (integralClosure B K) x) =
      algebraMap (Localization.AtPrime p) _ (algebraMap B (Localization.AtPrime p) x) :=
  Subtype.ext (by
    rw [coe_toAtPrime]
    change algebraMap B K x = algebraMap (Localization.AtPrime p) K _
    rw [← IsScalarTower.algebraMap_apply])

variable (B) in
/-- The index set of the Mori–Nagata family: a prime `p` of `B` and a minimal prime `P` of the
completion of `B_p` whose normalization `N_P` is a DVR. -/
abbrev MNIndex : Type u :=
  Σ p : PrimeSpectrum B, ↥(minimalPrimes (localCompletion (Localization.AtPrime p.asIdeal)))

/-- The valuation of the family member `i`: that of `N_P` (if a DVR), via `B' → B'_p → N_P`. -/
noncomputable def mnVal (i : MNIndex B) (y : integralClosure B K) : ℕ :=
  -- the abstraction over `A` keeps the instances of `toNormQuot` generic (cheap kernel check)
  (fun (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] [Algebra A K]
      [IsFractionRing A K] (P : Ideal (localCompletion A)) [P.IsPrime]
      (hP : P ∈ minimalPrimes (localCompletion A)) (z : integralClosure A K) =>
    normVal P (toNormQuot (K := K) P hP z))
    _ i.2.val i.2.property (toAtPrime K i.1.asIdeal y)

/-- Unfolding `mnVal` (checked once here; unfolding it inside the proofs below is slow). -/
private theorem mnVal_eq (i : MNIndex B) (y : integralClosure B K) :
    mnVal K i y = normVal i.2.val (toNormQuot (K := K) i.2.val i.2.property (toAtPrime K i.1.asIdeal y)) :=
  rfl

omit [IsDomain B] [IsNoetherianRing B] in
theorem toAtPrime_ne_zero (p : Ideal B) [p.IsPrime] {y : integralClosure B K} (hy : y ≠ 0) :
    toAtPrime K p y ≠ 0 := fun h =>
  hy (Subtype.ext (congrArg (fun z : integralClosure (Localization.AtPrime p) K => (z : K)) h))

omit [IsDomain B] in
/-- **Descent of associated primes along `B → B_p`.**  If `𝔪 ∈ Ass(B_p ⧸ x B_p)` then
`p ∈ Ass(B ⧸ xB)`. -/
theorem mem_associatedPrimes_of_maximalIdeal_atPrime (p : Ideal B) [hp : p.IsPrime] {x : B}
    (h : maximalIdeal (Localization.AtPrime p) ∈ associatedPrimes (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) x})) :
    p ∈ associatedPrimes B (B ⧸ Ideal.span {x}) := by
  set Ap := Localization.AtPrime p
  obtain ⟨-, z, hz⟩ := (isAssociatedPrime_iff (R := Ap) (M := Ap ⧸ _)).mp h
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨w, s⟩, hws⟩ := IsLocalization.mk'_surjective p.primeCompl z
  simp only at hws
  subst hws
  have hmemA : ∀ r : Ap, r ∈ maximalIdeal Ap ↔
      r * algebraMap B Ap w ∈ Ideal.span {algebraMap B Ap x} := by
    intro r
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot,
      show ∀ c t : Ap, c • Ideal.Quotient.mk (Ideal.span {algebraMap B Ap x}) t =
        Ideal.Quotient.mk _ (c * t) from fun _ _ => rfl, Ideal.Quotient.eq_zero_iff_mem]
    have e1 : r * algebraMap B Ap w = (r * IsLocalization.mk' Ap w s) * algebraMap B Ap s := by
      rw [mul_assoc, IsLocalization.mk'_spec]
    have e2 : r * IsLocalization.mk' Ap w s =
        (r * algebraMap B Ap w) * IsLocalization.mk' Ap (1 : B) s := by
      rw [mul_assoc, ← IsLocalization.mk'_eq_mul_mk'_one]
    constructor
    · intro h; rw [e1]; exact Ideal.mul_mem_right _ _ h
    · intro h; rw [e2]; exact Ideal.mul_mem_right _ _ h
  have hle : (p * Ideal.span {w}).map (algebraMap B Ap) ≤
      (Ideal.span {x}).map (algebraMap B Ap) := by
    rw [Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Localization.AtPrime.map_eq_maximalIdeal, Ideal.mul_le]
    intro r hr t ht
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ht
    rw [show r * (c * algebraMap B Ap w) = c * (r * algebraMap B Ap w) by ring]
    exact Ideal.mul_mem_left _ _ ((hmemA r).mp hr)
  have hfg : (p * Ideal.span {w}).FG :=
    Submodule.FG.mul (IsNoetherian.noetherian p) (Submodule.fg_span_singleton w)
  obtain ⟨t, ht, htle⟩ := exists_span_mul_le_of_map_le_atPrime p hfg hle
  refine (isAssociatedPrime_iff (R := B) (M := B ⧸ Ideal.span {x})).mpr
    ⟨hp, Ideal.Quotient.mk _ (t * w), ?_⟩
  ext b
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hb
    apply htle
    rw [show b * (t * w) = t * (b * w) by ring]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t)
      (Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self w))
  · intro hb
    have h1 : algebraMap B Ap (b * t) * algebraMap B Ap w ∈
        Ideal.span {algebraMap B Ap x} := by
      have := Ideal.mem_map_of_mem (algebraMap B Ap) hb
      rw [Ideal.map_span, Set.image_singleton] at this
      rwa [map_mul, map_mul, ← mul_assoc, ← map_mul] at this
    have h2 := (hmemA _).mpr h1
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff Ap p] at h2
    exact (hp.mem_or_mem h2).resolve_right ht

omit [IsDomain B] [IsNoetherianRing B] in
/-- Integrality over `B` is local: if `x ∈ K` is integral over every `B_p`, it is integral over
`B`. -/
theorem isIntegral_of_forall_atPrime {x : K}
    (h : ∀ (p : Ideal B) [p.IsPrime], IsIntegral (Localization.AtPrime p) x) :
    IsIntegral B x := by
  let J : Ideal B :=
    { carrier := {s | IsIntegral B (algebraMap B K s * x)}
      add_mem' := fun {s t} hs ht => by
        simp only [Set.mem_ofPred_eq, map_add, add_mul] at *
        exact hs.add ht
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, zero_mul]
        exact isIntegral_zero
      smul_mem' := fun c s hs => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc] at *
        exact isIntegral_algebraMap.mul hs }
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨p, hp, hJp⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨⟨s, hs⟩, hsx⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x (h p)
    refine hs (hJp ?_)
    change IsIntegral B (algebraMap B K s * x)
    rwa [← Algebra.smul_def]
  have : (1 : B) ∈ J := hJ ▸ Submodule.mem_top
  simpa [J] using this

/-- **Defining property of the Mori–Nagata family.** -/
theorem isIntegral_div_of_forall_mnVal {a b : integralClosure B K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ i : MNIndex B, mnVal K i b ≤ mnVal K i a) : IsIntegral B ((a : K) / b) := by
  set x := (a : K) / b with hx
  suffices H : ∀ n : ℕ, ∀ (p : Ideal B) [p.IsPrime], (p.height).toNat = n →
      IsIntegral (Localization.AtPrime p) x from
    isIntegral_of_forall_atPrime K fun p _ => H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p _ hpn
  refine isIntegral_div_of_local (A := Localization.AtPrime p) (K := K)
    (a := toAtPrime K p a) (b := toAtPrime K p b)
    (toAtPrime_ne_zero K p hb) ?_ ?_
  · intro P _ hP hdvr
    exact dvd_toNormQuot_of_normVal_le P hP hdvr (toAtPrime_ne_zero K p ha)
      (toAtPrime_ne_zero K p hb)
      (((mnVal_eq K _ b).symm.trans_le (h ⟨⟨p, inferInstance⟩, ⟨P, hP⟩⟩)).trans_eq (mnVal_eq K _ a))
  · intro q' hq' hq'm
    set q := q'.comap (algebraMap B (Localization.AtPrime p)) with hq
    have hqp : q.IsPrime := Ideal.comap_isPrime _ _
    have hqle : q ≤ p := fun b hb =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p b).mp
        (IsLocalRing.le_maximalIdeal hq'.ne_top hb)
    have hqne : q ≠ p := by
      intro hqp'
      apply hq'm
      rw [← IsLocalization.map_under p.primeCompl (Localization.AtPrime p) q']
      change Ideal.map _ q = _
      rw [hqp']
      exact Localization.AtPrime.map_eq_maximalIdeal
    have hq_top : q.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have hp_top : p.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have hlt' := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hqle hqne)
    rw [← ENat.natCast_toNat hq_top, ← ENat.natCast_toNat hp_top, Nat.cast_lt] at hlt'
    have hint := ih _ (by omega) q rfl
    obtain ⟨⟨s, hs⟩, hsx⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl x hint
    refine ⟨algebraMap B _ s, hs, ?_⟩
    rw [← IsScalarTower.algebraMap_apply]
    have hsx' : IsIntegral B (algebraMap B K s * x) := by
      rwa [← Algebra.smul_def]
    exact hsx'.tower_top

/-- **Finite character of the Mori–Nagata family.** -/
theorem finite_mnVal {y : integralClosure B K} (hy : y ≠ 0) :
    {i : MNIndex B | mnVal K i y ≠ 0}.Finite := by
  classical
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hy (Ideal.mem_span_singleton_self y)
      (Algebra.IsIntegral.isIntegral (R := B) y))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxmem
  set T := {p : PrimeSpectrum B | p.asIdeal ∈ associatedPrimes B (B ⧸ Ideal.span {x})}
  have hT : T.Finite :=
    (associatedPrimes.finite B _).preimage fun p _ q _ h => PrimeSpectrum.ext h
  refine (hT.preimage' (f := Sigma.fst) fun p _ => ?_).subset ?_
  · have : Finite ↥(minimalPrimes (localCompletion (Localization.AtPrime p.asIdeal))) :=
      (minimalPrimes.finite_of_isNoetherianRing _).to_subtype
    refine (Set.finite_range (Sigma.mk (β := fun p : PrimeSpectrum B =>
      ↥(minimalPrimes (localCompletion (Localization.AtPrime p.asIdeal)))) p)).subset ?_
    rintro ⟨q, P⟩ hq
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨P, rfl⟩
  · intro i hi
    change i.1.asIdeal ∈ associatedPrimes B (B ⧸ Ideal.span {x})
    have hi' : normVal i.2.val (toNormQuot (K := K) i.2.val i.2.property (toAtPrime K i.1.asIdeal y)) ≠ 0 :=
      (mnVal_eq K i y).symm.trans_ne hi
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hc
      have h0 : algebraMap B K x = 0 := congrArg Subtype.val hc.symm
      exact hx0 ((map_eq_zero_iff _ (IsFractionRing.injective B K)).mp h0)
    have hinj : Function.Injective (algebraMap B (Localization.AtPrime i.1.asIdeal)) :=
      IsLocalization.injective (Localization.AtPrime i.1.asIdeal)
        i.1.asIdeal.primeCompl_le_nonZeroDivisors
    have hx0' : algebraMap B (Localization.AtPrime i.1.asIdeal) x ≠ 0 :=
      fun h0 => hx0 (hinj (by rw [h0, map_zero]))
    have hcx : toAtPrime K i.1.asIdeal c * toAtPrime K i.1.asIdeal y =
        algebraMap (Localization.AtPrime i.1.asIdeal) _
          (algebraMap B (Localization.AtPrime i.1.asIdeal) x) := by
      rw [← RingHom.map_mul, hc, toAtPrime_algebraMap]
    exact mem_associatedPrimes_of_maximalIdeal_atPrime i.1.asIdeal
      (maximalIdeal_mem_associatedPrimes_of_normVal_ne_zero i.2.val i.2.property
        (toAtPrime_ne_zero K i.1.asIdeal hy) (toAtPrime_ne_zero K i.1.asIdeal hc0) hcx hx0' hi')

theorem mnVal_mul (i : MNIndex B) {a b : integralClosure B K} (ha : a ≠ 0) (hb : b ≠ 0) :
    mnVal K i (a * b) = mnVal K i a + mnVal K i b := by
  have h := normVal_toNormQuot_mul i.2.val i.2.property (RingHom.map_mul _ a b)
    (toAtPrime_ne_zero K i.1.asIdeal ha) (toAtPrime_ne_zero K i.1.asIdeal hb)
  exact ((mnVal_eq K i (a * b)).trans h).trans
    (congrArg₂ (· + ·) (mnVal_eq K i a) (mnVal_eq K i b)).symm

theorem mnVal_add (i : MNIndex B) {a b : integralClosure B K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) : min (mnVal K i a) (mnVal K i b) ≤ mnVal K i (a + b) := by
  have h := normVal_toNormQuot_add i.2.val i.2.property (RingHom.map_add _ a b)
    (toAtPrime_ne_zero K i.1.asIdeal ha) (toAtPrime_ne_zero K i.1.asIdeal hb)
    (toAtPrime_ne_zero K i.1.asIdeal hab)
  exact ((congrArg₂ min (mnVal_eq K i a) (mnVal_eq K i b)).trans_le h).trans_eq
    (mnVal_eq K i (a + b)).symm

/-- The Mori–Nagata family is a finite-character defining family of valuations on `B'`. -/
theorem isKrullFamily_mnVal : KrullFam.IsKrullFamily (mnVal (B := B) K) where
  v_mul := fun i _ _ ha hb => mnVal_mul K i ha hb
  v_add := fun i _ _ ha hb hab => mnVal_add K i ha hb hab
  finite := fun ha => finite_mnVal K ha
  dvd := fun {a b} ha hb h => by
    have hint := isIntegral_div_of_forall_mnVal K ha hb h
    refine ⟨⟨_, hint⟩, Subtype.ext ?_⟩
    have hbK : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
    change (a : K) = b * ((a : K) / b)
    field_simp

/-- **The Mori–Nagata theorem.**  The integral closure of a Noetherian domain `B` in its fraction
field is a Krull domain. -/
theorem isKrullDomainPred_integralClosure : IsKrullDomainPred (integralClosure B K) :=
  KrullFam.isKrullDomainPred (isKrullFamily_mnVal K)

end Global

end DartLean
