module

public import DartLean.Slop.RingTheorems.T_101415.PrincipalMaximal
public import DartLean.Slop.Excellence.J2LocalMaximalFG
public import DartLean.Slop.CommutativeAlgebra.TorchRegularPoints
public import Mathlib.RingTheory.ReesAlgebra
public import TauCeti.RingTheory.IntegralClosure.LocalRing
public import TauCeti.RingTheory.Localization.Integral
public import TauCeti.RingTheory.UniversallyJapanese
public import Mathlib.RingTheory.LocalProperties.Reduced

@[expose] public section

/-! # Exceptional charts of local J-2 rings

A regular generator of the maximal ideal of a local J-2 ring gives a DVR. Exceptional
parameters of a ratio chart descend regular points, and relatively normalizing a chart
produces a DVR on its exceptional divisor.
-/

/-! ## A regular generator of the maximal ideal of a local J-2 ring gives a DVR -/

namespace DartLean
namespace J2CompletionChart

open IsLocalRing

theorem isDVR_of_regular_parameter {L : Type*} [CommRing L] [IsLocalRing L] (hJ : IsJ2 L)
    {t : L} (ht : t ∈ nonZeroDivisors L) (hm : maximalIdeal L = Ideal.span {t}) :
    ∃ _ : IsDomain L, IsDiscreteValuationRing L := by
  classical
  let J : Ideal L := ⨅ n : ℕ, Ideal.span {t ^ n}
  have hJm : J ≤ maximalIdeal L := by
    simpa [hm] using (iInf_le (fun n : ℕ => Ideal.span {t ^ n}) 1)
  have hcancel {a b : L} (h : t * a = t * b) : a = b := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff_left.mp ht)
    rw [mul_sub, h, sub_self]
  have htJ : t ∉ J := by
    intro ht'
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((Submodule.mem_iInf _).mp ht' 2)
    have he : 1 = t * b := hcancel (by linear_combination hb)
    exact (mem_maximalIdeal _).mp (hm ▸ Ideal.mem_span_singleton_self t)
      (isUnit_of_dvd_one ⟨b, he⟩)
  have hex {a : L} (ha : a ∉ J) : ∃ n, a ∉ Ideal.span {t ^ (n + 1)} := by
    rw [Submodule.mem_iInf] at ha
    push Not at ha
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, fun h => hn (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow t (Nat.le_succ n)) h)⟩
  have hdiv : J ≤ maximalIdeal L * J := by
    intro a ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp
      (by simpa using (Submodule.mem_iInf _).mp ha 1)
    have hbJ : b ∈ J := (Submodule.mem_iInf _).mpr fun n => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((Submodule.mem_iInf _).mp ha (n + 1))
      have he := hcancel
        (show t * b = t * (t ^ n * c) by rw [← hb, hc, pow_succ]; ring)
      exact Ideal.mem_span_singleton.mpr ⟨c, he⟩
    rw [hb]
    exact Ideal.mul_mem_mul (hm ▸ Ideal.mem_span_singleton_self _) hbJ
  have hprime_eq (p : Ideal L) [hp : p.IsPrime] (htp : t ∉ p) : p = J := by
      have hpJ : p ≤ J := by
        intro z hz
        by_contra hza
        obtain ⟨u, hu, he⟩ := NotJ2.eq_pow_mul_isUnit_of_find hm (hex hza)
        rw [he] at hz
        exact (hp.mem_or_mem hz).elim (fun h => htp (hp.mem_of_pow_mem _ h))
          (fun h => hp.ne_top (p.eq_top_of_isUnit_mem h hu))
      let j : L →+* L ⧸ p := Ideal.Quotient.mk p
      have : IsLocalRing (L ⧸ p) := IsLocalRing.of_surjective' j Ideal.Quotient.mk_surjective
      have hmax' : maximalIdeal (L ⧸ p) = Ideal.span {j t} := by
        have hh : ((maximalIdeal L).map j).IsMaximal :=
          Ideal.IsMaximal.map_of_surjective_of_ker_le (f := j) Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker]; exact hpJ.trans hJm)
        rw [← eq_maximalIdeal hh, hm, Ideal.map_span, Set.image_singleton]
      have hD : IsDiscreteValuationRing (L ⧸ p) :=
        J2Krull.isDiscreteValuationRing_of_maximalIdeal_eq_span (hJ.of_finiteType inferInstance)
          hmax' (fun h => htp (Ideal.Quotient.eq_zero_iff_mem.mp
            (Ideal.mem_bot.mp (h ▸ hmax'.symm ▸ Ideal.mem_span_singleton_self (j t)))))
      refine hpJ.antisymm fun a ha => ?_
      have hsep := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (L ⧸ p))
        (maximalIdeal.isMaximal _).ne_top
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply Ideal.mem_bot.mp
      rw [← hsep]
      refine (Submodule.mem_iInf _).mpr fun n => ?_
      rw [hmax', Ideal.span_singleton_pow]
      have h := map_dvd j (Ideal.mem_span_singleton.mp ((Submodule.mem_iInf _).mp ha n))
      exact Ideal.mem_span_singleton.mpr (by simpa only [map_pow] using h)
  have htN : t ∉ nilradical L := fun ht' => by
    obtain ⟨n, hn⟩ := mem_nilradical.mp ht'
    exact nonZeroDivisors.ne_zero (pow_mem ht n) hn
  obtain ⟨p, hp, htp⟩ : ∃ p : Ideal L, p.IsPrime ∧ t ∉ p := by
    simpa [nilradical_eq_sInf, Ideal.mem_sInf] using htN
  have hprime : J.IsPrime := hprime_eq p htp ▸ hp
  have hDVR : IsDiscreteValuationRing (L ⧸ J) := by
    let j : L →+* L ⧸ J := Ideal.Quotient.mk J
    have : IsLocalRing (L ⧸ J) := IsLocalRing.of_surjective' j Ideal.Quotient.mk_surjective
    have hmax' : maximalIdeal (L ⧸ J) = Ideal.span {j t} := by
      have hh : ((maximalIdeal L).map j).IsMaximal :=
        Ideal.IsMaximal.map_of_surjective_of_ker_le (f := j) Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hJm)
      rw [← eq_maximalIdeal hh, hm, Ideal.map_span, Set.image_singleton]
    exact J2Krull.isDiscreteValuationRing_of_maximalIdeal_eq_span (hJ.of_finiteType inferInstance)
      hmax' (fun h => htJ (Ideal.Quotient.eq_zero_iff_mem.mp
        (Ideal.mem_bot.mp (h ▸ hmax'.symm ▸ Ideal.mem_span_singleton_self (j t)))))
  have hnil (a : L) (ha : a ∈ J) : IsNilpotent a := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    by_cases htp : t ∈ p
    · exact ((Ideal.span_singleton_le_iff_mem p).mpr htp) (hm ▸ hJm ha)
    · have : p.IsPrime := hp
      exact hprime_eq p htp ▸ ha
  have hzero : J = ⊥ := by
    by_contra hne
    exact J2LocalDomain.false_of_layer hJ J J le_rfl inferInstance hdiv
      (fun hh => hne (NotJ2.eq_bot_of_isJ2_of_le_mul hJ hnil hh))
  have : (⊥ : Ideal L).IsPrime := hzero ▸ hprime
  have hdom : IsDomain L := IsDomain.of_bot_isPrime L
  refine ⟨hdom, J2Krull.isDiscreteValuationRing_of_maximalIdeal_eq_span hJ hm ?_⟩
  intro h
  exact htJ (hzero.symm ▸ h ▸ hm ▸ Ideal.mem_span_singleton_self t)

end J2CompletionChart
end DartLean

/-! ## Exceptional parameters and descent of regular points -/

namespace DartLean.J2CompletionChart

open IsLocalRing

universe u

variable {R : Type u} [CommRing R]

/-- A nonnilpotent finitely generated ideal has a generator of nonnilpotent
initial form, provided its powers strictly decrease. -/
theorem exists_generator_avoiding_next_pow (I : Ideal R) (hfg : I.FG)
    (hstrict : ∀ n : ℕ, ¬ I ^ n ≤ I ^ (n + 1)) :
    ∃ x ∈ I, ∀ n : ℕ, x ^ n ∉ I ^ (n + 1) := by
  classical
  by_contra! h
  obtain ⟨G, hG⟩ := hfg
  have hb (s : Finset R) (hs : (s : Set R) ⊆ I) :
      ∃ n : ℕ, (Ideal.span (s : Set R)) ^ n ≤ I ^ (n + 1) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert x s hx ih =>
      obtain ⟨n, hn⟩ := ih (fun y hy => hs (Finset.mem_insert_of_mem hy))
      obtain ⟨k, hk⟩ := h x (hs (Finset.mem_insert_self _ _))
      have hspan : Ideal.span (s : Set R) ≤ I := Ideal.span_le.mpr
        (fun y hy => hs (Finset.mem_insert_of_mem hy))
      have hsingle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr
        (hs (Finset.mem_insert_self _ _))
      -- Each term of degree n+k has exponent at least k in x or at least n in the other generators.
      refine ⟨k + n, ?_⟩
      rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union, ← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
      apply Finset.sup_le
      intro i hi
      have hi' : i ≤ k + n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      apply Ideal.mul_le_left.trans
      by_cases hik : k ≤ i
      · have hk' : (Ideal.span {x}) ^ k ≤ I ^ (k + 1) := by
          rw [Ideal.span_singleton_pow]
          exact (Ideal.span_singleton_le_iff_mem _).mpr hk
        have hbound : (Ideal.span {x}) ^ i ≤ I ^ (i + 1) := by
          rw [show i = k + (i - k) by omega, pow_add]
          exact (Ideal.mul_mono hk' (pow_le_pow_left' hsingle _)).trans (by
            rw [← pow_add]; exact le_of_eq (congrArg (fun m : ℕ => I ^ m) (by omega)))
        exact (Ideal.mul_mono hbound (pow_le_pow_left' hspan _)).trans (by
          rw [← pow_add]; exact le_of_eq (congrArg (fun m : ℕ => I ^ m) (by omega)))
      · have hin : n ≤ k + n - i := by omega
        have hbound : (Ideal.span (s : Set R)) ^ (k + n - i) ≤ I ^ (k + n - i + 1) := by
          rw [show k + n - i = n + (k + n - i - n) by omega, pow_add]
          exact (Ideal.mul_mono hn (pow_le_pow_left' hspan _)).trans (by
            rw [← pow_add]; exact le_of_eq (congrArg (fun m : ℕ => I ^ m) (by omega)))
        exact (Ideal.mul_mono (pow_le_pow_left' hsingle _) hbound).trans (by
          rw [← pow_add]; exact le_of_eq (congrArg (fun m : ℕ => I ^ m) (by omega)))
  obtain ⟨n, hn⟩ := hb G (hG ▸ Ideal.subset_span)
  exact hstrict n (hG ▸ hn)

open Polynomial

/-- The subalgebra generated by the ratios of elements of an ideal by one parameter. -/
noncomputable def ratioChart (I : Ideal R) (x : R) :
    Subalgebra R (Localization.Away x) :=
  (reesAlgebra I).map (aeval (IsLocalization.Away.invSelf (S := Localization.Away x) x))

theorem ratioChart_eq_adjoin (I : Ideal R) (x : R) :
    ratioChart I x = Algebra.adjoin R
      ((fun y : R => algebraMap R (Localization.Away x) y *
        IsLocalization.Away.invSelf (S := Localization.Away x) x) '' (I : Set R)) := by
  rw [ratioChart, ← adjoin_monomial_eq_reesAlgebra, AlgHom.map_adjoin]
  congr 1
  ext z
  simp only [Set.mem_image, Submodule.mem_map, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, by simp [aeval_monomial]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨monomial 1 q, ⟨q, hq, rfl⟩, by simp [aeval_monomial]⟩

theorem map_ideal_ratioChart {I : Ideal R} {x : R} (hx : x ∈ I) :
    I.map (algebraMap R (ratioChart I x)) =
      Ideal.span {algebraMap R (ratioChart I x) x} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hx))
  intro y hy
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  let z : ratioChart I x := ⟨_, by
    rw [ratioChart_eq_adjoin]
    exact Algebra.subset_adjoin ⟨y, hy, rfl⟩⟩
  refine ⟨z, Subtype.ext ?_⟩
  change algebraMap R _ y = algebraMap R _ x *
    (algebraMap R _ y * IsLocalization.Away.invSelf x)
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

/-- The parameter of a blowup chart is a nonunit if its initial form is nonnilpotent. -/
theorem not_isUnit_ratioChart {I : Ideal R} {x : R}
    (hx : x ∈ I) (hpow : ∀ n : ℕ, x ^ n ∉ I ^ (n + 1)) :
    ¬ IsUnit (algebraMap R (ratioChart I x) x) := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨f, hf, he⟩ := y.property
  let S := Localization.Away x
  let i : R →+* S := algebraMap R S
  let z : S := IsLocalization.Away.invSelf x
  have hz : i x * z = 1 := IsLocalization.Away.mul_invSelf x
  have he' : i x * aeval z f = 1 := by
    have e := congrArg Subtype.val hy
    change i x * (y : S) = 1 at e
    change (aeval z) f = (y : S) at he
    rwa [he]
  let n := f.natDegree
  let r := ∑ j ∈ Finset.range (n + 1), f.coeff j * x ^ (n - j)
  have hr : r ∈ I ^ n := by
    apply Ideal.sum_mem
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := Ideal.mul_mem_mul ((mem_reesAlgebra_iff I f).mp hf j)
      (Ideal.pow_mem_pow hx (n - j))
    rwa [← pow_add, Nat.add_sub_of_le hj'] at h
  have hclear : i x ^ n * aeval z f = i r := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self n) z, Finset.mul_sum]
    simp only [r, map_sum, map_mul, map_pow, Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    conv_lhs => rw [show i x ^ n = i x ^ (n - j) * i x ^ j by
      rw [← pow_add, Nat.sub_add_cancel hj']]
    rw [show i x ^ (n - j) * i x ^ j * (i (f.coeff j) * z ^ j) =
      i (f.coeff j) * i x ^ (n - j) * (i x * z) ^ j by rw [mul_pow]; ring, hz, one_pow, mul_one]
  have hm : i (x ^ n) = i (x * r) := by
    rw [map_mul, map_pow, ← hclear]
    linear_combination -(i x ^ n) * he'
  obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) S).mp hm
  obtain ⟨k, hk⟩ := s.property
  change x ^ k = (s : R) at hk
  have hxr : x ^ (n + k) = x ^ k * x * r := by
    rw [pow_add]
    have hh : x ^ k * x ^ n = x ^ k * (x * r) := hk.symm ▸ hs
    linear_combination hh
  apply hpow (n + k)
  rw [hxr]
  have h := Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hx k) hx) hr
  rwa [← pow_succ, ← pow_add, show k + 1 + n = n + k + 1 by omega] at h

/-- A domain stalk on a subalgebra of a principal localization gives a field stalk of the base
provided the inverted element survives in the domain stalk. -/
theorem regularLocus_nonempty_of_chart {x : R} (B : Subalgebra R (Localization.Away x))
    (q : Ideal B) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    (hx : algebraMap B (Localization.AtPrime q) (algebraMap R B x) ≠ 0) :
    (regularLocus R).Nonempty := by
  let S := Localization.Away x
  let L := Localization.AtPrime q
  let f : B →+* L := algebraMap B L
  let g : R →+* L := f.comp (algebraMap R B)
  let p := RingHom.ker g
  have hp : p.IsPrime := RingHom.ker_isPrime g
  refine ⟨⟨p, hp⟩, ?_⟩
  have hf : IsField (Localization.AtPrime p) :=
    Torch.isField_localization_of_torsion fun a ha => by
      obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl L (algebraMap R B a)).mp ha
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers x) (↑(b : B) : S)
      obtain ⟨n, hn⟩ := s.property
      have e : (b : B) * algebraMap R B (x ^ n) = algebraMap R B r := by
        apply Subtype.val_injective
        change (↑(b : B) : S) * algebraMap R S (x ^ n) = algebraMap R S r
        simpa [hn] using hrs
      have hra : algebraMap R S (r * a) = 0 := by
        have e' : algebraMap R B (r * a) = 0 := by
          rw [map_mul, ← e, mul_assoc, mul_comm (algebraMap R B (x ^ n)), ← mul_assoc, hb, zero_mul]
        exact congrArg B.val e'
      obtain ⟨w, hw⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) S (r * a)).mp hra
      obtain ⟨k, hk⟩ := w.property
      change x ^ k = (w : R) at hk
      refine ⟨x ^ k * r, ?_, by rwa [mul_assoc, hk]⟩
      change g (x ^ k * r) ≠ 0
      have hgr : g r ≠ 0 := by
        change f (algebraMap R B r) ≠ 0
        rw [← e, map_mul, map_pow, map_pow]
        exact mul_ne_zero (IsLocalization.map_units L b).ne_zero (pow_ne_zero n hx)
      rw [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero k hx) hgr
  let : Field (Localization.AtPrime p) := hf.toField
  exact inferInstanceAs (IsRegularLocalRing (Localization.AtPrime p))

end DartLean.J2CompletionChart

/-! ## A DVR on the exceptional divisor of a relatively normalized chart -/

namespace DartLean.J2CompletionChart

open IsLocalRing

universe u

variable {A : Type u} [CommRing A]

theorem isLocalization_away_subalgebra (x : A) (B : Subalgebra A (Localization.Away x)) :
    IsLocalization.Away (algebraMap A B x) (Localization.Away x) := by
  let S := Localization.Away x
  let b := algebraMap A B x
  refine (isLocalization_iff (Submonoid.powers b) S).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact (IsLocalization.map_units S (⟨x, ⟨1, pow_one x⟩⟩ : Submonoid.powers x)).pow n
  · intro s
    obtain ⟨⟨r, t⟩, h⟩ := IsLocalization.surj (Submonoid.powers x) s
    obtain ⟨n, hn⟩ := t.property
    change x ^ n = (t : A) at hn
    refine ⟨⟨algebraMap A B r, ⟨b ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    simpa [b, ← hn, ← IsScalarTower.algebraMap_apply] using h
  · intro a b h
    exact ⟨1, by simpa using Subtype.ext h⟩

private theorem dvr_at_minimal_parameter {D S : Type u} [CommRing D] [CommRing S]
    [Algebra D S] [IsNoetherianRing D] [IsReduced D] [IsIntegrallyClosedIn D S]
    {x : D} [IsLocalization.Away x S] (hx : x ∈ nonZeroDivisors D)
    {q : Ideal D} [q.IsPrime] (hq : q ∈ (Ideal.span {x}).minimalPrimes) :
    ∃ _ : IsDomain (Localization.AtPrime q), IsDiscreteValuationRing (Localization.AtPrime q) := by
  let L := Localization.AtPrime q
  let N := Algebra.algebraMapSubmonoid S q.primeCompl
  let T := Localization N
  let j : D →+* L := algebraMap D L
  let g : L →+* T := IsLocalization.lift (g := algebraMap D T) fun s => by
    change IsUnit (algebraMap S T (algebraMap D S s))
    exact IsLocalization.map_units T (⟨_, Algebra.mem_algebraMapSubmonoid_of_mem s⟩ : N)
  let : Algebra L T := g.toAlgebra
  have : IsScalarTower D L T := IsScalarTower.of_algebraMap_eq fun d =>
    (IsLocalization.lift_eq _ d).symm
  have hclosed : IsIntegrallyClosedIn L T :=
    TauCeti.IsLocalization.isIntegrallyClosedIn (S := S) q.primeCompl
  have hinj := (isIntegrallyClosedIn_iff.mp hclosed).1
  have hdim : Ring.KrullDimLE 1 L := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q L]
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
      (Ideal.span {x}) q hq
  have hreg : j x ∈ nonZeroDivisors L := IsLocalization.nonZeroDivisors_le_comap q.primeCompl L hx
  have hxm : j x ∈ maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L q x).mpr
      (hq.1.2 (Ideal.mem_span_singleton_self x))
  have hxT : IsUnit (algebraMap L T (j x)) := by
    rw [← IsScalarTower.algebraMap_apply D L T, IsScalarTower.algebraMap_apply D S T]
    exact (IsLocalization.map_units S (⟨x, ⟨1, pow_one x⟩⟩ : Submonoid.powers x)).map
      (algebraMap S T)
  have hunits (a : L) (ha : a ∈ nonZeroDivisors L) : IsUnit (algebraMap L T a) := by
    have hrad : j x ∈ (Ideal.span {a}).radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.mpr fun p ⟨hap, hpp⟩ => ?_
      have : p.IsPrime := hpp
      have hpm := le_maximalIdeal hpp.ne_top
      by_cases hp : p = maximalIdeal L
      · exact hp ▸ hxm
      · have hm : p ∈ minimalPrimes L := by
          refine ⟨⟨hpp, bot_le⟩, ?_⟩
          intro r hr hrp
          by_contra hpr
          have : r.IsPrime := hr.1
          have hl := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hrp
            (fun he => hpr he.ge))
          have hu := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hpm hp)
          have htop : (maximalIdeal L).height ≤ 1 := by
            have := Ideal.height_le_ringKrullDim_of_isPrime (I := maximalIdeal L)
            exact_mod_cast this.trans (Ring.krullDimLE_iff.mp hdim)
          have h₁ : 1 ≤ p.height :=
            (show (1 : ℕ∞) ≤ r.height + 1 from
              (le_add_of_nonneg_left (zero_le : (0 : ℕ∞) ≤ r.height))).trans hl
          have h₂ : (2 : ℕ∞) ≤ (maximalIdeal L).height :=
            (add_le_add_left h₁ 1).trans hu
          exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (h₂.trans htop)
        exact False.elim (notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
          (hap (Ideal.mem_span_singleton_self a)) hm ha)
    obtain ⟨n, hn⟩ := hrad
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hn
    have e := congrArg (algebraMap L T) hb
    rw [map_mul, map_pow] at e
    exact isUnit_of_mul_isUnit_left (e ▸ hxT.pow n)
  have hfrac : IsFractionRing L T := by
    refine (isLocalization_iff (nonZeroDivisors L) T).mpr ⟨fun a => hunits a a.property, ?_, ?_⟩
    · intro t
      obtain ⟨⟨s, v⟩, hv⟩ := IsLocalization.surj N t
      obtain ⟨b, hb, hvb⟩ := v.property
      obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (Submonoid.powers x) s
      obtain ⟨n, hn⟩ := d.property
      change x ^ n = (d : D) at hn
      have hbu : IsUnit (j b) := IsLocalization.map_units L (⟨b, hb⟩ : q.primeCompl)
      refine ⟨⟨j a, ⟨j b * j x ^ n, mul_mem (IsUnit.mem_nonZeroDivisors hbu)
        (pow_mem hreg n)⟩⟩, ?_⟩
      change t * algebraMap L T (j b * j x ^ n) = algebraMap L T (j a)
      simp only [j, map_mul, ← map_pow, ← IsScalarTower.algebraMap_apply D L T,
        IsScalarTower.algebraMap_apply D S T, hvb, hn]
      rw [← mul_assoc, hv, ← map_mul, hd]
    · intro a b h
      exact ⟨1, by simpa using hinj h⟩
  have : IsIntegrallyClosed L := isIntegrallyClosed_iff_isIntegrallyClosedIn T |>.mpr hclosed
  have hdom : IsDomain L := IsLocalRing.isDomain_of_isIntegrallyClosed
  have : Ring.DimensionLEOne L := ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩
  have hDD : IsDedekindDomain L := {}
  have hnf : ¬ IsField L := by
    intro hf
    exact nonZeroDivisors.ne_zero hreg
      (Ideal.mem_bot.mp ((isField_iff_maximalIdeal_eq.mp hf) ▸ hxm))
  exact ⟨hdom, ((IsDiscreteValuationRing.TFAE L hnf).out 3 1).mp hDD⟩

private theorem isUnit_of_integralClosure_map {B S : Type u} [CommRing B] [CommRing S]
    [Algebra B S] (hinj : Function.Injective (algebraMap B S)) {b : B}
    (hu : IsUnit (algebraMap B (integralClosure B S) b)) : IsUnit b := by
  let E := integralClosure B S
  have he : Function.Injective (algebraMap B E) := fun c d h =>
    hinj (congrArg (fun y : E => (y : S)) h)
  have heI : (algebraMap B E).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  exact (heI.isLocalHom he).map_nonunit b hu

/-- Relatively normalizing a finite-type ratio chart gives a finite-type chart with a DVR
stalk over the exceptional fibre. -/
theorem exists_normalized_chart [IsReduced A] [IsNoetherianRing A]
    [TauCeti.Ring.IsUniversallyJapanese A]
    {x : A} (B : Subalgebra A (Localization.Away x)) [Algebra.FiniteType A B]
    (hx : ¬ IsUnit (algebraMap A B x)) :
    ∃ D : Subalgebra A (Localization.Away x), B ≤ D ∧ D.FG ∧
      ∃ (q : Ideal D) (_ : q.IsPrime), algebraMap A D x ∈ q ∧
        ∃ _ : IsDomain (Localization.AtPrime q), IsDiscreteValuationRing (Localization.AtPrime q) := by
  let S := Localization.Away x
  have : IsReduced S := inferInstanceAs (IsReduced (Localization (Submonoid.powers x)))
  have : TauCeti.Ring.IsNagata B := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType A B
  have : IsLocalization.Away (algebraMap A B x) S := isLocalization_away_subalgebra x B
  have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  let E := integralClosure B S
  have hfin : Module.Finite B E := TauCeti.Ring.IsNagata.finite_integralClosure_of_isLocalization
    (Submonoid.powers (algebraMap A B x)) S
  let D : Subalgebra A S := E.restrictScalars A
  have hBD : B ≤ D := fun b hb => (show IsIntegral B b from
    isIntegral_algebraMap (x := (⟨b, hb⟩ : B)))
  have hEft : Algebra.FiniteType B E := Module.Finite.finiteType E
  have : Algebra.FiniteType A E :=
    Algebra.FiniteType.trans (S := B) ‹Algebra.FiniteType A B› hEft
  have hDft : Algebra.FiniteType A D := inferInstanceAs (Algebra.FiniteType A E)
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing A D
  have : IsReduced D := isReduced_of_injective D.val Subtype.val_injective
  have : IsIntegrallyClosedIn D S := inferInstanceAs (IsIntegrallyClosedIn E S)
  have : IsLocalization.Away (algebraMap A D x) S := isLocalization_away_subalgebra x D
  let dx := algebraMap A D x
  have hn : ¬ IsUnit dx := fun h =>
    hx (isUnit_of_integralClosure_map (B := B) (S := S) Subtype.val_injective h)
  have hreg : dx ∈ nonZeroDivisors D := (mem_nonZeroDivisors_iff_left).mpr fun a ha => by
    apply Subtype.val_injective
    have hu := IsLocalization.map_units S (⟨x, ⟨1, pow_one x⟩⟩ : Submonoid.powers x)
    exact (hu.mul_right_eq_zero).mp (congrArg Subtype.val ha)
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {dx})
    (fun h => hn (Ideal.span_singleton_eq_top.mp h))
  have : q.IsPrime := hq.isPrime
  exact ⟨D, hBD, (Subalgebra.fg_iff_finiteType D).mpr hDft, q, ‹_›,
    hq.1.2 (Ideal.mem_span_singleton_self dx), dvr_at_minimal_parameter (S := S) hreg hq⟩

end DartLean.J2CompletionChart
