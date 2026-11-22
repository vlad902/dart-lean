module

public import DartLean.Slop.Excellence.NagataStep5
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

/-! # Nagata's theorem, Step 5: `R[x] ⊆ K` is N-1

Stacks [0334](https://stacks.math.columbia.edu/tag/0334) (Algebra, Proposition 10.162.15),
Step 5, statement (***): *if `R` is a normal Nagata domain with fraction field `K` and `x ∈ K`,
then `S = R[x] ⊆ K` is N-1* (`NagataStep5.isN1_adjoin`).

The proof follows Stacks' use of Stacks [0333](https://stacks.math.columbia.edu/tag/0333)
(`isN1_of_forall_isMaximal`).  Writing `x = b / a`, `S_a = R_a` is normal.  At a maximal ideal `𝔪`
of `S` we replace Stacks' passage to a splitting field by a simpler device.  Choose `h ∈ R[X]` with
`h(x) ∈ 𝔪` whose leading coefficient `c` is not in `𝔪` (`exists_aeval_mem_leadingCoeff_notMem`,
which uses only that `S / 𝔪` is a field).  Put `w = h(x)`, `S₀ = R[w] ⊆ S` and `𝔪₀ = 𝔪 ∩ S₀`.
The local core `isReduced_localCompletion_atPrime_adjoin` (with `w ∈ 𝔪₀`) makes `(S₀)_{𝔪₀}`
analytically unramified, hence N-1.  In `(S₀)_{𝔪₀}` the element `c` is a unit, so `x` is integral
over `(S₀)_{𝔪₀}` (it is a root of `h(X) - w`).  Every element of `S_𝔪` is then `b / u` with `b, u`
integral over `(S₀)_{𝔪₀}`, and `isN1_of_isFractionMap_of_forall_exists` transfers N-1 to `S_𝔪`.
-/

universe u

namespace DartLean

namespace NagataStep5

open Polynomial

open scoped nonZeroDivisors

/-! ### Transfer of N-1 along "localized integral" extensions -/

/-- If every element of `C` is `b / u` with `b, u ∈ C` integral over `A` and `u` a unit, then any
`z` integral over `C` has a multiple `u z` integral over `A`, with `u` a unit of `C` integral over
`A`. -/
theorem exists_isUnit_isIntegral_mul {A C F : Type*} [CommRing A] [CommRing C] [Field F]
    [Algebra A C] [Algebra C F] [Algebra A F] [IsScalarTower A C F]
    (hint : ∀ c : C, ∃ b u : C, IsUnit u ∧ IsIntegral A u ∧ IsIntegral A b ∧ c * u = b)
    {z : F} (hz : IsIntegral C z) :
    ∃ u : C, IsUnit u ∧ IsIntegral A u ∧ IsIntegral A (algebraMap C F u * z) := by
  classical
  obtain ⟨p, hpm, hp⟩ := hz
  choose b v hv hvA hbA hbv using hint
  set n := p.natDegree
  set u : C := ∏ i ∈ Finset.range n, v (p.coeff i) with hu_def
  have hu : IsUnit u := Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    fun i _ => hv _
  have huA : IsIntegral A u := Finset.prod_induction _ (IsIntegral A)
    (fun _ _ => IsIntegral.mul) isIntegral_one fun i _ => hvA _
  have hcu : ∀ i < n, IsIntegral A (p.coeff i * u) := by
    intro i hi
    have hmem : i ∈ Finset.range n := Finset.mem_range.mpr hi
    rw [hu_def, ← Finset.mul_prod_erase _ _ hmem, ← mul_assoc, hbv]
    exact (hbA _).mul (Finset.prod_induction _ (IsIntegral A) (fun _ _ => IsIntegral.mul)
      isIntegral_one fun j _ => hvA _)
  have hn : n ≠ 0 := by
    intro h0
    rw [hpm.natDegree_eq_zero.mp h0, eval₂_one] at hp
    exact one_ne_zero hp
  have hq : (p.scaleRoots u).Monic := (monic_scaleRoots_iff u).mpr hpm
  have hcoeff : ∀ i, IsIntegral A ((p.scaleRoots u).coeff i) := by
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i n with hi | rfl | hi
    · obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
      rw [hk, pow_succ', ← mul_assoc]
      exact (hcu i hi).mul (huA.pow k)
    · rw [Nat.sub_self, pow_zero, mul_one, hpm.coeff_natDegree]
      exact isIntegral_one
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact isIntegral_zero
  refine ⟨u, hu, huA, ?_⟩
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := (p.scaleRoots u).map (algebraMap C F))
    (hq.map _) ?_ ?_ ?_
  · rw [hq.natDegree_map, natDegree_scaleRoots]
    exact hn
  · rw [eval_map]
    rw [scaleRoots_eval₂_eq_zero (algebraMap C F) hp]
    exact isIntegral_zero
  · intro i
    rw [coeff_map]
    exact (hcoeff i).map (IsScalarTower.toAlgHom A C F)

/-- **N-1 transfers along a "localized integral" extension with the same fraction field.**
Let `A → C` be an injective map of domains such that every element of `C` is a fraction of
elements of `A`, and every element of `C` is `b / u` with `b, u ∈ C` integral over `A` and `u` a
unit of `C`.  If `A` is N-1, so is `C`: the integral closure of `C` in its fraction field is spanned
by that of `A`. -/
theorem isN1_of_isFractionMap_of_forall_exists {A C : Type u} [CommRing A] [IsDomain A]
    [CommRing C] [IsDomain C] [Algebra A C] (hinj : Function.Injective (algebraMap A C))
    (hA : IsN1 A) (hfrac : IsFractionMap (algebraMap A C))
    (hint : ∀ c : C, ∃ b u : C, IsUnit u ∧ IsIntegral A u ∧ IsIntegral A b ∧ c * u = b) :
    IsN1 C := by
  intro F _ _ _
  let _ : Algebra A F := ((algebraMap C F).comp (algebraMap A C)).toAlgebra
  have _ : IsScalarTower A C F := IsScalarTower.of_algebraMap_eq' rfl
  have hAF : Function.Injective (algebraMap A F) := (IsFractionRing.injective C F).comp hinj
  have _ : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr hAF
  have hCF := IsFractionRing.injective C F
  have _ : IsFractionRing A F := IsFractionRing.of_field A F fun z => by
    obtain ⟨c₁, c₂, hc₂, rfl⟩ := IsFractionRing.div_surjective (A := C) z
    obtain ⟨a₁, a₂, ha₂, h₁⟩ := hfrac c₁
    obtain ⟨a₃, a₄, ha₄, h₂⟩ := hfrac c₂
    have hc₂0 : algebraMap C F c₂ ≠ 0 :=
      (map_ne_zero_iff _ hCF).mpr (nonZeroDivisors.ne_zero hc₂)
    have e : ∀ a, algebraMap A F a = algebraMap C F (algebraMap A C a) := fun a => rfl
    have h₁' := congrArg (algebraMap C F) h₁
    have h₂' := congrArg (algebraMap C F) h₂
    rw [map_mul] at h₁' h₂'
    have ha₂' : algebraMap C F (algebraMap A C a₂) ≠ 0 := (map_ne_zero_iff _ hCF).mpr ha₂
    have ha₄' : algebraMap C F (algebraMap A C a₄) ≠ 0 := (map_ne_zero_iff _ hCF).mpr ha₄
    have ha₃' : algebraMap C F (algebraMap A C a₃) ≠ 0 := by
      rw [← h₂']; exact mul_ne_zero ha₄' hc₂0
    refine ⟨a₁ * a₄, a₂ * a₃, ?_⟩
    rw [e, e, map_mul, map_mul, map_mul, map_mul, div_eq_div_iff hc₂0 (mul_ne_zero ha₂' ha₃')]
    linear_combination (algebraMap C F (algebraMap A C a₃)) * h₁' -
      (algebraMap C F (algebraMap A C a₁)) * h₂'
  obtain ⟨s, hs⟩ := (hA F).fg_top
  set T : Submodule C F := Submodule.span C (Subtype.val '' (s : Set (integralClosure A F)))
  have hT : Subalgebra.toSubmodule (integralClosure C F) = T := by
    refine le_antisymm (fun z hz => ?_) ?_
    · obtain ⟨u, hu, -, huz⟩ := exists_isUnit_isIntegral_mul hint (z := z) hz
      have hmem : algebraMap C F u * z ∈ Submodule.span A
          (Subtype.val '' (s : Set (integralClosure A F))) := by
        have h0 : (⟨_, huz⟩ : integralClosure A F) ∈ Submodule.span A (s : Set _) := by
          rw [hs]; trivial
        have h1 := Submodule.mem_map_of_mem
          (f := (Subalgebra.toSubmodule (integralClosure A F)).subtype) h0
        rwa [Submodule.map_span] at h1
      have hmemC : algebraMap C F u * z ∈ T := Submodule.span_le_restrictScalars A C _ hmem
      obtain ⟨u', hu'⟩ := hu.exists_left_inv
      have hz' : z = u' • (algebraMap C F u * z) := by
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hu', map_one, one_mul]
      rw [hz']
      exact T.smul_mem u' hmemC
    · rw [Submodule.span_le]
      rintro _ ⟨y, -, rfl⟩
      exact (y.property : IsIntegral A (y : F)).tower_top
  have hfg : (Subalgebra.toSubmodule (integralClosure C F)).FG :=
    hT ▸ Submodule.fg_span (s.finite_toSet.image _)
  exact Module.Finite.iff_fg.mpr hfg

/-! ### The ring `S = R[x] ⊆ K` -/

variable {R : Type u} [CommRing R] [IsDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Every element of `R[x] ⊆ K` is a fraction of elements of `R`. -/
theorem isFractionMap_adjoin (x : K) : IsFractionMap (algebraMap R (Algebra.adjoin R {x})) := by
  intro t
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := R) (t : K)
  have hsK : algebraMap R K s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hs)
  refine ⟨r, s, fun h => hsK (congrArg Subtype.val h), Subtype.ext ?_⟩
  change algebraMap R K s * (t : K) = algebraMap R K r
  rw [← hrs, mul_div_cancel₀ _ hsK]

omit [IsDomain R] [IsFractionRing R K] in
/-- With `x * a = b`, every element of `R[x]` becomes an element of `R` after multiplying by a
power of `a`. -/
theorem exists_pow_mul_eq_algebraMap (x : K) (a b : R)
    (hx : x * algebraMap R K a = algebraMap R K b) (t : Algebra.adjoin R {x}) :
    ∃ (k : ℕ) (r : R), algebraMap R K a ^ k * (t : K) = algebraMap R K r := by
  obtain ⟨t, ht⟩ := t
  change ∃ (k : ℕ) (r : R), algebraMap R K a ^ k * t = algebraMap R K r
  induction ht using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨1, b, by rw [pow_one, mul_comm, hx]⟩
  | algebraMap r => exact ⟨0, r, by rw [pow_zero, one_mul]⟩
  | add y z _ _ hy hz =>
    obtain ⟨k, r, hr⟩ := hy
    obtain ⟨l, s, hs⟩ := hz
    refine ⟨k + l, r * a ^ l + s * a ^ k, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hr, ← hs]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨k, r, hr⟩ := hy
    obtain ⟨l, s, hs⟩ := hz
    refine ⟨k + l, r * s, ?_⟩
    rw [map_mul, ← hr, ← hs]
    ring

/-- **Hypothesis (1) of Stacks 0333 for `R[x]`.**  With `x = b / a`, `R[x]_a = R_a` is normal. -/
theorem isNormalRing_away_adjoin [IsIntegrallyClosed R] (x : K) (a b : R) (ha : a ≠ 0)
    (hx : x * algebraMap R K a = algebraMap R K b) :
    IsNormalRing (Localization.Away (algebraMap R (Algebra.adjoin R {x}) a)) := by
  set S := Algebra.adjoin R {x}
  set f := algebraMap R S a
  set L := Localization.Away f
  have hRS : Function.Injective (algebraMap R S) := by
    intro r s hrs
    exact IsFractionRing.injective R K (congrArg Subtype.val hrs)
  have hf0 : f ≠ 0 := (map_ne_zero_iff _ hRS).mpr ha
  have hpow : Submonoid.powers f ≤ S⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hf0)
  have hSL : Function.Injective (algebraMap S L) := IsLocalization.injective L hpow
  have _ : IsDomain L := IsLocalization.isDomain_localization hpow
  have hloc : IsLocalization (Submonoid.powers a) L := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [IsScalarTower.algebraMap_apply R S L, map_pow, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := L) f).pow n
    · intro z
      obtain ⟨⟨s, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f) z
      obtain ⟨k, r, hr⟩ := exists_pow_mul_eq_algebraMap x a b hx s
      have hr' : algebraMap R S a ^ k * s = algebraMap R S r := Subtype.ext (by
        rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; exact hr)
      refine ⟨⟨r, ⟨a ^ (k + n), n + k, by rw [add_comm]⟩⟩, ?_⟩
      change z * algebraMap R L (a ^ (k + n)) = algebraMap R L r
      rw [IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R S L r, ← hr',
        map_pow, pow_add, map_mul, map_mul, ← hz]
      ring
    · intro r s hrs
      refine ⟨1, ?_⟩
      rw [IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R S L s] at hrs
      rw [hRS (hSL hrs)]
  have _ : IsIntegrallyClosed L :=
    isIntegrallyClosed_of_isLocalization L (Submonoid.powers a) (by
      rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ha))
  intro P _
  exact ⟨IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors,
    isIntegrallyClosed_of_isLocalization _ P.primeCompl P.primeCompl_le_nonZeroDivisors⟩

omit [IsDomain R] [IsFractionRing R K] in
/-- **A polynomial relation with unit leading coefficient.**  At a maximal ideal `𝔪` of `R[x]`
there is `h ∈ R[X]` with `h(x) ∈ 𝔪` whose leading coefficient is not in `𝔪` (the residue field
`R[x] / 𝔪` is a field generated by `x̄`, so `x̄` is algebraic over the image of `R`). -/
theorem exists_aeval_mem_leadingCoeff_notMem (x : K) (m : Ideal (Algebra.adjoin R {x}))
    [hm : m.IsMaximal] : ∃ h : R[X], aeval (gen (R := R) x) h ∈ m ∧
      algebraMap R (Algebra.adjoin R {x}) h.leadingCoeff ∉ m := by
  classical
  have h1 : (1 : Algebra.adjoin R {x}) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h)
  -- some polynomial with a coefficient outside `𝔪`
  have hex : ∃ P : R[X], aeval (gen (R := R) x) P ∈ m ∧
      ∃ i, algebraMap R (Algebra.adjoin R {x}) (P.coeff i) ∉ m := by
    by_cases hx : gen (R := R) x ∈ m
    · exact ⟨X, by rwa [aeval_X], 1, by rwa [coeff_X_one, map_one]⟩
    · obtain ⟨y, i, hi, hyi⟩ := hm.exists_inv hx
      obtain ⟨q, rfl⟩ := exists_aeval_gen_eq x y
      refine ⟨q * X - 1, ?_, 0, ?_⟩
      · rw [map_sub, map_mul, aeval_X, map_one, ← hyi]
        simpa using m.neg_mem hi
      · rwa [coeff_sub, coeff_mul_X_zero, AddMonoidAlgebra.coeff_one_zero, zero_sub, map_neg, map_one,
          m.neg_mem_iff]
  obtain ⟨P, hP, hPi⟩ := hex
  -- strip leading coefficients lying in `𝔪`
  suffices H : ∀ N (P : R[X]), P.natDegree = N → aeval (gen (R := R) x) P ∈ m →
      (∃ i, algebraMap R (Algebra.adjoin R {x}) (P.coeff i) ∉ m) → ∃ h : R[X],
        aeval (gen (R := R) x) h ∈ m ∧ algebraMap R (Algebra.adjoin R {x}) h.leadingCoeff ∉ m from
    H _ P rfl hP hPi
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro P hN hP ⟨i, hi⟩
    by_cases hlc : algebraMap R (Algebra.adjoin R {x}) P.leadingCoeff ∈ m
    swap
    · exact ⟨P, hP, hlc⟩
    have hin : i ≠ P.natDegree := by
      rintro rfl; exact hi hlc
    have hi' : algebraMap R (Algebra.adjoin R {x}) (P.eraseLead.coeff i) ∉ m := by
      rwa [eraseLead_coeff_of_ne _ hin]
    have hne : P.eraseLead ≠ 0 := by
      rintro h0; rw [h0, coeff_zero, map_zero] at hi'; exact hi' m.zero_mem
    have hlt : P.eraseLead.natDegree < N := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
      · exact hN ▸ h
      · exact absurd h hne
    refine ih _ hlt _ rfl ?_ ⟨i, hi'⟩
    have hsplit := eraseLead_add_monomial_natDegree_leadingCoeff P
    have hval : aeval (gen (R := R) x) P.eraseLead = aeval (gen (R := R) x) P -
        algebraMap R (Algebra.adjoin R {x}) P.leadingCoeff * gen (R := R) x ^ P.natDegree := by
      have e := congrArg (aeval (gen (R := R) x)) hsplit
      rw [map_add, aeval_monomial] at e
      linear_combination e
    rw [hval]
    exact m.sub_mem hP (m.mul_mem_right _ hlc)

/-- A local homomorphism of localizations at primes induced by an injective map into a domain is
injective. -/
private theorem localRingHom_injective {S T : Type*} [CommRing S] [CommRing T] [IsDomain T]
    (p : Ideal S) [p.IsPrime] (q : Ideal T) [q.IsPrime] (f : S →+* T)
    (hf : Function.Injective f) (hpq : p = q.comap f) :
    Function.Injective (Localization.localRingHom p q f hpq) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Localization.AtPrime p) p.primeCompl z
  rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨c, hcm⟩, hc0⟩ := hz
  have hc0' : c ≠ 0 := fun h0 => hcm (h0 ▸ q.zero_mem)
  have hs : f s = 0 := (mul_eq_zero.mp hc0).resolve_left hc0'
  change IsLocalization.mk' (Localization.AtPrime p) s t = 0
  rw [hf (hs.trans (map_zero f).symm), IsLocalization.mk'_zero]

/-- If `y` is a root of `h(X) - w₀` (coefficients pushed along `f : R → A`) and the leading
coefficient of `h` becomes a unit in `A`, then `y` is integral over `A`. -/
private theorem isIntegral_of_eval₂_eq_algebraMap {R A C : Type*} [CommRing R] [CommRing A]
    [Nontrivial A] [CommRing C] [Algebra A C] (f : R →+* A) (g : R →+* C)
    (hfg : (algebraMap A C).comp f = g) (h : R[X]) (hdeg : 0 < h.natDegree)
    (hcU : IsUnit (f h.leadingCoeff)) (y : C) (w₀ : A) (hy : eval₂ g y h = algebraMap A C w₀) :
    IsIntegral A y := by
  set Q : A[X] := h.map f - Polynomial.C w₀
  have hQ : aeval y Q = 0 := by
    rw [aeval_def, eval₂_sub, eval₂_C, eval₂_map, hfg, hy, sub_self]
  have hne : f h.leadingCoeff ≠ 0 := hcU.ne_zero
  have hlc : Q.leadingCoeff = f h.leadingCoeff := by
    have hdm : (h.map f).natDegree = h.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hne
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_map_of_leadingCoeff_ne_zero _ hne]
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (hdm ▸ hdeg))
  have h1 := isIntegral_leadingCoeff_smul Q y hQ
  rw [hlc] at h1
  obtain ⟨v, hv⟩ := hcU.exists_left_inv
  have hx' : y = algebraMap A C v * (f h.leadingCoeff • y) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hv, map_one, one_mul]
  rw [hx']
  exact isIntegral_algebraMap.mul h1

/-- If `g ∘ f` has the fraction property, so does `g`. -/
private theorem isFractionMap_of_comp {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    (f : R →+* A) (g : A →+* C) (h : IsFractionMap (g.comp f)) : IsFractionMap g := by
  intro c
  obtain ⟨r, s, hs, hrs⟩ := h c
  exact ⟨f r, f s, hs, hrs⟩

omit [IsDomain R] [IsFractionRing R K] in
/-- If the generator of `R[x]` and the image of `R` map to elements of `C` integral over `A`, then
all of `R[x]` does. -/
private theorem isIntegral_algebraMap_adjoin (x : K) {A C : Type*} [CommRing A] [CommRing C]
    [Algebra A C] [Algebra (Algebra.adjoin R {x}) C] (f : R →+* A)
    (hf : ∀ r : R, algebraMap A C (f r) = algebraMap (Algebra.adjoin R {x}) C (algebraMap R _ r))
    (hx : IsIntegral A (algebraMap (Algebra.adjoin R {x}) C (gen (R := R) x)))
    (s : Algebra.adjoin R {x}) : IsIntegral A (algebraMap (Algebra.adjoin R {x}) C s) := by
  obtain ⟨z, hz⟩ := s
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hx
  | algebraMap r =>
    change IsIntegral A (algebraMap (Algebra.adjoin R {x}) C (algebraMap R _ r))
    rw [← hf]
    exact isIntegral_algebraMap
  | add y z hy hz ihy ihz =>
    change IsIntegral A (algebraMap (Algebra.adjoin R {x}) C (⟨y, hy⟩ + ⟨z, hz⟩))
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    change IsIntegral A (algebraMap (Algebra.adjoin R {x}) C (⟨y, hy⟩ * ⟨z, hz⟩))
    rw [map_mul]
    exact ihy.mul ihz

section Main

variable [IsIntegrallyClosed R]

/-- **Stacks 0334, Step 5, at a maximal ideal.**  For `R` a normal Nagata domain, `x ∈ K` and `𝔪`
a maximal ideal of `S = R[x]`, the local ring `S_𝔪` is N-1. -/
theorem isN1_atMaximal_adjoin (hR : IsNagata R) (x : K) (m : Ideal (Algebra.adjoin R {x}))
    [m.IsMaximal] : IsN1 (Localization.AtPrime m) := by
  classical
  have := hR.isNoetherianRing
  obtain ⟨h, hhm, hc⟩ := exists_aeval_mem_leadingCoeff_notMem x m
  set w : K := aeval x h with hw
  have hcoe : ((aeval (gen (R := R) x) h : Algebra.adjoin R {x}) : K) = w :=
    aeval_subalgebra_coe h _ (gen (R := R) x)
  have hwS : w ∈ Algebra.adjoin R {x} := hcoe ▸ (aeval (gen (R := R) x) h).property
  have hle : Algebra.adjoin R {w} ≤ Algebra.adjoin R {x} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hwS)
  set ι := Subalgebra.inclusion hle
  have hιw : ι (gen (R := R) w) = aeval (gen (R := R) x) h := Subtype.ext hcoe.symm
  set M₀ : Ideal (Algebra.adjoin R {w}) := m.comap (ι : Algebra.adjoin R {w} →+* _)
  have _ : M₀.IsPrime := Ideal.comap_isPrime _ _
  have hwM : gen (R := R) w ∈ M₀ := by
    change ι (gen (R := R) w) ∈ m
    rw [hιw]; exact hhm
  have _ := isNoetherianRing_adjoin (R := R) w
  have _ : IsNoetherianRing (Localization.AtPrime M₀) :=
    IsLocalization.isNoetherianRing M₀.primeCompl _ inferInstance
  have _ : IsDomain (Localization.AtPrime M₀) :=
    IsLocalization.isDomain_localization M₀.primeCompl_le_nonZeroDivisors
  have _ : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have hA : IsN1 (Localization.AtPrime M₀) :=
    isN1_of_isReduced_localCompletion (isReduced_localCompletion_atPrime_adjoin w M₀ hR hwM)
  set A := Localization.AtPrime M₀
  set C := Localization.AtPrime m
  set φ : A →+* C := Localization.localRingHom M₀ m (ι : Algebra.adjoin R {w} →+* _) rfl
  let _ : Algebra A C := φ.toAlgebra
  have hφ : ∀ z : Algebra.adjoin R {w}, algebraMap A C (algebraMap _ A z) =
      algebraMap (Algebra.adjoin R {x}) C (ι z) := fun z =>
    Localization.localRingHom_to_map _ _ _ _ z
  have hφR : ∀ r : R, algebraMap A C (algebraMap R A r) =
      algebraMap (Algebra.adjoin R {x}) C (algebraMap R _ r) := by
    intro r
    rw [IsScalarTower.algebraMap_apply R (Algebra.adjoin R {w}) A, hφ]
    congr 1
  -- `A → C` is injective
  have hinj : Function.Injective (algebraMap A C) :=
    localRingHom_injective (S := Algebra.adjoin R {w}) (T := Algebra.adjoin R {x}) M₀ m ι.toRingHom
      (Subalgebra.inclusion_injective hle) rfl
  -- every element of `C` is a fraction of elements of `A`
  have hcomp : (algebraMap A C).comp (algebraMap R A) =
      (algebraMap (Algebra.adjoin R {x}) C).comp (algebraMap R _) := RingHom.ext hφR
  have hfrac : IsFractionMap (algebraMap A C) := by
    refine isFractionMap_of_comp (algebraMap R A) (algebraMap A C) ?_
    rw [hcomp]
    exact (isFractionMap_adjoin (R := R) x).localization (C := C) m.primeCompl
      m.primeCompl_le_nonZeroDivisors
  -- `x` is integral over `A`: it is a root of `h(X) - w`, whose leading coefficient is a unit
  set c := h.leadingCoeff
  have hcU : IsUnit (algebraMap R A c) := by
    rw [IsScalarTower.algebraMap_apply R (Algebra.adjoin R {w}) A]
    refine IsLocalization.map_units A (⟨algebraMap R _ c, ?_⟩ : M₀.primeCompl)
    change ι (algebraMap R _ c) ∉ m
    rw [ι.commutes]; exact hc
  have hdeg : 0 < h.natDegree := by
    by_contra H0
    have h0 : h.natDegree = 0 := by omega
    have hC : h = Polynomial.C c := by
      rw [eq_C_of_natDegree_eq_zero h0]
      simp [c, leadingCoeff, h0]
    rw [hC, aeval_C] at hhm
    exact hc hhm
  set xC := algebraMap (Algebra.adjoin R {x}) C (gen (R := R) x)
  have hxint : IsIntegral A xC := by
    refine isIntegral_of_eval₂_eq_algebraMap (algebraMap R A)
      ((algebraMap (Algebra.adjoin R {x}) C).comp (algebraMap R _)) hcomp h hdeg hcU
      xC (algebraMap _ A (gen (R := R) w)) ?_
    rw [← hom_eval₂, ← aeval_def, ← hιw, hφ]
  -- hence all of `S = R[x]` is integral over `A`
  have key := isIntegral_algebraMap_adjoin x (algebraMap R A) hφR hxint
  have hint : ∀ c : C, ∃ b u : C, IsUnit u ∧ IsIntegral A u ∧ IsIntegral A b ∧ c * u = b := by
    intro c
    obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S := C) m.primeCompl c
    exact ⟨algebraMap (Algebra.adjoin R {x}) C s, algebraMap (Algebra.adjoin R {x}) C t,
      IsLocalization.map_units C t, key t.val, key s, IsLocalization.mk'_spec C s t⟩
  exact isN1_of_isFractionMap_of_forall_exists hinj hA hfrac hint

/-- **Stacks [0334](https://stacks.math.columbia.edu/tag/0334), Step 5 (statement (***))**: if `R`
is a normal Nagata domain with fraction field `K` and `x ∈ K`, then `R[x] ⊆ K` is N-1. -/
theorem isN1_adjoin (hR : IsNagata R) (x : K) : IsN1 (Algebra.adjoin R {x}) := by
  have := hR.isNoetherianRing
  have _ := isNoetherianRing_adjoin (R := R) x
  obtain ⟨b, a, ha, hab⟩ := IsFractionRing.div_surjective (A := R) x
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  have hx : x * algebraMap R K a = algebraMap R K b := by rw [← hab, div_mul_cancel₀ _ haK]
  exact isN1_of_forall_isMaximal ⟨algebraMap R _ a, fun h => haK (congrArg Subtype.val h),
    isNormalRing_away_adjoin x a b ha0 hx⟩ fun m _ => isN1_atMaximal_adjoin hR x m

end Main

end NagataStep5

end DartLean
