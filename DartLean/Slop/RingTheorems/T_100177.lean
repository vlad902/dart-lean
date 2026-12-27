module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_114.Def
public import DartLean.RingProperties.P_116.Def
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingTheorems.T_635
public import DartLean.Slop.RingTheorems.T_100179
public import Mathlib.RingTheory.DedekindDomain.PID

@[expose] public section

universe u

namespace DartLean

/-! # `T_100177` — a regular semilocal domain is a UFD

**Citation** (`T_100177/CITE.yaml`): M. Nagata, *Local Rings*, Interscience (1962),
Corollary (28.8), p. 100: a regular semilocal domain is a UFD.

**Proof** (Kaplansky's criterion).  Let `Q ≠ 0` be prime, `0 ≠ a ∈ Q`, and `P ⊆ Q` a minimal prime
over `aR`; `P` has height `1` (Krull's PIT).  At every maximal `𝔪`, `P R_𝔪` is principal: if
`P ⊆ 𝔪` it is a height-one prime of the UFD `R_𝔪` (Auslander–Buchsbaum,
`TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`), otherwise it is the unit ideal.  Clearing
denominators over a finite generating set of `P` gives, for each `𝔪`, some `g ∈ P` and `t ∉ 𝔪` with
`g ∣ t i` for all `i ∈ P` (`exists_locally_dvd`).  This makes `P` an invertible fractional ideal
(`isUnit_coeIdeal_of_locally_dvd`), and an invertible ideal of a ring with finitely many maximal
ideals is principal (`Ideal.IsPrincipal.of_finite_maximals_of_isUnit`).  So `P = (g)` with `g`
prime, `g ∈ Q`.

**Generalization (`T_100177_of_directlyIrreducible`, `LOG_2.yaml`):** *regular ∧ semilocal ∧
directly irreducible ⟹ UFD* (with `Nontrivial`, free in DaRT): a regular ring is normal
(`T_635`) and Noetherian, so a connected one is a domain (`T_100179_domain`). -/

section Helpers

variable {R : Type u} [CommRing R]

/-- In a domain, if `I_𝔪 = g R_𝔪` "uniformly" at every maximal `𝔪` (some `g ∈ I`, `t ∉ 𝔪` with
`g ∣ t i` for all `i ∈ I`), then `I` is an invertible fractional ideal. -/
theorem isUnit_coeIdeal_of_locally_dvd [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ g ∈ I, ∃ t ∉ m, ∀ i ∈ I, g ∣ t * i) :
    IsUnit (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) := by
  set K := FractionRing R
  have hI0 : (I : FractionalIdeal (nonZeroDivisors R) K) ≠ 0 :=
    (FractionalIdeal.coeIdeal_eq_zero (K := K)).not.mpr hI
  rw [← FractionalIdeal.mul_inv_cancel_iff_isUnit]
  refine le_antisymm FractionalIdeal.mul_one_div_le_one ?_
  rw [FractionalIdeal.one_le]
  let D : Ideal R := Submodule.comap (Algebra.linearMap R K)
    ((I : FractionalIdeal (nonZeroDivisors R) K) * (I : FractionalIdeal (nonZeroDivisors R) K)⁻¹ :
      FractionalIdeal (nonZeroDivisors R) K).coeToSubmodule
  by_contra h1
  have hD : D ≠ ⊤ := by
    intro htop
    have : (1 : R) ∈ D := htop ▸ Submodule.mem_top
    simp only [D, Submodule.mem_comap, Algebra.linearMap_apply, map_one,
      FractionalIdeal.mem_coeToSubmodule] at this
    exact h1 this
  obtain ⟨m, hm, hDm⟩ := Ideal.exists_le_maximal D hD
  obtain ⟨g, hgI, t, htm, hdvd⟩ := h m hm
  have ht0 : t ≠ 0 := fun h0 => htm (h0 ▸ m.zero_mem)
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hI
    rw [eq_bot_iff]
    intro i hi
    obtain ⟨c, hc⟩ := hdvd i hi
    rw [zero_mul] at hc
    exact (Submodule.mem_bot R).mpr ((mul_eq_zero.mp hc).resolve_left ht0)
  have hgK : algebraMap R K g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hg0
  have hu : algebraMap R K t / algebraMap R K g ∈
      (I : FractionalIdeal (nonZeroDivisors R) K)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hI0]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    obtain ⟨c, hc⟩ := hdvd i hi
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨c, ?_⟩
    have hc' : algebraMap R K t * algebraMap R K i = algebraMap R K g * algebraMap R K c := by
      rw [← map_mul, ← map_mul, hc]
    rw [div_mul_eq_mul_div, eq_div_iff hgK, hc', mul_comm]
  have htD : t ∈ D := by
    simp only [D, Submodule.mem_comap, Algebra.linearMap_apply, FractionalIdeal.mem_coeToSubmodule]
    have : algebraMap R K t = algebraMap R K g * (algebraMap R K t / algebraMap R K g) :=
      (mul_div_cancel₀ _ hgK).symm
    rw [this]
    exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).mpr ⟨g, hgI, rfl⟩) hu
  exact htm (hDm htD)

/-- Pointwise local divisibility on a finitely generated ideal can be made uniform. -/
theorem exists_uniform_dvd [IsNoetherianRing R] (I m : Ideal R) [hm : m.IsPrime] (a : R)
    (h : ∀ i ∈ I, ∃ t ∉ m, a ∣ t * i) : ∃ T ∉ m, ∀ i ∈ I, a ∣ T * i := by
  classical
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian I : I.FG)
  have hFI : ∀ f ∈ F, f ∈ I := fun f hf => hF ▸ Submodule.subset_span hf
  choose! t ht hdvd using fun f (hf : f ∈ F) => h f (hFI f hf)
  refine ⟨∏ f ∈ F, t f, ?_, ?_⟩
  · intro hmem
    obtain ⟨f, hf, hfm⟩ := (hm.prod_mem_iff).mp hmem
    exact ht f hf hfm
  · intro i hi
    rw [← hF] at hi
    induction hi using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ := hdvd x hx
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem t hx
      exact ⟨c * d, by rw [hd]; linear_combination d * hc⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact dvd_add hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, mul_left_comm]
      exact dvd_mul_of_dvd_right hx r

/-- **Local principality of a height-one prime of a regular domain**, in uniform form. -/
theorem exists_locally_dvd [IsDomain R] [IsRegularRing R] {P : Ideal R} [hP : P.IsPrime]
    (hPh : P.height = 1) (m : Ideal R) [hm : m.IsMaximal] :
    ∃ g ∈ P, ∃ t ∉ m, ∀ i ∈ P, g ∣ t * i := by
  by_cases hPm : P ≤ m
  · set A := Localization.AtPrime m
    have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization m
    have : IsDomain A := isDomain_of_isRegularLocalRing A
    have : UniqueFactorizationMonoid A := inferInstance
    have hdisj : Disjoint (m.primeCompl : Set R) (P : Set R) :=
      Set.disjoint_compl_left_iff_subset.mpr hPm
    have hmapprime : (P.map (algebraMap R A)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl A P hP hdisj
    have hcomap : (P.map (algebraMap R A)).under R = P :=
      IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A hP hdisj
    have hmapheight : (P.map (algebraMap R A)).height = 1 := by
      rw [← IsLocalization.height_under m.primeCompl (P.map (algebraMap R A)), hcomap, hPh]
    obtain ⟨z, hz⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hmapheight).principal
    have hzmem : z ∈ P.map (algebraMap R A) := by
      rw [hz]; exact Submodule.mem_span_singleton_self z
    obtain ⟨⟨a, s⟩, has⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl A).mp hzmem
    have hinj : Function.Injective (algebraMap R A) :=
      IsLocalization.injective A m.primeCompl_le_nonZeroDivisors
    refine ⟨a, a.property, ?_⟩
    refine exists_uniform_dvd P m a fun i hi => ?_
    have himem : algebraMap R A i ∈ P.map (algebraMap R A) := Ideal.mem_map_of_mem _ hi
    rw [hz, Ideal.mem_span_singleton'] at himem
    obtain ⟨w, hw⟩ := himem
    obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj m.primeCompl w
    refine ⟨((t * s : m.primeCompl) : R), (t * s).property, c, hinj ?_⟩
    simp only [Submonoid.coe_mul, map_mul] at hct has ⊢
    rw [← hw, ← has, ← hct]
    ring
  · obtain ⟨a, haP, ham⟩ := not_le_iff_exists_mem_notMem.mp hPm
    exact ⟨a, haP, a, ham, fun i _ => dvd_mul_right a i⟩

/-- **A regular semilocal domain is a UFD.** -/
theorem uniqueFactorizationMonoid_of_isRegularRing_of_finite_maximals [IsDomain R]
    [IsRegularRing R] (hfin : {I : Ideal R | I.IsMaximal}.Finite) :
    UniqueFactorizationMonoid R := by
  rw [UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime]
  intro Q hQ hQp
  obtain ⟨a, haQ, ha0⟩ := Q.ne_bot_iff.mp hQ
  obtain ⟨P, hPmin, hPQ⟩ :=
    Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr haQ)
  have hPp : P.IsPrime := hPmin.1.1
  have haP : a ∈ P := hPmin.1.2 (Ideal.mem_span_singleton_self a)
  have hPne : P ≠ ⊥ := fun h ↦ ha0 (by simpa [h] using haP)
  have hPheight : P.height = 1 := by
    refine le_antisymm ?_ ?_
    · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) P hPmin
    · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      exact hPne
  have hunit := isUnit_coeIdeal_of_locally_dvd hPne fun m hm => exists_locally_dvd hPheight m
  obtain ⟨g, hg⟩ := (Ideal.IsPrincipal.of_finite_maximals_of_isUnit hfin hunit).principal
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hPne (by simpa using hg)
  have hgP : g ∈ P := by rw [hg]; exact Submodule.mem_span_singleton_self g
  have hspan : Ideal.span {g} = P := hg.symm
  exact ⟨g, hPQ hgP, (Ideal.span_singleton_prime hg0).mp (hspan ▸ hPp)⟩

end Helpers

variable {R : Type u} [Ring R]

/-- **T_100177** (DaRT side codes `0, 0, 0 ⟹ 0`): *regular ∧ semilocal ∧ domain ⟹ unique
factorization domain*. -/
theorem T_100177_domain : P_116 R ∧ P_24 R ∧ P_8 R → P_114 R := by
  rintro ⟨⟨hcomm, hreg⟩, hsl, hdom⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsDomain R := hdom
  have hmax : {I : Ideal R | I.IsMaximal}.Finite := by
    by_contra hinf
    exact SemilocalRefute.not_P_24_of_infinite_maximal hinf hsl
  exact ⟨hcomm, hdom, uniqueFactorizationMonoid_of_isRegularRing_of_finite_maximals hmax⟩

/-- **T_100177 generalization** (`T_100177/LOG_2.yaml`, codes `0, 0, 0 ⟹ 0`): *regular ∧ semilocal ∧
directly irreducible ⟹ unique factorization domain* (nontrivial rings, as DaRT assumes). -/
@[dart_ring_theorem]
theorem T_100177 [Nontrivial R] : P_116 R ∧ P_24 R ∧ P_38 R → P_114 R := by
  rintro ⟨h116, hsl, h38⟩
  obtain ⟨hcomm, hreg⟩ := id h116
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hnoeth : P_64.left R := (inferInstance : IsNoetherianRing R)
  have h8 : P_8 R := T_100179 ⟨T_635 h116, hnoeth,
    RingProperty.right_of_isMulCommutative hcomm hnoeth, h38⟩
  exact T_100177_domain ⟨h116, hsl, h8⟩

end DartLean
