module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.Slop.RingTheorems.T_100370
public import DartLean.Slop.RingTheorems.T_100708.FieldIdempotentJ0
public import DartLean.Slop.RingTheorems.T_101415.Spectrum
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

namespace DartLean

/-! # A field criterion for directly irreducible J-2 rings

A nonempty open regular locus in a Jacobson ring contains a maximal point.
Finiteness of the minimal primes allows shrinking its regular neighborhood
to a domain localization away from a single element `g`. Taking `c` with
`cg = 1` modulo the maximal ideal, principal injectivity forces `1 - cg`
to vanish in that localization. A power of `cg` is then a nonzero idempotent,
so direct irreducibility makes `g` a unit. The ring is therefore a domain in
which every nonzero element is a unit.

The statement is an equivalence since all the hypotheses hold in a field.
The forward criterion uses the direct proof below. No published
source is known.
-/

namespace J2PrincipalField

variable {R : Type*} [CommRing R]

private theorem exists_regular_maximal [IsJacobsonRing R]
    (h : ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R) :
    ∃ m : PrimeSpectrum R, m.asIdeal.IsMaximal ∧ m ∈ regularLocus R := by
  obtain ⟨U, hU, ⟨p, hp⟩, hreg⟩ := h
  obtain ⟨g, ⟨g, rfl⟩, hpg, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU p hp
  have hpg' : g ∉ p.asIdeal := hpg
  have hnot : g ∉ p.asIdeal.jacobson := by
    simpa only [isJacobsonRing_iff_prime_eq.mp inferInstance p.asIdeal p.isPrime] using hpg'
  rw [Ideal.jacobson, Ideal.mem_sInf] at hnot
  push Not at hnot
  obtain ⟨m, ⟨_, hm⟩, hgm⟩ := hnot
  exact ⟨⟨m, hm.isPrime⟩, hm, hreg (hg hgm)⟩

private theorem exists_domain_away (hJ : IsJ2 R) (m : PrimeSpectrum R)
    (hm : m ∈ regularLocus R) :
    ∃ g ∉ m.asIdeal, IsDomain (Localization.Away g) := by
  classical
  let f := algebraMap R (Localization.AtPrime m.asIdeal)
  have : IsRegularLocalRing (Localization.AtPrime m.asIdeal) := hm
  have := isDomain_of_isRegularLocalRing (Localization.AtPrime m.asIdeal)
  obtain ⟨p, hp, hpm⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := m.asIdeal) bot_le
  have unique (q : Ideal R) (hq : q ∈ minimalPrimes R) (hqm : q ≤ m.asIdeal) : q = p := by
    have underBot (q : Ideal R) (hq : q ∈ minimalPrimes R) (hqm : q ≤ m.asIdeal) :
        (⊥ : Ideal (Localization.AtPrime m.asIdeal)).comap f = q := by
      have : q.IsPrime := hq.isPrime
      have hcomap := Ideal.under_map_of_isLocalizationAtPrime m.asIdeal (S := Localization.AtPrime m.asIdeal) hqm
      have hmap : q.map f ∈ minimalPrimes (Localization.AtPrime m.asIdeal) := by
        change _ ∈ (⊥ : Ideal (Localization.AtPrime m.asIdeal)).minimalPrimes
        rw [← Ideal.map_bot (f := f), IsLocalization.minimalPrimes_map m.asIdeal.primeCompl,
          Set.mem_preimage, hcomap]
        exact hq
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmap
      change Ideal.comap f (q.map f) = q at hcomap
      rwa [hmap] at hcomap
    exact (underBot q hq hqm).symm.trans (underBot p hp hpm)
  let others := minimalPrimes R \ {p}
  let Z : Set (PrimeSpectrum R) := ⋃ q ∈ others, PrimeSpectrum.zeroLocus (q : Set R)
  have hZ : IsClosed Z :=
    ((J2Krull.finite_minimalPrimes hJ ⊥).subset Set.sdiff_subset).isClosed_biUnion
      fun _ _ => PrimeSpectrum.isClosed_zeroLocus _
  have hmZ : m ∉ Z := by
    intro h
    obtain ⟨q, hq, hqm⟩ := Set.mem_iUnion₂.mp h
    exact hq.2 (unique q hq.1 hqm)
  let U := regularLocus R ∩ Zᶜ
  have hregOpen : IsOpen (regularLocus R) := by
    simpa using (hJ R inferInstance).isOpen_compl
  have hU : IsOpen U := hregOpen.inter hZ.isOpen_compl
  obtain ⟨_, ⟨g, rfl⟩, hmg, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU m ⟨hm, hmZ⟩
  refine ⟨g, hmg, ?_⟩
  let A := Localization.Away g
  let i := algebraMap R A
  have avoids (q : Ideal A) (hq : q.IsPrime) : g ∉ q.comap i := by
    intro h
    exact hq.ne_top (q.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit g))
  have : IsReduced A := isReduced_ofLocalizationMaximal A fun q hq => by
    let := hq.isPrime
    let : (q.comap i).IsPrime := Ideal.IsPrime.comap i
    have : IsRegularLocalRing (Localization.AtPrime (q.comap i)) :=
      (hg (show (⟨q.comap i, inferInstance⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen g
        from avoids q hq.isPrime)).1
    have := isDomain_of_isRegularLocalRing (Localization.AtPrime (q.comap i))
    exact isReduced_of_injective
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g) q).symm
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g) q).symm.injective
  have hp' : g ∉ p := fun h => hmg (hpm h)
  let : p.IsPrime := hp.isPrime
  have hpdisj : Disjoint ((Submonoid.powers g : Submonoid R) : Set R) p :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime g).2 hp'
  have pmin : p.map i ∈ minimalPrimes A := by
    change p.map i ∈ (⊥ : Ideal A).minimalPrimes
    rw [← Ideal.map_bot (f := i), IsLocalization.minimalPrimes_map (Submonoid.powers g),
      Set.mem_preimage, IsLocalization.under_map_of_isPrime_disjoint _ _ hp.isPrime hpdisj]
    exact hp
  have hmins : minimalPrimes A = {p.map i} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨pmin, fun q hq => ?_⟩
    have hcomap : q.comap i ∈ minimalPrimes R := by
      change q ∈ (⊥ : Ideal A).minimalPrimes at hq
      rwa [← Ideal.map_bot (f := i), IsLocalization.minimalPrimes_map (Submonoid.powers g)] at hq
    have heq : q.comap i = p := by
      by_contra hne
      let Q : PrimeSpectrum R := ⟨q.comap i, hcomap.isPrime⟩
      exact (hg (show Q ∈ PrimeSpectrum.basicOpen g from avoids q hq.isPrime)).2
        (Set.mem_iUnion₂.mpr ⟨q.comap i, ⟨hcomap, hne⟩, fun _ h => h⟩)
    rw [← heq]
    exact (IsLocalization.map_under (Submonoid.powers g) A q).symm
  have hbot : p.map i = ⊥ := by
    have h := (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A)))
    change sInf (minimalPrimes A) = nilradical A at h
    rwa [hmins, sInf_singleton, nilradical_eq_zero] at h
  let : (⊥ : Ideal A).IsPrime := hbot ▸ pmin.isPrime
  exact (RingEquiv.quotientBot (R := A)).isDomain_iff.mp
    (inferInstance : IsDomain (A ⧸ (⊥ : Ideal A)))

private theorem pow_mul_eq_self_of_mul_eq_self {a x : R} (h : a * x = x) (n : ℕ) :
    a ^ n * x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, h]

private theorem isUnit_of_domain_away (h95 : P_95.left R) (h38 : P_38 R)
    (m : Ideal R) [m.IsMaximal] {g : R} (hg : g ∉ m) [IsDomain (Localization.Away g)] :
    IsUnit g := by
  let i := algebraMap R (Localization.Away g)
  let f := Ideal.Quotient.mk m
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((f g)⁻¹)
  have hcg : f (c * g) = 1 := by
    rw [map_mul, hc, inv_mul_cancel₀]
    exact fun h => hg (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let a := 1 - c * g
  have ha : a ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp
    (by change f (1 - c * g) = 0; rw [map_sub, map_one, hcg, sub_self])
  have powKills {x : R} (hx : i x = 0) : ∃ n : ℕ, g ^ n * x = 0 := by
    obtain ⟨⟨s, hs⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ x).mp hx
    obtain ⟨n, rfl⟩ := hs
    exact ⟨n, h⟩
  have hia : i a = 0 := by
    by_contra hn
    have hreg : a ∈ nonZeroDivisors R := by
      apply mem_nonZeroDivisors_iff_right.mpr
      intro x hax
      rw [mul_comm] at hax
      have hx : i x = 0 := (mul_eq_zero.mp (by rw [← map_mul, hax, map_zero])).resolve_left hn
      obtain ⟨n, hn⟩ := powKills hx
      have hfix : (c * g) * x = x := by
        have := hax
        dsimp [a] at this
        rw [sub_mul, one_mul, sub_eq_zero] at this
        exact this.symm
      calc
        x = (c * g) ^ n * x := (pow_mul_eq_self_of_mul_eq_self hfix n).symm
        _ = 0 := by rw [mul_pow, mul_assoc, hn, mul_zero]
    exact Ideal.IsMaximal.ne_top inferInstance
      (m.eq_top_of_isUnit_mem ha (isUnit_of_mem_nonZeroDivisors_of_P_95_left h95 hreg))
  obtain ⟨n, hn⟩ := powKills hia
  let e := (c * g) ^ (n + 1)
  have he : e * a = 0 := by
    dsimp [e]
    rw [mul_pow, pow_succ' g, mul_assoc, mul_assoc g, hn, mul_zero, mul_zero]
  have hfix : (c * g) * e = e := by
    dsimp [a] at he
    rw [mul_sub, mul_one, sub_eq_zero] at he
    rw [mul_comm, ← he]
  have hidem : IsIdempotentElem e := pow_mul_eq_self_of_mul_eq_self hfix (n + 1)
  have he0 : e ≠ 0 := by
    have hfe : f e = 1 := by dsimp [e]; rw [map_pow, hcg, one_pow]
    intro h
    rw [h, map_zero] at hfe
    exact zero_ne_one hfe
  have he1 := (h38 e hidem (mul_comm e)).resolve_left he0
  have hu : IsUnit (c * g) := IsUnit.of_pow_eq_one he1 (Nat.succ_ne_zero n)
  exact isUnit_of_mul_isUnit_right hu

end J2PrincipalField

open J2PrincipalField

@[dart_ring_theorem]
theorem T_101468 {R : Type*} [Ring R] :
    P_134 R ∧ P_95.left R ∧ P_125 R ∧ P_142 R ∧ P_38 R ↔ P_54 R := by
  constructor
  · rintro ⟨⟨hc, hJ⟩, h95, ⟨_, hjac⟩, ⟨_, hJ0⟩, h38⟩
    let : CommRing R := IsMulCommutative.instCommRing
    let : IsJacobsonRing R := hjac
    obtain ⟨m, hm, hmr⟩ := exists_regular_maximal hJ0
    let := hm
    obtain ⟨g, hg, hdom⟩ := exists_domain_away hJ m hmr
    let := hdom
    have hu := isUnit_of_domain_away h95 h38 m.asIdeal hg
    let : IsDomain R :=
      (IsLocalization.atUnit R (Localization.Away g) g hu).toRingEquiv.isDomain_iff.mpr hdom
    exact ⟨exists_pair_ne R, mul_comm, fun {a} ha =>
      (isUnit_of_mem_nonZeroDivisors_of_P_95_left h95 (mem_nonZeroDivisors_of_ne_zero ha)).exists_right_inv⟩
  · intro hf
    have hf' : IsField R := hf
    let : Field R := hf'.toField
    refine ⟨⟨⟨⟨mul_comm⟩⟩, isJ2_of_field R⟩, ?_, ⟨⟨⟨mul_comm⟩⟩, inferInstance⟩,
      FieldIdemJ0.P_142_of_idem (e := 1) (by simp [IsIdempotentElem]) one_ne_zero ?_, ?_⟩
    · intro a f
      exact Module.Baer.of_injective (Module.injective_of_isSemisimpleRing R R) _ f
    · intro a
      by_cases h : a = 0
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨a⁻¹, by simpa using mul_inv_cancel₀ h⟩
    · intro e he _
      exact he.eq_zero_or_one

end DartLean
