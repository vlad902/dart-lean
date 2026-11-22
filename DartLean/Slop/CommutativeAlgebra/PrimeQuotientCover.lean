module

public import DartLean.Slop.Dimension.Catenary
public import DartLean.Slop.RingProperties.P_139.Def
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

/-! # Jacobson / universally catenary / universally Japanese via quotients below every prime

The "UCmin / UJmin" criteria in the form used for rings with
infinitely many minimal primes: if every prime `P` of `R` contains an ideal `I` such that `R ⧸ I`
has the property, then so does `R`.

* `isJacobsonRing_of_forall_isPrime_exists_quotient` — Jacobson: `P = (mk I)⁻¹(P ⧸ I)` and
  `jacobson` commutes with `comap` along a surjection.
* `IsCatenaryOrder.of_forall_exists_isUpperSet` — a poset in which every element lies in a
  catenary upper set is catenary.
* `IsUniversallyCatenaryRing.of_forall_isPrime_exists_quotient` — for `A` of finite type over
  `R` and a prime `Q` of `A`, pick `I ≤ Q ∩ R`; then `Q` lies in the upper set
  `Z(IA) ≅ Spec (A ⧸ IA)`, and `A ⧸ IA` is of finite type over `R ⧸ I`.
* `universallyJapanese_of_forall_isPrime_exists_quotient` — a finite-type `R`-domain `A` has
  prime kernel `P`; pick `I ≤ P`, so `A` is a finite-type `R ⧸ I`-domain.
-/

universe u

namespace DartLean

/-- **Jacobson from quotients below every prime.** -/
theorem isJacobsonRing_of_forall_isPrime_exists_quotient {R : Type*} [CommRing R]
    (h : ∀ P : Ideal R, P.IsPrime → ∃ I ≤ P, IsJacobsonRing (R ⧸ I)) : IsJacobsonRing R := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  obtain ⟨I, hIP, hJ⟩ := h P hP
  have hkP : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rwa [Ideal.mk_ker]
  have hPP : Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) P) = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    exact sup_eq_left.mpr hkP
  have : (Ideal.map (Ideal.Quotient.mk I) P).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkP
  rw [← hPP, ← Ideal.comap_jacobson_of_surjective Ideal.Quotient.mk_surjective,
    IsJacobsonRing.out' _ (Ideal.IsPrime.isRadical this)]

/-- **Catenarity from catenary upper sets.**  If every element of `α` lies in an upper set that
is catenary as a subtype, `α` is catenary: a saturated chain starting at `p` stays in any upper
set containing `p`, and covering there is covering in `α`. -/
theorem IsCatenaryOrder.of_forall_exists_isUpperSet {α : Type*} [PartialOrder α]
    (h : ∀ a : α, ∃ s : Set α, a ∈ s ∧ IsUpperSet s ∧ IsCatenaryOrder s) :
    IsCatenaryOrder α := by
  have hstrict : ∀ s : Set α, StrictMono (Subtype.val : s → α) := fun _ _ _ hab => hab
  constructor
  · intro p q hpq
    obtain ⟨s, hp, hs, hcat⟩ := h p
    have hq : q ∈ s := hs hpq hp
    obtain ⟨u, hu1, hu2, hu3⟩ := hcat.1 ⟨p, hp⟩ ⟨q, hq⟩ hpq
    refine ⟨u.map Subtype.val (hstrict s), ?_, ?_,
      fun k => (covBy_coe_iff hs.ordConnected).mpr (hu3 k)⟩
    · rw [LTSeries.head_map, hu1]
    · rw [LTSeries.last_map, hu2]
  · intro p q t v ht hv
    obtain ⟨s, hp, hs, hcat⟩ := h p
    have hin : ∀ (w : LTSeries α), IsSaturatedChain p q w → ∀ k, w k ∈ s := by
      intro w hw k
      have hle := w.head_le k
      rw [hw.1] at hle
      exact hs hle hp
    have hq : q ∈ s := by
      have := hin t ht (Fin.last t.length)
      rwa [show t (Fin.last t.length) = q from ht.2.1] at this
    have sat : ∀ (w : LTSeries α) (hw : IsSaturatedChain p q w),
        IsSaturatedChain (⟨p, hp⟩ : s) ⟨q, hq⟩
          ⟨w.length, fun k => ⟨w k, hin w hw k⟩, fun k => w.step k⟩ :=
      fun w hw => ⟨Subtype.ext hw.1, Subtype.ext hw.2.1,
        fun k => (covBy_coe_iff hs.ordConnected).mp (hw.2.2 k)⟩
    exact hcat.2 ⟨p, hp⟩ ⟨q, hq⟩ _ _ (sat t ht) (sat v hv)

/-- **Universal catenarity from quotients below every prime** ("UCmin"). -/
theorem IsUniversallyCatenaryRing.of_forall_isPrime_exists_quotient {R : Type u} [CommRing R]
    (h : ∀ P : Ideal R, P.IsPrime → ∃ I ≤ P, IsUniversallyCatenaryRing (R ⧸ I)) :
    IsUniversallyCatenaryRing R := by
  intro A _ _ hft
  refine IsCatenaryOrder.of_forall_exists_isUpperSet fun Q => ?_
  obtain ⟨I, hIQ, hUC⟩ := h (Q.asIdeal.comap (algebraMap R A)) inferInstance
  set J : Ideal A := I.map (algebraMap R A) with hJ
  refine ⟨PrimeSpectrum.zeroLocus (J : Set A), ?_, ?_, ?_⟩
  · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, hJ, Ideal.map_le_iff_le_comap]
    exact hIQ
  · intro a b hab ha
    rw [PrimeSpectrum.mem_zeroLocus] at ha ⊢
    exact ha.trans hab
  · have hRB : Algebra.FiniteType R (A ⧸ J) :=
      hft.of_surjective (Ideal.Quotient.mkₐ R J) (Ideal.Quotient.mkₐ_surjective R J)
    have hSB : Algebra.FiniteType (R ⧸ I) (A ⧸ J) :=
      Algebra.FiniteType.of_restrictScalars_finiteType R _ _
    exact IsCatenaryOrder.of_orderIso J.primeSpectrumQuotientOrderIsoZeroLocus
      (hUC (A ⧸ J) hSB)

/-- **"Universally Japanese" from quotients below every prime** ("UJmin"), stated on the
underlying predicate of `P_139`. -/
theorem universallyJapanese_of_forall_isPrime_exists_quotient {R : Type u} [CommRing R]
    (h : ∀ P : Ideal R, P.IsPrime → ∃ I ≤ P,
      ∀ (A : Type u) [CommRing A] [Algebra (R ⧸ I) A], Algebra.FiniteType (R ⧸ I) A →
        IsDomain A → P138.IsJapanese A) :
    ∀ (A : Type u) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsDomain A →
      P138.IsJapanese A := by
  intro A _ _ hft hdom
  obtain ⟨I, hIP, hI⟩ := h (RingHom.ker (algebraMap R A)) (RingHom.ker_isPrime _)
  let g : R ⧸ I →+* A := Ideal.Quotient.lift I (algebraMap R A) fun a ha => hIP ha
  let : Algebra (R ⧸ I) A := g.toAlgebra
  have : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R A r = g (Ideal.Quotient.mk I r)
    exact (Ideal.Quotient.lift_mk I (algebraMap R A) _).symm
  exact hI A (Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ I) A) hdom

/-- **`PROP_000139` from quotients below every prime.** -/
theorem P_139_of_forall_isPrime_exists_quotient {R : Type u} [CommRing R]
    (h : ∀ P : Ideal R, P.IsPrime → ∃ I ≤ P, P_139 (R ⧸ I)) : P_139 R := by
  refine ⟨⟨⟨mul_comm⟩⟩, universallyJapanese_of_forall_isPrime_exists_quotient fun P hP => ?_⟩
  obtain ⟨I, hIP, _, hI⟩ := h P hP
  exact ⟨I, hIP, hI⟩

/-- **`PROP_000132` from quotients below every prime.** -/
theorem P_132_of_forall_isPrime_exists_quotient {R : Type u} [CommRing R]
    (h : ∀ P : Ideal R, P.IsPrime → ∃ I ≤ P, IsUniversallyCatenaryRing (R ⧸ I)) : P_132 R :=
  ⟨⟨⟨mul_comm⟩⟩, IsUniversallyCatenaryRing.of_forall_isPrime_exists_quotient h⟩

/-! ### Moving the hypotheses along `R ⧸ ker f ≃+* S` -/

theorem isJacobsonRing_quotient_ker {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) [IsJacobsonRing S] : IsJacobsonRing (R ⧸ RingHom.ker f) :=
  isJacobsonRing_of_surjective ⟨(RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom,
    (RingHom.quotientKerEquivOfSurjective hf).symm.surjective⟩

theorem isUniversallyCatenaryRing_quotient_ker {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (hS : IsUniversallyCatenaryRing S) :
    IsUniversallyCatenaryRing (R ⧸ RingHom.ker f) :=
  hS.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf).symm

theorem P_139_quotient_ker {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hS : P_139 S) : P_139 (R ⧸ RingHom.ker f) :=
  P_139.well_defined (RingHom.quotientKerEquivOfSurjective hf).symm hS

/-- **`PROP_000139` passes to homomorphic images**: a finite-type domain over `S` is one over
`R`. -/
theorem P_139_of_surjective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hR : P_139 R) : P_139 S := by
  obtain ⟨_, hR⟩ := hR
  refine ⟨⟨⟨mul_comm⟩⟩, fun A _ _ hft hdom => ?_⟩
  let : Algebra R S := f.toAlgebra
  let : Algebra R A := ((algebraMap S A).comp f).toAlgebra
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  exact hR A ((RingHom.FiniteType.of_surjective f hf).trans hft) hdom

end DartLean
