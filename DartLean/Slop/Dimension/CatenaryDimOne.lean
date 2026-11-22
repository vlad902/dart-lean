module

public import DartLean.Slop.Dimension.Catenary
public import DartLean.Slop.TauCetiBridge.Homological
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

@[expose] public section

/-! # A Noetherian ring of dimension `≤ 1` is universally catenary

Matsumura, *Commutative Ring Theory* (`PUB_000062`), Theorem 31.7, Corollary 2: *"A Noetherian
ring of dimension `d` is catenary if `d ≤ 2` and is universally catenary if `d ≤ 1`."*  Matsumura derives
it from Ratliff's criterion (Theorem 31.7, Corollary 1: `A` is universally catenary iff `A[X]` is
catenary).  This file does **not** use Ratliff; it goes through Cohen–Macaulay rings instead.

* `isCohenMacaulayRing_of_isDomain_of_krullDimLE_one` — a Noetherian domain of dimension `≤ 1` is
  Cohen–Macaulay: each `A_𝔭` is a field or a one-dimensional local domain, whose maximal ideal
  holds a nonzero element, a regular sequence of length one.
* `isUniversallyCatenaryRing_of_forall_minimalPrimes` — `R` is universally catenary as soon as every
  `R ⧸ 𝔭`, `𝔭` a minimal prime, is.  For a finite-type `R`-algebra `A` and a prime `P` of `A`,
  the saturated chains starting at `P` live in `V(𝔭A) ≅ Spec (A ⧸ 𝔭A)`, where `𝔭 ⊆ P ∩ R` is
  minimal, and `A ⧸ 𝔭A` is of finite type over `R ⧸ 𝔭`.
* `isUniversallyCatenaryRing_of_krullDimLE_one` — the corollary: each `R ⧸ 𝔭` is a Noetherian
  domain of dimension `≤ 1`, hence CM (above), hence universally catenary (Matsumura Th. 17.9,
  `isUniversallyCatenaryRing_of_isCohenMacaulayRing`).
-/

namespace DartLean

universe u

section Order

variable {α : Type*} [PartialOrder α]

/-- **Catenarity is local on principal up-sets** (the dual of `isCatenaryOrder_of_forall_Iic`):
saturated chains starting at `p` never leave `Ici p`. -/
theorem isCatenaryOrder_of_forall_Ici
    (h : ∀ p : α, ∃ s : Set α, Set.Ici p ⊆ s ∧ s.OrdConnected ∧ IsCatenaryOrder s) :
    IsCatenaryOrder α := by
  have hstrict : ∀ s : Set α, StrictMono (Subtype.val : s → α) := fun _ _ _ hab => hab
  constructor
  · intro p q hpq
    obtain ⟨s, hsub, hconn, hcat⟩ := h p
    obtain ⟨t, ht1, ht2, ht3⟩ := hcat.1 ⟨p, hsub le_rfl⟩ ⟨q, hsub hpq⟩ hpq
    refine ⟨t.map Subtype.val (hstrict s), ?_, ?_, fun i => (covBy_coe_iff hconn).mpr (ht3 i)⟩
    · rw [LTSeries.head_map, ht1]
    · rw [LTSeries.last_map, ht2]
  · intro p q u v hu hv
    obtain ⟨s, hsub, hconn, hcat⟩ := h p
    have hq : p ≤ q := by
      rw [← hu.1, ← hu.2.1]
      exact u.monotone (Fin.zero_le _)
    have lift : ∀ w : LTSeries α, IsSaturatedChain p q w →
        ∃ w' : LTSeries s, IsSaturatedChain (⟨p, hsub le_rfl⟩ : s) ⟨q, hsub hq⟩ w' ∧
          w'.length = w.length := by
      intro w ⟨hw1, hw2, hw3⟩
      have hmem : ∀ i, w i ∈ s := fun i => hsub (by
        change p ≤ w i
        rw [← hw1]
        exact w.head_le i)
      exact ⟨⟨w.length, fun i => ⟨w i, hmem i⟩, fun i => w.step i⟩,
        ⟨Subtype.ext hw1, Subtype.ext hw2, fun i => (covBy_coe_iff hconn).mp (hw3 i)⟩, rfl⟩
    obtain ⟨u', hu', hlu⟩ := lift u hu
    obtain ⟨v', hv', hlv⟩ := lift v hv
    rw [← hlu, ← hlv]
    exact hcat.2 _ _ u' v' hu' hv'

end Order

section Ring

open IsLocalRing

/-- **A Noetherian local domain of dimension `≤ 1` is Cohen–Macaulay**: it is a field
(dimension `0`), or its maximal ideal contains a nonzero element, which is a regular sequence of
length one, so `dim ≤ 1 ≤ depth`. -/
theorem isCohenMacaulayLocalRing_of_isDomain_of_krullDimLE_one (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [Ring.KrullDimLE 1 A] :
    IsCohenMacaulayLocalRing A := by
  rw [isCohenMacaulayLocalRing_iff_module]
  exact Module.isCohenMacaulay_self_of_isDomain_of_krullDimLE_one

/-- **A Noetherian domain of dimension `≤ 1` is Cohen–Macaulay.** -/
theorem isCohenMacaulayRing_of_isDomain_of_krullDimLE_one (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsDomain A] [Ring.KrullDimLE 1 A] : IsCohenMacaulayRing A := by
  refine (isCohenMacaulayRing_def A).mpr fun p hp => ?_
  have : Ring.KrullDimLE 1 (Localization.AtPrime p) := Ring.krullDimLE_iff.mpr <| by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans (Ring.krullDimLE_iff.mp inferInstance)
  exact isCohenMacaulayLocalRing_of_isDomain_of_krullDimLE_one _

/-- **Universal catenarity can be checked modulo minimal primes**: if `R ⧸ 𝔭` is universally
catenary for every minimal prime `𝔭` of `R`, so is `R`. -/
theorem isUniversallyCatenaryRing_of_forall_minimalPrimes {R : Type u} [CommRing R]
    (h : ∀ 𝔭 ∈ minimalPrimes R, IsUniversallyCatenaryRing (R ⧸ 𝔭)) :
    IsUniversallyCatenaryRing R := by
  intro A _ _ hft
  refine isCatenaryOrder_of_forall_Ici fun P => ?_
  obtain ⟨𝔭, h𝔭, h𝔭le⟩ := Ideal.exists_minimalPrimes_le (J := P.asIdeal.comap (algebraMap R A))
    (bot_le : (⊥ : Ideal R) ≤ _)
  let I : Ideal A := 𝔭.map (algebraMap R A)
  have hft' : Algebra.FiniteType (R ⧸ 𝔭) (A ⧸ I) := by
    have : Algebra.FiniteType R (A ⧸ I) := hft.trans inferInstance
    exact Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ 𝔭) (A ⧸ I)
  have hcat : IsCatenaryOrder (PrimeSpectrum (A ⧸ I)) := h 𝔭 h𝔭 (A ⧸ I) hft'
  refine ⟨PrimeSpectrum.zeroLocus I, fun Q hQ => ?_, ⟨fun x hx y _ z hz => ?_⟩,
    IsCatenaryOrder.of_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus hcat⟩
  · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]
    exact h𝔭le.trans (Ideal.comap_mono hQ)
  · simp only [PrimeSpectrum.mem_zeroLocus] at hx ⊢
    exact hx.trans hz.1

/-- **A Noetherian ring of Krull dimension `≤ 1` is universally catenary** (Matsumura, *Commutative
Ring Theory*, Theorem 31.7, Corollary 2). -/
theorem isUniversallyCatenaryRing_of_krullDimLE_one (R : Type u) [CommRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] : IsUniversallyCatenaryRing R := by
  refine isUniversallyCatenaryRing_of_forall_minimalPrimes fun 𝔭 h𝔭 => ?_
  have : 𝔭.IsPrime := h𝔭.1.1
  have : Ring.KrullDimLE 1 (R ⧸ 𝔭) := Ring.krullDimLE_iff.mpr
    ((ringKrullDim_quotient_le 𝔭).trans (Ring.krullDimLE_iff.mp inferInstance))
  have : IsCohenMacaulayRing (R ⧸ 𝔭) := isCohenMacaulayRing_of_isDomain_of_krullDimLE_one _
  exact isUniversallyCatenaryRing_of_isCohenMacaulayRing

end Ring

end DartLean
