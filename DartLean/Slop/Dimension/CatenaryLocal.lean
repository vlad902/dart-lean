module

public import DartLean.Slop.Dimension.Catenary
public import Mathlib.RingTheory.RingHom.FiniteType

@[expose] public section

/-! # Catenarity is a local property (`MP_11` for `P_131` and `P_132`)

* `isCatenaryOrder_of_forall_Iic` — a partial order is catenary as soon as every principal down-set
  `Iic q` sits inside some catenary order-convex subset: saturated chains ending at `q` never leave
  `Iic q`, and covering inside an order-convex set is covering in the ambient order
  (`covBy_coe_iff`).
* `isCatenaryOrder_of_localization_atPrime` — `Spec R` is catenary once every `Spec R_𝔭` is
  (Stacks [0AUN](https://stacks.math.columbia.edu/tag/0AUN), from TauCeti).
* `isUniversallyCatenaryRing_of_localization_atPrime` — universal catenarity is local too: for a
  finite-type `R`-algebra `A` and a prime `Q` of `A` over `𝔭`, the finite-type `R_𝔭`-algebra
  `A_𝔭 = (R ∖ 𝔭)⁻¹A` has `Spec` the down-closed set of primes disjoint from `R ∖ 𝔭`, which
  contains `Iic Q`.
-/

namespace DartLean

universe u

section Order

variable {α : Type*} [PartialOrder α]

/-- **Catenarity is local on principal down-sets.** -/
theorem isCatenaryOrder_of_forall_Iic
    (h : ∀ q : α, ∃ s : Set α, Set.Iic q ⊆ s ∧ s.OrdConnected ∧ IsCatenaryOrder s) :
    IsCatenaryOrder α := by
  have hstrict : ∀ s : Set α, StrictMono (Subtype.val : s → α) := fun _ _ _ hab => hab
  constructor
  · intro p q hpq
    obtain ⟨s, hsub, hconn, hcat⟩ := h q
    obtain ⟨t, ht1, ht2, ht3⟩ := hcat.1 ⟨p, hsub hpq⟩ ⟨q, hsub le_rfl⟩ hpq
    refine ⟨t.map Subtype.val (hstrict s), ?_, ?_, fun i => (covBy_coe_iff hconn).mpr (ht3 i)⟩
    · rw [LTSeries.head_map, ht1]
    · rw [LTSeries.last_map, ht2]
  · intro p q u v hu hv
    obtain ⟨s, hsub, hconn, hcat⟩ := h q
    have hp : p ≤ q := by
      rw [← hu.1, ← hu.2.1]
      exact u.monotone (Fin.zero_le _)
    have lift : ∀ w : LTSeries α, IsSaturatedChain p q w →
        ∃ w' : LTSeries s, IsSaturatedChain (⟨p, hsub hp⟩ : s) ⟨q, hsub le_rfl⟩ w' ∧
          w'.length = w.length := by
      intro w ⟨hw1, hw2, hw3⟩
      have hmem : ∀ i, w i ∈ s := fun i => hsub (by
        change w i ≤ q
        rw [← hw2]
        exact w.monotone (Fin.le_last i))
      exact ⟨⟨w.length, fun i => ⟨w i, hmem i⟩, fun i => w.step i⟩,
        ⟨Subtype.ext hw1, Subtype.ext hw2, fun i => (covBy_coe_iff hconn).mp (hw3 i)⟩, rfl⟩
    obtain ⟨u', hu', hlu⟩ := lift u hu
    obtain ⟨v', hv', hlv⟩ := lift v hv
    rw [← hlu, ← hlv]
    exact hcat.2 _ _ u' v' hu' hv'

end Order

/-- A set of primes disjoint from a fixed multiplicative set is down-closed, hence
order-convex. -/
theorem ordConnected_setOf_disjoint {A : Type*} [CommSemiring A] (M : Submonoid A) :
    {P : PrimeSpectrum A | Disjoint (M : Set A) P.asIdeal}.OrdConnected := by
  refine ⟨fun x _ y hy z hz => ?_⟩
  exact Set.disjoint_of_subset_right hz.2 hy

/-- **Catenarity is local**: if every `Spec R_𝔭` is catenary, so is `Spec R` (Stacks 0AUN;
TauCeti's `isCatenary_iff_forall_isPrime`, read through `isCatenaryOrder_primeSpectrum_iff`). -/
theorem isCatenaryOrder_of_localization_atPrime {R : Type u} [CommRing R]
    (h : ∀ (𝔭 : Ideal R) [𝔭.IsPrime],
      IsCatenaryOrder (PrimeSpectrum (Localization.AtPrime 𝔭))) :
    IsCatenaryOrder (PrimeSpectrum R) :=
  (isCatenaryOrder_primeSpectrum_iff R).mpr <| TauCeti.Excellence.isCatenary_iff_forall_isPrime.mpr
    fun 𝔭 _ ↦ (isCatenaryOrder_primeSpectrum_iff _).mp (h 𝔭)

/-- **Universal catenarity is local**: if every `R_𝔭` is universally catenary, so is `R`. -/
theorem isUniversallyCatenaryRing_of_localization_atPrime {R : Type u} [CommRing R]
    (h : ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsUniversallyCatenaryRing (Localization.AtPrime 𝔭)) :
    IsUniversallyCatenaryRing R := by
  intro A _ _ hft
  refine isCatenaryOrder_of_forall_Iic fun Q => ?_
  let 𝔭 : Ideal R := Q.asIdeal.comap (algebraMap R A)
  let M : Submonoid A := 𝔭.primeCompl.map (algebraMap R A)
  let S' := Localization M
  let g : Localization.AtPrime 𝔭 →+* S' :=
    IsLocalization.map S' (algebraMap R A) (Submonoid.le_comap_map 𝔭.primeCompl)
  have hg : g.FiniteType :=
    RingHom.finiteType_localizationPreserves (algebraMap R A) 𝔭.primeCompl
      (Localization.AtPrime 𝔭) S' (RingHom.finiteType_algebraMap.mpr hft)
  let _ : Algebra (Localization.AtPrime 𝔭) S' := g.toAlgebra
  have hcat : IsCatenaryOrder (PrimeSpectrum S') := h 𝔭 S' hg
  refine ⟨{P | Disjoint (M : Set A) P.asIdeal}, fun P hP => ?_, ordConnected_setOf_disjoint M,
    IsCatenaryOrder.of_orderIso (IsLocalization.primeSpectrumOrderIso M S') hcat⟩
  rw [Set.mem_ofPred_eq, Set.disjoint_left]
  rintro _ ⟨m, hm, rfl⟩ hmP
  exact hm (hP hmP)

end DartLean
