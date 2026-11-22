module

public import DartLean.Slop.TauCetiBridge.Homological
public import TauCeti.RingTheory.CohenMacaulay.Normal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Cohen–Macaulay rings in low dimension

* `exists_mem_isSMulRegular_of_forall_not_le` — prime avoidance against `Ass(M)`: an ideal `I`
  lying in no associated prime of a finite module `M` over a Noetherian ring contains an
  `M`-regular element.
* `isCohenMacaulayLocalRing_of_ringKrullDim_le_zero` — a zero-dimensional Noetherian local ring is
  CM (depth is never negative).
* `isCohenMacaulayLocalRing_of_isReduced_of_ringKrullDim_le_one` — a reduced Noetherian local ring
  of dimension `≤ 1` is CM (Matsumura, *Commutative Ring Theory*, Ex. 17.1(b)): if `𝔪` is not
  minimal, prime avoidance gives `x ∈ 𝔪` outside every minimal prime, and in a reduced ring such
  an `x` is a nonzerodivisor.
* `isCohenMacaulayLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_two` — a Noetherian
  integrally closed local domain of dimension `≤ 2` is CM (Matsumura, Ex. 17.3; Serre's `S₂`):
  for `0 ≠ x ∈ 𝔪`, every associated prime of `A ⧸ xA` has a DVR localization (Stacks 031T,
  `isDiscreteValuationRing_localization_of_mem_associatedPrimes`), hence height `1`, so `𝔪` is not
  one of them and contains a `A ⧸ xA`-regular `y`; `x, y` is a regular sequence.
* the global forms `isCohenMacaulayRing_of_isReduced_of_ringKrullDim_le_one` and
  `isCohenMacaulayRing_of_normal_of_ringKrullDim_le_two`.
-/

universe u

namespace DartLean

open IsLocalRing RingTheory.Sequence
open scoped Pointwise

variable {A : Type u} [CommRing A]

/-- **Prime avoidance against the associated primes**: an ideal contained in no associated prime
of a finite module `M` over a Noetherian ring contains an `M`-regular element. -/
theorem exists_mem_isSMulRegular_of_forall_not_le [IsNoetherianRing A] (M : Type*)
    [AddCommGroup M] [Module A M] [Module.Finite A M] (I : Ideal A)
    (h : ∀ P ∈ associatedPrimes A M, ¬ I ≤ P) : ∃ x ∈ I, IsSMulRegular M x := by
  by_contra! hcon
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact hcon 0 I.zero_mem (fun a b _ => Subsingleton.elim a b)
  · obtain ⟨Ia, -⟩ := associatedPrimes.nonempty A M
    obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite A M)
      (f := id) Ia Ia (fun J hJ _ _ => IsAssociatedPrime.isPrime hJ)).mp (by
        rw [show (⋃ i ∈ associatedPrimes A M, ((id i : Ideal A) : Set A)) =
          ⋃ p ∈ associatedPrimes A M, (p : Set A) from rfl,
          biUnion_associatedPrimes_eq_compl_regular A M]
        exact fun r hr => hcon r hr)
    exact h P hP hle

/-- A zero-dimensional Noetherian local ring is Cohen–Macaulay. -/
theorem isCohenMacaulayLocalRing_of_ringKrullDim_le_zero [IsLocalRing A] [IsNoetherianRing A]
    (h : ringKrullDim A ≤ 0) : IsCohenMacaulayLocalRing A := by
  have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by exact_mod_cast h)
  rw [isCohenMacaulayLocalRing_iff_module]
  exact Module.isCohenMacaulay_of_krullDimLE_zero

/-- `depth A ≥ 1` as soon as the maximal ideal contains a nonzerodivisor. -/
theorem one_le_depth_of_mem [IsLocalRing A] [IsNoetherianRing A] {x : A} (hxm : x ∈ maximalIdeal A)
    (hx : ∀ a : A, x * a = 0 → a = 0) : (1 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A A) := by
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  refine le_sSup ⟨[x], ?_, by simpa using hxm, rfl⟩
  refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (by simpa using hxm)).mpr ((RingTheory.Sequence.isWeaklyRegular_singleton_iff _ x).mpr ?_)
  intro a b hab
  have : x * (a - b) = 0 := by
    simp only [smul_eq_mul] at hab
    rw [mul_sub, hab, sub_self]
  exact sub_eq_zero.mp (hx _ this)

/-- **A reduced Noetherian local ring of dimension `≤ 1` is Cohen–Macaulay** (Matsumura,
*Commutative Ring Theory*, Ex. 17.1(b)). -/
theorem isCohenMacaulayLocalRing_of_isReduced_of_ringKrullDim_le_one [IsLocalRing A]
    [IsNoetherianRing A] [IsReduced A] (hdim : ringKrullDim A ≤ 1) :
    IsCohenMacaulayLocalRing A := by
  by_cases hmin : maximalIdeal A ∈ minimalPrimes A
  · apply isCohenMacaulayLocalRing_of_ringKrullDim_le_zero
    rw [← maximalIdeal_height_eq_ringKrullDim, Ideal.height_eq_zero_iff.mpr hmin]
    simp
  obtain ⟨x, hxm, hxq⟩ : ∃ x ∈ maximalIdeal A, ∀ q ∈ minimalPrimes A, x ∉ q := by
    by_contra! hcon
    obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite
      (minimalPrimes.finite_of_isNoetherianRing A) (f := id) (maximalIdeal A) (maximalIdeal A)
      (fun q hq _ _ => hq.1.1)).mp (fun y hy => by
        obtain ⟨q, hq, hyq⟩ := hcon y hy
        exact Set.mem_iUnion₂.mpr ⟨q, hq, hyq⟩)
    have hqp : q.IsPrime := hq.1.1
    have : q = maximalIdeal A := le_antisymm (le_maximalIdeal hqp.ne_top) hle
    exact hmin (this ▸ hq)
  have hreg : ∀ a : A, x * a = 0 → a = 0 := by
    intro a ha
    have hrad : a ∈ (⊥ : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro q hq
      exact ((hq.1.1.mem_or_mem (by rw [ha]; exact q.zero_mem)).resolve_left (hxq q hq))
    exact IsReduced.eq_zero a hrad
  refine isCohenMacaulayLocalRing_of_ringKrullDim_le_depth A (hdim.trans ?_)
  exact_mod_cast one_le_depth_of_mem hxm hreg

/-- **A Noetherian integrally closed local domain of dimension `≤ 2` is Cohen–Macaulay**
(Matsumura, *Commutative Ring Theory*, Ex. 17.3). -/
theorem isCohenMacaulayLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_two [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A] (hdim : ringKrullDim A ≤ 2) :
    IsCohenMacaulayLocalRing A := by
  have : Ring.KrullDimLE 2 A := Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  rw [isCohenMacaulayLocalRing_iff_module]
  exact Module.isCohenMacaulay_self_of_isIntegrallyClosed_of_krullDimLE_two

/-- `dim R_𝔭 ≤ dim R`. -/
theorem ringKrullDim_localization_atPrime_le (R : Type u) [CommRing R] (p : Ideal R)
    [p.IsPrime] : ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim R := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact Ideal.height_le_ringKrullDim_of_isPrime

/-- **A reduced Noetherian ring of dimension `≤ 1` is Cohen–Macaulay** (Matsumura, Ex. 17.1(b)). -/
theorem isCohenMacaulayRing_of_isReduced_of_ringKrullDim_le_one (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (hdim : ringKrullDim R ≤ 1) : IsCohenMacaulayRing R := by
  refine (isCohenMacaulayRing_def R).mpr fun p hp => ?_
  exact isCohenMacaulayLocalRing_of_isReduced_of_ringKrullDim_le_one
    ((ringKrullDim_localization_atPrime_le R p).trans hdim)

/-- **A normal Noetherian ring of dimension `≤ 2` is Cohen–Macaulay** (Matsumura, Ex. 17.3).
"Normal" is stated as: every `R_𝔭` is an integrally closed domain. -/
theorem isCohenMacaulayRing_of_normal_of_ringKrullDim_le_two (R : Type u) [CommRing R]
    [IsNoetherianRing R]
    (hn : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (hdim : ringKrullDim R ≤ 2) : IsCohenMacaulayRing R := by
  refine (isCohenMacaulayRing_def R).mpr fun p hp => ?_
  obtain ⟨_, _⟩ := hn p
  exact isCohenMacaulayLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_two
    ((ringKrullDim_localization_atPrime_le R p).trans hdim)

end DartLean
