module

public import Mathlib.RingTheory.Jacobson.Ring
public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer

@[expose] public section

/-! # Jacobson rings with a one-dimensional "h-local over a minimal prime" spectrum

Shared engine for `T_100943` (Jacobson ∧ FGC ⟹ universally catenary) and `T_100944`
(Jacobson ∧ ?-ring ⟹ universally catenary).

* `isMaximal_of_existsUnique` — in a Jacobson ring, a prime contained in a unique maximal ideal
  is maximal (it is the intersection of the maximal ideals above it).
* `isMaximal_of_quotient` — the same, read through a domain quotient `R ⧸ Q` with `Q ⊊ P`: if
  every nonzero prime of `R ⧸ Q` lies in a unique maximal ideal (`h`-local condition 2), then `P`
  is maximal.
* `isUniversallyCatenaryRing_of_distrib_of_minimal_or_maximal` — an arithmetical ring in which
  every prime is minimal or maximal (so `dim R ≤ 1`) is universally catenary
  (`UCPrufer.isUniversallyCatenaryRing_of_locallyChain`).
-/

universe u

namespace DartLean

namespace JacobsonUC

open UCPrufer

variable {R : Type u} [CommRing R]

/-- In a Jacobson ring, a prime ideal contained in exactly one maximal ideal is maximal. -/
theorem isMaximal_of_existsUnique [IsJacobsonRing R] {P : Ideal R} (hP : P.IsPrime)
    (huniq : ∃! m : Ideal R, m.IsMaximal ∧ P ≤ m) : P.IsMaximal := by
  obtain ⟨m, ⟨hm, hPm⟩, hu⟩ := huniq
  have hset : {J : Ideal R | P ≤ J ∧ J.IsMaximal} = {m} := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => hu J ⟨h.2, h.1⟩, fun h => h ▸ ⟨hPm, hm⟩⟩
  have hjac : P.jacobson = P := IsJacobsonRing.out inferInstance hP.isRadical
  rw [Ideal.jacobson, hset, sInf_singleton] at hjac
  exact hjac ▸ hm

/-- **Maximality through a quotient.** Let `R` be Jacobson and `Q ⊊ P` primes. If every nonzero
prime of `R ⧸ Q` lies in a unique maximal ideal, then `P` is maximal. -/
theorem isMaximal_of_quotient [IsJacobsonRing R] {Q P : Ideal R} (hP : P.IsPrime)
    (hQP : Q ≤ P) (hne : Q ≠ P)
    (huniq : ∀ P' : Ideal (R ⧸ Q), P'.IsPrime → P' ≠ ⊥ → ∃! m, m.IsMaximal ∧ P' ≤ m) :
    P.IsMaximal := by
  have hsurj := Ideal.Quotient.mk_surjective (I := Q)
  have hker : RingHom.ker (Ideal.Quotient.mk Q) ≤ P := by rwa [Ideal.mk_ker]
  have hP' : (P.map (Ideal.Quotient.mk Q)).IsPrime := Ideal.map_isPrime_of_surjective hsurj hker
  have hP'0 : P.map (Ideal.Quotient.mk Q) ≠ ⊥ := by
    intro h
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h
    exact hne (le_antisymm hQP h)
  have hmax := isMaximal_of_existsUnique hP' (huniq _ hP' hP'0)
  have hcomap := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk Q) hsurj (K := _)
    (H := hmax)
  rwa [Ideal.comap_map_of_surjective' _ hsurj, Ideal.mk_ker, sup_eq_left.mpr hQP] at hcomap

/-- **An arithmetical ring in which every prime is minimal or maximal is universally catenary.**
Every prime has height `≤ 1`, so `dim R ≤ 1`, and an arithmetical ring is locally a chain ring
(`DartLean.locallyChain_of_distrib`). -/
theorem isUniversallyCatenaryRing_of_distrib_of_minimal_or_maximal
    (hdist : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K)
    (h : ∀ I : Ideal R, I.IsPrime → I ∈ minimalPrimes R ∨ I.IsMaximal) :
    IsUniversallyCatenaryRing R := by
  have hdim1 : Ring.KrullDimLE 1 R := Ring.KrullDimLE.mk₁ h
  have hdim : ringKrullDim R < ⊤ :=
    (Ring.krullDimLE_iff.mp hdim1).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  exact isUniversallyCatenaryRing_of_locallyChain hdim fun q _ =>
    DartLean.locallyChain_of_distrib hdist q

end JacobsonUC

end DartLean
