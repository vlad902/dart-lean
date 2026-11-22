module

public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

universe u v

open IsLocalRing

namespace DartLean

/-! # Regularity of a local ring from a regular principal localization -/

section Smooth

variable (R : Type u) (S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- If some element outside a prime `q` has regular localization `S_x`, then `S_q` is regular
local. -/
theorem isRegularLocalRing_atPrime_of_isRegularRing_away {x : S}
    (hx : IsRegularRing (Localization.Away x)) (q : Ideal S) [q.IsPrime] (hxq : x ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have hdisj : Disjoint ((Submonoid.powers x : Submonoid S) : Set S) (q : Set S) := by
    rw [Set.disjoint_left]
    rintro a ⟨n, rfl⟩ ha
    exact hxq (Ideal.IsPrime.mem_of_pow_mem ‹q.IsPrime› n ha)
  set p : Ideal (Localization.Away x) := q.map (algebraMap S (Localization.Away x)) with hp
  have hpprime : p.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x)
      (Localization.Away x) q ‹q.IsPrime› hdisj
  have hcomap : p.comap (algebraMap S (Localization.Away x)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x)
      (Localization.Away x) ‹q.IsPrime› hdisj
  have hcompl : (p.comap (algebraMap S (Localization.Away x))).primeCompl = q.primeCompl := by
    ext a
    simp only [Ideal.mem_primeCompl_iff]
    rw [hcomap]
  have hloc : IsLocalization q.primeCompl (Localization.AtPrime p) := by
    have h : IsLocalization (p.comap (algebraMap S (Localization.Away x))).primeCompl
        (Localization.AtPrime p) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Submonoid.powers x) (Localization.AtPrime p) p
    rwa [hcompl] at h
  have := hx.isRegularLocalRing_localization p
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime p)
      (Localization.AtPrime q)).toRingEquiv

end Smooth

end DartLean
