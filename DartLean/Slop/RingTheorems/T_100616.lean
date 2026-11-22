module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100616` — commutative ∧ Cohen–Macaulay ∧ Kasch ⟹ Artinian

**Proof.**  Let `R` be commutative, Cohen–Macaulay (`P_117`: Noetherian with every `R_p` a
Cohen–Macaulay local ring) and Kasch.
1. *Kasch:* every maximal ideal is `𝔪 = ann(a)` for some `a`
   (`MinInjKasch.exists_kasch_elem`).
2. Then `𝔪 R_𝔪 = ann(a / 1)`, so the maximal ideal of `R_𝔪` is an associated prime of `R_𝔪`.
3. In a Cohen–Macaulay local ring the associated primes are the minimal primes
   (`associatedPrimes_self_eq_minimalPrimes`, mathlib PR #26218), so `𝔪 R_𝔪` is minimal, i.e.
   `dim R_𝔪 = 0` and every prime contained in `𝔪` equals `𝔪`.
4. Hence every prime of `R` is maximal, and a zero-dimensional Noetherian ring is Artinian.

Only "Noetherian with no embedded associated prime at a maximal ideal" is used from
Cohen–Macaulay.  No literature source is known for this rule; the steps are standard (Matsumura, *Commutative Ring Theory*, Thm 17.3
for "CM ⟹ no embedded primes").  The rule is stated with DaRT's side code `2` for Kasch and
Artinian (`T_100616`); `T_100616_right` is its mirror.
-/

namespace CMKasch

variable {R : Type u} [CommRing R]

/-- If `𝔪 = ann(a)` then the maximal ideal of `R_𝔪` is the annihilator of `a / 1`, hence an
associated prime of `R_𝔪`. -/
theorem maximalIdeal_mem_associatedPrimes {m : Ideal R} [m.IsPrime] {a : R}
    (ha : ∀ x : R, x * a = 0 ↔ x ∈ m) [IsNoetherianRing (Localization.AtPrime m)] :
    maximalIdeal (Localization.AtPrime m) ∈
      associatedPrimes (Localization.AtPrime m) (Localization.AtPrime m) := by
  set S := Localization.AtPrime m
  refine isAssociatedPrime_iff.mpr ⟨inferInstance, algebraMap R S a, ?_⟩
  ext r
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl r
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff S m, Submodule.mem_colon_singleton,
    Submodule.mem_bot, smul_eq_mul, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_eq_zero_iff]
  constructor
  · intro hs
    exact ⟨1, by rw [OneMemClass.coe_one, one_mul, mul_comm]; exact (ha s).mpr hs⟩
  · rintro ⟨u, hu⟩
    have hus : (u : R) * s ∈ m := (ha _).mp (by rw [← hu]; ring)
    exact ((‹m.IsPrime›).mem_or_mem hus).resolve_left u.property

/-- **Core of T_100616.**  A Noetherian Cohen–Macaulay ring in which every maximal ideal is the
annihilator of an element is Artinian. -/
theorem isArtinianRing [IsNoetherianRing R] [IsCohenMacaulayRing R]
    (hK : ∀ m : Ideal R, m.IsMaximal → ∃ a : R, ∀ x : R, x * a = 0 ↔ x ∈ m) :
    IsArtinianRing R := by
  refine isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
    ⟨inferInstance, Ring.KrullDimLE.mk₀ fun p hp => ?_⟩
  obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp.ne_top
  obtain ⟨a, ha⟩ := hK m hm
  set S := Localization.AtPrime m
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing m.primeCompl S inferInstance
  have : IsCohenMacaulayLocalRing S := (isCohenMacaulayRing_def R).mp inferInstance m hm.isPrime
  have hass := maximalIdeal_mem_associatedPrimes ha
  rw [associatedPrimes_self_eq_minimalPrimes] at hass
  have hd : Disjoint (m.primeCompl : Set R) p :=
    Set.disjoint_left.mpr fun _ hx hxp => hx (hpm hxp)
  have hpS := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl S p hp hd
  have hge := hass.2 ⟨hpS, bot_le⟩ (le_maximalIdeal hpS.ne_top)
  have hmp : m ≤ p := by
    have h := Ideal.comap_mono (f := algebraMap R S) hge
    have h1 : (maximalIdeal S).comap (algebraMap R S) = m := Localization.AtPrime.under_maximalIdeal
    have h2 : (p.map (algebraMap R S)).comap (algebraMap R S) = p :=
      IsLocalization.under_map_of_isPrime_disjoint m.primeCompl S hp hd
    rwa [h1, h2] at h
  exact le_antisymm hpm hmp ▸ hm

end CMKasch

variable {R : Type u} [Ring R]

/-- **T_100616** (matching `T_100616/LOG.yaml`, side codes `0:1 ∧ 0:117 ∧ 2:81 ⟹ 2:63`):
*commutative ∧ Cohen–Macaulay ∧ Kasch ⟹ Artinian.* -/
@[dart_ring_theorem]
theorem T_100616 : P_1 R ∧ P_117 R ∧ P_81.left R → P_63.left R := by
  rintro ⟨h1, h117, h81⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  obtain ⟨_, hrest⟩ := h117
  have : IsNoetherianRing R := hrest.1
  have : IsCohenMacaulayRing R := hrest.2
  exact CMKasch.isArtinianRing fun m hm => by
    obtain ⟨k, -, hk⟩ := MinInjKasch.exists_kasch_elem h81 hm
    exact ⟨k, hk⟩

/-- **T_100616, mirror** (side codes `0:1 ∧ 0:117 ∧ 3:81 ⟹ 3:63`). -/
theorem T_100616_right : P_1 R ∧ P_117 R ∧ P_81.right R → P_63.right R := by
  rintro ⟨h1, h117, h81⟩
  exact T_100616 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_1).mp h1,
    (SymmetricRingProperty.symmetric_iff R P_117).mp h117, h81⟩

end DartLean
