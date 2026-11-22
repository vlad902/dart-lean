module

public import DartLean.Slop.CommutativeAlgebra.GoldmanDVR
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Goldman domains and Krull dimension

This file adds the two dimension-theoretic halves of `PROP_000145` ("Goldman domain",
a.k.a. G-domain) that DART's own reason texts appeal to, on top of the divisibility criterion of
`GoldmanDVR.lean`.

* `forall_dvd_pow_of_P_145` is the **converse** of `P_145_of_forall_dvd_pow`: a Goldman domain
  has a nonzero `u` such that *every* nonzero element divides a power of `u`.  Together the two
  make "`P_145 R ↔ ∃ u ≠ 0, ∀ b ≠ 0, ∃ n, b ∣ uⁿ`" (`P_145_iff_exists_forall_dvd_pow`), which is
  the workable form of the definition.

* `P_145_of_dimensionLEOne_of_mem_jacobson`: **a domain of Krull dimension `≤ 1` with a nonzero
  element in its Jacobson radical is a Goldman domain.**  Concretely: every *local* or
  *semilocal* domain of dimension `≤ 1` that is not a field.  This is DART's stated reason for
  `RING_000055`, `RING_000065` ("semilocal Noetherian domain with dimension 1") and
  `RING_000064`, and needs no Noetherian hypothesis: if `b ≠ 0` then every prime over `(b)` is
  nonzero, hence maximal, hence contains the Jacobson radical, so `u ∈ √(b)`.
-/

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **Every nonzero element of a Goldman domain divides a power of the witness.**  Applying the
localization's `surj` field to `1 / b ∈ Frac R` produces `x` and `n` with `uⁿ = b * x`. -/
theorem forall_dvd_pow_of_isLocalization_away {u : R} (_hu : u ≠ 0)
    [IsLocalization.Away u (FractionRing R)] (b : R) (hb : b ≠ 0) : ∃ n : ℕ, b ∣ u ^ n := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  have hb' : algebraMap R (FractionRing R) b ≠ 0 := fun h => hb (hinj (by simpa using h))
  obtain ⟨⟨x, s⟩, hxs⟩ :=
    IsLocalization.surj (M := Submonoid.powers u) (S := FractionRing R)
      (algebraMap R (FractionRing R) b)⁻¹
  obtain ⟨n, hn0⟩ := s.property
  have hn : u ^ n = (s : R) := hn0
  refine ⟨n, x, ?_⟩
  apply hinj
  have hxs' : (algebraMap R (FractionRing R) b)⁻¹ * algebraMap R (FractionRing R) (u ^ n)
      = algebraMap R (FractionRing R) x := by
    rw [hn]; exact hxs
  have := congrArg (fun z => algebraMap R (FractionRing R) b * z) hxs'
  simp only [map_mul] at this ⊢
  rw [← mul_assoc, mul_inv_cancel₀ hb', one_mul] at this
  exact this

/-- The workable restatement of `PROP_000145` for a domain. -/
theorem P_145_iff_exists_forall_dvd_pow :
    P_145 R ↔ ∃ u : R, u ≠ 0 ∧ ∀ b : R, b ≠ 0 → ∃ n : ℕ, b ∣ u ^ n := by
  constructor
  · intro h
    obtain ⟨hcomm, hdom, u, hu, hloc⟩ := h
    have : IsLocalization.Away u (FractionRing R) := hloc
    exact ⟨u, hu, forall_dvd_pow_of_isLocalization_away hu⟩
  · rintro ⟨u, hu, h⟩
    exact P_145_of_forall_dvd_pow u hu h

/-- Extraction form of `P_145_iff_exists_forall_dvd_pow`. -/
theorem exists_forall_dvd_pow_of_P_145 (h : P_145 R) :
    ∃ u : R, u ≠ 0 ∧ ∀ b : R, b ≠ 0 → ∃ n : ℕ, b ∣ u ^ n :=
  P_145_iff_exists_forall_dvd_pow.mp h

/-- **A domain of Krull dimension `≤ 1` with a nonzero Jacobson-radical element is a Goldman
domain.**  For `b ≠ 0`, every prime `J ⊇ (b)` is nonzero, hence maximal
(`Ring.DimensionLEOne`), hence contains `Ring.jacobson R ∋ u`; so `u` lies in every prime over
`(b)`, i.e. `u ∈ √(b)`, i.e. `b ∣ uⁿ` for some `n`. -/
theorem P_145_of_dimensionLEOne_of_mem_jacobson [Ring.DimensionLEOne R] (u : R) (hu : u ≠ 0)
    (hj : u ∈ Ring.jacobson R) : P_145 R := by
  refine P_145_of_forall_dvd_pow u hu ?_
  intro b hb
  have hmem : u ∈ (Ideal.span ({b} : Set R)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.mpr ?_
    rintro J ⟨hJle, hJp⟩
    have hbJ : b ∈ J := hJle (Ideal.mem_span_singleton_self b)
    have hJ0 : J ≠ ⊥ := fun h => hb (by simpa [h] using hbJ)
    have : Ideal.IsMaximal J := Ring.DimensionLEOne.maximalOfPrime hJ0 hJp
    exact Ring.jacobson_le_of_isMaximal J hj
  obtain ⟨n, hn⟩ := hmem
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

/-- The local case: a local domain of Krull dimension `≤ 1` that is not a field is a Goldman
domain (take any nonzero element of the maximal ideal). -/
theorem P_145_of_isLocalRing_of_dimensionLEOne [IsLocalRing R] [Ring.DimensionLEOne R]
    (h : ¬ IsField R) : P_145 R := by
  have hne : IsLocalRing.maximalIdeal R ≠ ⊥ := fun hb =>
    h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hb)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine P_145_of_dimensionLEOne_of_mem_jacobson u hu0 ?_
  rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]

end DartLean
