module

public import DartLean.Slop.NCAdicCompletion.Comparison
public import DartLean.Slop.CommutativeAlgebra.NormalAscent
public import DartLean.Slop.RingProperties.P_119.PowerSeriesAssembly
public import TauCeti.RingTheory.AdicCompletion.LocalRing

@[expose] public section

open IsLocalRing

namespace DartLean

/-! # Local domains with a principal maximal ideal are analytically normal

Let `R` be a local domain whose maximal ideal is `(π)`, `π ≠ 0` (no Noetherian hypothesis: e.g. a
valuation domain with value group `ℤⁿ`, lex).  Put `P = ⋂ₖ 𝔪ᵏ = ⋂ₖ (πᵏ)`.  Every `x ∉ P` is
`πʲ u` with `u` a unit, so `P` is prime and every ideal of `R` containing `P` is `P` or some
`(πʲ)`: `R ⧸ P` is a local principal ideal domain, i.e. a regular local ring (a DVR or a field).
Since `P ⊆ 𝔪ᵏ` for all `k`, the `𝔪`-adic completion of `R` is that of `R ⧸ P`
(`NCAdicCompletion.equivQuotientOfLePow`), a regular local ring (Stacks 07NY, a TauCeti instance),
hence an integrally closed domain and a normal ring. -/

namespace PrincipalMaximal

variable {R : Type u} [CommRing R] [IsLocalRing R] {π : R}
  (hπ : maximalIdeal R = Ideal.span {π})
include hπ

theorem maximalIdeal_pow (k : ℕ) : maximalIdeal R ^ k = Ideal.span {π ^ k} := by
  rw [hπ, Ideal.span_singleton_pow]

theorem not_isUnit_pi : ¬ IsUnit π := by
  have : π ∈ maximalIdeal R := by rw [hπ]; exact Ideal.mem_span_singleton_self π
  exact (mem_maximalIdeal π).mp this

theorem pow_notMem_span_pow_succ [IsDomain R] (hπ0 : π ≠ 0) (a : ℕ) : π ^ a ∉ Ideal.span {π ^ (a + 1)} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have h1 : π ^ a * (1 - π * c) = 0 := by linear_combination -hc
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact pow_ne_zero a hπ0 h2
  · exact not_isUnit_pi hπ (IsUnit.of_mul_eq_one c (by linear_combination -h2))

/-- `x ∈ (πʲ) ∖ (πʲ⁺¹)` is `πʲ` times a unit. -/
theorem exists_unit_of_mem {x : R} {j : ℕ} (hx : x ∈ Ideal.span {π ^ j})
    (hx' : x ∉ Ideal.span {π ^ (j + 1)}) : ∃ u : R, IsUnit u ∧ x = π ^ j * u := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
  refine ⟨y, ?_, rfl⟩
  by_contra hy
  have hym : y ∈ Ideal.span {π} := by rw [← hπ]; exact (mem_maximalIdeal y).mpr hy
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hym
  exact hx' (Ideal.mem_span_singleton.mpr ⟨z, by ring⟩)

/-- The ideal `P = ⋂ₖ 𝔪ᵏ`. -/
def P (R : Type u) [CommRing R] [IsLocalRing R] : Ideal R := ⨅ k : ℕ, maximalIdeal R ^ k

omit hπ in
theorem P_le_pow (k : ℕ) : P R ≤ maximalIdeal R ^ k := iInf_le _ k

/-- Every `x ∉ P` is `πʲ u` with `u` a unit. -/
theorem exists_pow_mul_unit {x : R} (hx : x ∉ P R) :
    ∃ j : ℕ, ∃ u : R, IsUnit u ∧ x = π ^ j * u ∧ x ∉ Ideal.span {π ^ (j + 1)} := by
  classical
  have hex : ∃ k, x ∉ maximalIdeal R ^ k := by
    by_contra h
    push Not at h
    exact hx (Submodule.mem_iInf _ |>.mpr h)
  set k := Nat.find hex
  have hk : x ∉ maximalIdeal R ^ k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top] at hk
    exact hk Submodule.mem_top
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hxj : x ∈ maximalIdeal R ^ j := by
    have := Nat.find_min hex (show j < k by omega)
    push Not at this
    exact this
  rw [maximalIdeal_pow hπ] at hxj hk
  rw [hj] at hk
  obtain ⟨u, hu, rfl⟩ := exists_unit_of_mem hπ hxj hk
  exact ⟨j, u, hu, rfl, hk⟩

theorem P_isPrime [IsDomain R] (hπ0 : π ≠ 0) : (P R).IsPrime := by
  refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : R) ∈ maximalIdeal R ^ 1 := P_le_pow 1 (htop ▸ Submodule.mem_top)
    rw [pow_one] at h1
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · by_contra hcon
    push Not at hcon
    obtain ⟨i, u, hu, rfl, -⟩ := exists_pow_mul_unit hπ hcon.1
    obtain ⟨j, w, hw, rfl, -⟩ := exists_pow_mul_unit hπ hcon.2
    have hmem : π ^ i * u * (π ^ j * w) ∈ Ideal.span {π ^ (i + j + 1)} := by
      rw [← maximalIdeal_pow hπ]; exact P_le_pow _ hxy
    have : π ^ (i + j) ∈ Ideal.span {π ^ (i + j + 1)} := by
      have e : π ^ (i + j) = π ^ i * u * (π ^ j * w) * ↑((hu.mul hw).unit⁻¹) := by
        rw [show π ^ i * u * (π ^ j * w) = π ^ (i + j) * (u * w) by ring, mul_assoc,
          IsUnit.mul_val_inv, mul_one]
      rw [e]
      exact Ideal.mul_mem_right _ _ hmem
    exact pow_notMem_span_pow_succ hπ hπ0 _ this

/-- Every ideal containing `P` is `P` or a power of `𝔪`. -/
theorem eq_P_or_eq_span (J : Ideal R) (hJ : P R ≤ J) :
    J = P R ∨ ∃ j : ℕ, J = Ideal.span {π ^ j} := by
  classical
  by_cases hall : ∀ k, J ≤ maximalIdeal R ^ k
  · exact Or.inl (le_antisymm (le_iInf hall) hJ)
  · right
    push Not at hall
    set k := Nat.find hall
    have hk : ¬ J ≤ maximalIdeal R ^ k := Nat.find_spec hall
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Ideal.one_eq_top] at hk
      exact hk le_top
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hJj : J ≤ maximalIdeal R ^ j := by
      have := Nat.find_min hall (show j < k by omega)
      push Not at this
      exact this
    rw [maximalIdeal_pow hπ] at hJj hk
    rw [hj] at hk
    obtain ⟨x, hxJ, hxk⟩ := Set.not_subset.mp hk
    obtain ⟨u, hu, rfl⟩ := exists_unit_of_mem hπ (hJj hxJ) hxk
    refine ⟨j, le_antisymm hJj ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have : π ^ j = π ^ j * u * ↑(hu.unit⁻¹) := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ hxJ

/-- `R ⧸ P` is a principal ideal ring. -/
theorem isPrincipalIdealRing_quotient : IsPrincipalIdealRing (R ⧸ P R) := by
  refine ⟨fun J => ?_⟩
  have hJ : J = (J.comap (Ideal.Quotient.mk (P R))).map (Ideal.Quotient.mk (P R)) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J).symm
  have hle : P R ≤ J.comap (Ideal.Quotient.mk (P R)) := fun x hx => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J.zero_mem
  rcases eq_P_or_eq_span hπ _ hle with h | ⟨j, h⟩
  · rw [hJ, h, Ideal.map_quotient_self]
    exact ⟨0, by simp⟩
  · rw [hJ, h, Ideal.map_span, Set.image_singleton]
    exact ⟨_, rfl⟩

/-- **A local domain with nonzero principal maximal ideal is analytically normal**: its
`𝔪`-adic completion is a normal ring. -/
theorem isNormalRing_adicCompletion [IsDomain R] (hπ0 : π ≠ 0) : IsNormalRing (AdicCompletion (maximalIdeal R) R) := by
  have hP := P_isPrime hπ hπ0
  set Q := R ⧸ P R
  have : IsDomain Q := Ideal.Quotient.isDomain _
  have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsPrincipalIdealRing Q := isPrincipalIdealRing_quotient hπ
  have : IsDomain (AdicCompletion (maximalIdeal Q) Q) := isDomain_of_isRegularLocalRing _
  have : IsIntegrallyClosed (AdicCompletion (maximalIdeal Q) Q) :=
    IsRegularLocalRing.isIntegrallyClosed _
  have hnorm : IsNormalRing (AdicCompletion (maximalIdeal Q) Q) :=
    isNormalRing_of_isIntegrallyClosed _
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk (P R)) = maximalIdeal Q :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  let e : AdicCompletion (maximalIdeal R) R ≃+*
      AdicCompletion ((maximalIdeal R).map (Ideal.Quotient.mk (P R))) Q :=
    ((NCAdicCompletion.equivAdicCompletion _).symm.trans
      (NCAdicCompletion.equivQuotientOfLePow (maximalIdeal R) (P R) P_le_pow)).trans
      (NCAdicCompletion.equivAdicCompletion _)
  rw [hmap] at e
  exact DartLean.IsNormalRing.of_ringEquiv' e.symm hnorm

end PrincipalMaximal

end DartLean
