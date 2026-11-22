module

public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Rings.R_36.P_125

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000036` is **not** J-1 (`PROP_000141`)

`R = ℤ + xℚ[x]`.  The regular locus is *not* open (in particular it is not `D(x) ∪ D(1 + x)`:
`D(1 + x)` contains every `M_p = pℤ + xℚ[x]`).

* `M = xℚ[x]` is a regular point: `M` avoids the nonzero integers, so `R_M = ℚ[x]_(x)`, a DVR
  (`isLocalization_isLocalization_atPrime_isLocalization`).
* `M_p` is not: `R_{M_p}` is not Noetherian.  The extension `N = M R_{M_p}` satisfies `N = p N`
  (`f = p · (f/p)` with `f/p ∈ M`) and `p ∈ M_p`, so a finitely generated `N` would vanish by
  Nakayama; but `x ∈ N` is nonzero.
* Every open set containing `M` contains some `D(f)` with `f ∉ M`, i.e. with nonzero constant
  term `n`; for a prime `p ∤ n`, `f ∉ M_p`, so the open set contains a singular point. -/

namespace R_36

open R_36 R_36

/-- `M = xℚ[x] ∩ R` is the contraction of `(x) ⊆ ℚ[x]`. -/
theorem comap_span_X :
    (Ideal.span {(X : Polynomial ℚ)}).comap (algebraMap R_36 (Polynomial ℚ)) = Mid := by
  ext f
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, algebraMap_eq, Polynomial.X_dvd_iff, mem_Mid]

theorem Mid_isPrime : Mid.IsPrime := by
  rw [← comap_span_X]
  have : (Ideal.span {(X : Polynomial ℚ)}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr Polynomial.prime_X
  exact Ideal.comap_isPrime _ _

/-- `M` is a regular point. -/
theorem Mid_mem_regularLocus :
    (⟨Mid, Mid_isPrime⟩ : PrimeSpectrum R_36) ∈ regularLocus R_36 := by
  have hp : (Ideal.span {(X : Polynomial ℚ)}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr Polynomial.prime_X
  let T := Localization.AtPrime (Ideal.span {(X : Polynomial ℚ)})
  have hT : IsLocalization.AtPrime T
      ((Ideal.span {(X : Polynomial ℚ)}).comap (algebraMap R_36 (Polynomial ℚ))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S36 T _
  have : @Ideal.IsPrime R_36 _ Mid := Mid_isPrime
  have key : ∀ (I : Ideal R_36) [I.IsPrime], I = Mid → IsLocalization.AtPrime T I →
      IsLocalization Mid.primeCompl T := by
    rintro I _ rfl h; exact h
  have hT' := key _ comap_span_X hT
  let e : Localization.AtPrime Mid ≃ₐ[R_36] T :=
    IsLocalization.algEquiv Mid.primeCompl (Localization.AtPrime Mid) T
  change IsRegularLocalRing (Localization.AtPrime Mid)
  exact IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv

/-- `M_p` is not a regular point: `R_{M_p}` is not Noetherian. -/
theorem Mp_notMem_regularLocus (p : ℕ) [Fact p.Prime] :
    (⟨Mp p, (Mp_isMaximal p).isPrime⟩ : PrimeSpectrum R_36) ∉ regularLocus R_36 := by
  intro hreg
  have : (Mp p).IsPrime := (Mp_isMaximal p).isPrime
  have hreg' : IsRegularLocalRing (Localization.AtPrime (Mp p)) := hreg
  set L := Localization.AtPrime (Mp p)
  let φ := algebraMap R_36 L
  have hφ : Function.Injective φ :=
    IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors (Mp p))
  set N : Ideal L := Mid.map φ
  have hpmem : (p : R_36) ∈ Mp p := by
    rw [Mp, RingHom.mem_ker, RingHom.comp_apply, map_natCast, map_natCast,
      ZMod.natCast_self]
  have hNle : N ≤ IsLocalRing.maximalIdeal L • N := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    have hp0 : ((p : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hf0 : (f : Polynomial ℚ).coeff 0 = 0 := mem_Mid.mp hf
    have hg : (C ((p : ℚ))⁻¹ * (f : Polynomial ℚ)) ∈ R_36 := ⟨0, by simp [hf0]⟩
    let g : R_36 := ⟨_, hg⟩
    have hgM : g ∈ Mid := mem_Mid.mpr (by simp [g, hf0])
    have hfg : f = (p : R_36) * g := by
      apply Subtype.ext
      change (f : Polynomial ℚ) = ((p : R_36) : Polynomial ℚ) * (C ((p : ℚ))⁻¹ * f)
      have : ((p : R_36) : Polynomial ℚ) = C (p : ℚ) := by simp
      rw [this, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hp0, C_1, one_mul]
    rw [Ideal.mem_comap, hfg, map_mul, smul_eq_mul]
    refine Ideal.mul_mem_mul ?_ (Ideal.mem_map_of_mem _ hgM)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L (Mp p) _).mpr hpmem
  have hN := Submodule.eq_bot_of_le_smul_of_le_jacobson _ N
    (IsNoetherian.noetherian N) hNle (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  have hx : φ R_36X ∈ N := Ideal.mem_map_of_mem _ (by
    rw [mem_Mid]; simp [R_36X])
  rw [hN, Ideal.mem_bot, ← map_zero φ] at hx
  exact R_36X_ne_zero (hφ hx)

end R_36

open R_36 R_36 R_36 in
/-- **`RING_000036` is not J-1** (`PROP_000141`): its regular locus is not open. -/
@[dart_ring_property]
theorem not_P_141_R_36 : ¬ P_141 R_36 := by
  rintro ⟨_, hopen⟩
  have hopen' : IsOpen (regularLocus R_36) := hopen
  obtain ⟨U, ⟨f, rfl⟩, hMid, hU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens).exists_subset_of_mem_open
      Mid_mem_regularLocus hopen'
  have hf : f ∉ Mid := hMid
  have hn : R_36intCoeff f ≠ 0 := fun h => hf (by rw [Mid, RingHom.mem_ker]; exact h)
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((R_36intCoeff f).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  refine Mp_notMem_regularLocus p (hU ?_)
  change f ∉ Mp p
  intro hfp
  rw [Mp, RingHom.mem_ker, RingHom.comp_apply, eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hfp
  have h := Int.natAbs_dvd_natAbs.mpr hfp
  rw [Int.natAbs_natCast] at h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h
  omega

end DartLean
