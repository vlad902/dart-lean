module

public import DartLean.Slop.Completion.MaximalRingChart
public import DartLean.Slop.RingProperties.P_119.Def
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

@[expose] public section

universe u

namespace DartLean

/-! # The completion of a normal linearly compact local domain, given Lemma X

Let `R` be an integrally closed linearly compact local domain and `I = ⋂ₙ 𝔪ⁿ`, the kernel of
`R → R̂`.

* `MaximalNormal.isNormalRing_quotient_of_dvd_total`: if every `a ∉ I` is comparable under
  divisibility with every `b`, then `I` is prime and `R ⧸ I` is a valuation domain, hence normal.
  For primality: if `a, b ∉ I`, say `a ∉ 𝔪ᵏ` and `b ∉ 𝔪ˡ`, then comparability gives
  `𝔪ᵏ ⊆ aR` and `𝔪ˡ ⊆ bR`, so `ab ∈ I` would give `ab ∈ 𝔪ᵏ⁺ˡ⁺¹ ⊆ ab𝔪`, impossible.
* `MaximalNormal.dvd_or_dvd_of_not_isCic`: if `R` is not completely integrally closed, the
  hypothesis above holds.  `exists_powInf_ne_bot_of_not_isCic` gives a nonzero nonunit `u` with
  `⋂ₙ uⁿR ≠ 0`.  An `a ∉ I` is not divisible by some `uⁿ`, so by
  `dvd_or_dvd_of_powInf_ne_bot` (for `uⁿ`) it divides `uⁿ`; then `⋂ₖ aᵏR ⊇ ⋂ₖ uⁿᵏR ≠ 0` and
  `dvd_or_dvd_of_powInf_ne_bot` (for `a`) gives the claim.
* `MaximalNormal.isNormalRing_quotient_of_lemmaX`: the non-Noetherian case of `T_101936`.  If `R`
  is completely integrally closed then `R` is a valuation ring or Noetherian (the hypothesis
  `hX`); in the valuation-ring case every pair is comparable.

The proof needs only the comparability of every element outside `⋂ₙ 𝔪ⁿ`: no divided prime, no
localisation `R_P`, and no separate computation of the completion of `R/P` as a field or DVR are
needed.
-/

open IsLocalRing MaximalRing

namespace MaximalNormal

variable {R : Type u} [CommRing R]

/-- Membership in the kernel of `R → R̂` (the `𝔪`-adic completion). -/
theorem mem_ker_algebraMap_adicCompletion (J : Ideal R) (x : R) :
    x ∈ RingHom.ker (algebraMap R (AdicCompletion J R)) ↔ ∀ n : ℕ, x ∈ J ^ n := by
  rw [RingHom.mem_ker, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  constructor
  · intro h n
    have := congrArg (fun z : AdicCompletion J R => z.val n) h
    simp only [AdicCompletion.of_apply, AdicCompletion.val_zero, Submodule.mkQ_apply] at this
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h
    ext n
    simp only [AdicCompletion.of_apply, AdicCompletion.val_zero, Submodule.mkQ_apply]
    simpa [Ideal.Quotient.eq_zero_iff_mem] using h n

/-- An integrally closed domain is a normal ring. -/
theorem isNormalRing_of_isDomain_of_isIntegrallyClosed {A : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] : IsNormalRing A := fun p _ =>
  ⟨inferInstance, isIntegrallyClosed_of_isLocalization (S := Localization.AtPrime p)
    p.primeCompl p.primeCompl_le_nonZeroDivisors⟩

variable [IsDomain R] [IsLocalRing R]

/-- If every element outside `⋂ₙ 𝔪ⁿ` is comparable under divisibility with every element, then
`R ⧸ ⋂ₙ 𝔪ⁿ` (i.e. `R̂`, for linearly compact `R`) is a valuation domain, hence a normal ring. -/
theorem isNormalRing_quotient_of_dvd_total
    (h : ∀ a b : R, a ∉ RingHom.ker (algebraMap R (AdicCompletion (maximalIdeal R) R)) →
      a ∣ b ∨ b ∣ a) :
    IsNormalRing (R ⧸ RingHom.ker (algebraMap R (AdicCompletion (maximalIdeal R) R))) := by
  set I := RingHom.ker (algebraMap R (AdicCompletion (maximalIdeal R) R))
  have hmem : ∀ x, x ∈ I ↔ ∀ n : ℕ, x ∈ maximalIdeal R ^ n :=
    mem_ker_algebraMap_adicCompletion _
  -- `a ∉ 𝔪ᵏ` gives `𝔪ᵏ ⊆ aR`.
  have hle : ∀ a, a ∉ I → ∀ k, a ∉ maximalIdeal R ^ k → maximalIdeal R ^ k ≤ Ideal.span {a} := by
    intro a ha k hak x hx
    rcases h a x ha with hax | hxa
    · exact Ideal.mem_span_singleton.mpr hax
    · exact (hak (Ideal.mem_of_dvd _ hxa hx)).elim
  have hprime : I.IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
      exact (maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ (by simpa using (hmem 1).mp h1 1) isUnit_one)
    by_contra hne
    rw [not_or] at hne
    obtain ⟨ha, hb⟩ := hne
    obtain ⟨k, hk⟩ : ∃ k, a ∉ maximalIdeal R ^ k := by
      by_contra hc; push Not at hc; exact ha ((hmem a).mpr hc)
    obtain ⟨l, hl⟩ : ∃ l, b ∉ maximalIdeal R ^ l := by
      by_contra hc; push Not at hc; exact hb ((hmem b).mpr hc)
    have ha0 : a ≠ 0 := by rintro rfl; exact ha I.zero_mem
    have hb0 : b ≠ 0 := by rintro rfl; exact hb I.zero_mem
    have hmab : a * b ∈ Ideal.span {a * b} * maximalIdeal R := by
      have h1 : a * b ∈ maximalIdeal R ^ k * maximalIdeal R ^ l * maximalIdeal R := by
        rw [← pow_add, ← pow_succ]; exact (hmem _).mp hab _
      rw [← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mono (Ideal.mul_mono (hle a ha k hk) (hle b hb l hl)) le_rfl h1
    obtain ⟨z, hz, hzab⟩ := Ideal.mem_span_singleton_mul.mp hmab
    have hz1 : z = 1 := by
      have : a * b * (z - 1) = 0 := by rw [mul_sub, hzab, mul_one, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero ha0 hb0))
    exact (maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hz (hz1 ▸ isUnit_one))
  have : ValuationRing (R ⧸ I) := by
    refine (ValuationRing.iff_dvd_total).mpr ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    by_cases ha : a ∈ I
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Or.inr (dvd_zero _)
    · rcases h a b ha with hab | hba
      · exact Or.inl (map_dvd _ hab)
      · exact Or.inr (map_dvd _ hba)
  exact isNormalRing_of_isDomain_of_isIntegrallyClosed

variable [IsIntegrallyClosed R]

/-- If `R` is not completely integrally closed, every element outside `⋂ₙ 𝔪ⁿ` is comparable
under divisibility with every element. -/
theorem dvd_or_dvd_of_not_isCic (hlc : IsLinearlyCompact R R) (hcic : ¬ IsCic R) (a b : R)
    (ha : a ∉ RingHom.ker (algebraMap R (AdicCompletion (maximalIdeal R) R))) :
    a ∣ b ∨ b ∣ a := by
  obtain ⟨u, -, hu, hL⟩ := exists_powInf_ne_bot_of_not_isCic hlc hcic
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hcu : ∀ n, u ^ n ∣ c := fun n => Ideal.mem_span_singleton.mp (mem_powInf.mp hc n)
  obtain ⟨n, hn⟩ : ∃ n, ¬ u ^ n ∣ a := by
    by_contra hc'
    push Not at hc'
    refine ha ((mem_ker_algebraMap_adicCompletion _ a).mpr fun n => ?_)
    exact Ideal.mem_of_dvd _ (hc' n) (Ideal.pow_mem_pow ((mem_maximalIdeal u).mpr hu) n)
  -- `c ∈ ⋂ₖ (uⁿ)ᵏR`, so by AI1 `uⁿ ∣ a` or `a ∣ uⁿ`; the former is excluded.
  have hLn : powInf (u ^ n) ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨c, mem_powInf.mpr fun k => Ideal.mem_span_singleton.mpr (by rw [← pow_mul]; exact hcu _),
      hc0⟩
  have hau : a ∣ u ^ n := (dvd_or_dvd_of_powInf_ne_bot hlc hLn a).resolve_left hn
  have hLa : powInf a ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨c, mem_powInf.mpr fun k => Ideal.mem_span_singleton.mpr
      ((pow_dvd_pow_of_dvd hau k).trans (by rw [← pow_mul]; exact hcu _)), hc0⟩
  exact dvd_or_dvd_of_powInf_ne_bot hlc hLa b

/-- **The non-Noetherian case of `T_101936`, assuming Lemma X.**  For a non-Noetherian linearly
compact integrally closed local domain `R`, `R ⧸ ⋂ₙ 𝔪ⁿ` is a normal ring, provided that `R` is a
valuation ring or Noetherian as soon as it is completely integrally closed (`hX`, Lemma X). -/
theorem isNormalRing_quotient_of_lemmaX (hlc : IsLinearlyCompact R R)
    (hN : ¬ IsNoetherianRing R)
    (hX : (∀ x : FractionRing R, (∃ c : R, c ≠ 0 ∧ ∀ n : ℕ, ∃ r : R,
        algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) c * x ^ n) →
      ∃ r : R, algebraMap R (FractionRing R) r = x) →
      ValuationRing R ∨ IsNoetherianRing R) :
    IsNormalRing (R ⧸ RingHom.ker (algebraMap R (AdicCompletion (maximalIdeal R) R))) := by
  refine isNormalRing_quotient_of_dvd_total fun a b ha => ?_
  by_cases hcic : IsCic R
  · have : ValuationRing R := (hX hcic).resolve_right hN
    exact ValuationRing.dvd_total a b
  · exact dvd_or_dvd_of_not_isCic hlc hcic a b ha

end MaximalNormal

end DartLean
