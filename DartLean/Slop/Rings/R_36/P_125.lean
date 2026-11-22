module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_36.Krull
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Totient

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000036` is a Jacobson ring (`PROP_000125`)

`R = ℤ + xℚ[x]`.  Classify a prime `P`:

* `P` contains a nonzero integer: `P` is maximal (`R_36.isMaximal_of_intCast_mem`).
* Otherwise `P` is the contraction of a prime `Q` of `ℚ[x] = R[1/n : n ≠ 0]`.
  - `x ∈ P`: then `P = M = xℚ[x]` (`(xg)² = x · xg²`), the intersection of the maximal ideals
    `pℤ + M`.
  - `P = 0`: the intersection of the maximal ideals `ker (f ↦ f(a))`, `a ≠ 0`.
  - otherwise `Q` is a maximal ideal of `ℚ[x]` not containing `x`, and `R → ℚ[x]/Q` is onto
    (`h ≡ x · (x⁻¹ h)`), so `P` is maximal. -/

namespace R_36

open R_36

theorem coe_X : ((R_36X : R_36) : Polynomial ℚ) = X := rfl

/-- `x · h ∈ R` for every `h ∈ ℚ[x]`. -/
theorem X_mul_mem (h : Polynomial ℚ) : X * h ∈ R_36 := ⟨0, by simp⟩

theorem jacobson_bot : (⊥ : Ideal R_36).jacobson = ⊥ := by
  refine le_antisymm (fun f hf => ?_) bot_le
  have hroot : ∀ a : ℚ, a ≠ 0 → (f : Polynomial ℚ).IsRoot a := fun a ha => by
    have hmax : (RingHom.ker (evalHom_36 a)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (evalHom_36_surjective ha)
    have := (Ideal.mem_sInf.mp hf) ⟨bot_le, hmax⟩
    simpa [evalHom_36, RingHom.mem_ker] using this
  have h0 : (f : Polynomial ℚ) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    exact (Set.finite_singleton (0 : ℚ)).infinite_compl.mono fun a ha => hroot a ha
  rw [Ideal.mem_bot]
  exact Subtype.ext h0

/-- The maximal ideal `pℤ + M`. -/
noncomputable def Mp (p : ℕ) : Ideal R_36 :=
  RingHom.ker ((Int.castRingHom (ZMod p)).comp R_36intCoeff)

theorem Mp_isMaximal (p : ℕ) [Fact p.Prime] : (Mp p).IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective ((Int.castRingHom (ZMod p)).comp R_36intCoeff) ?_
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨f, rfl⟩ := R_36intCoeff_surjective n
  exact ⟨f, rfl⟩

theorem Mid_le_Mp (p : ℕ) : Mid ≤ Mp p := fun f hf => by
  rw [Mid, RingHom.mem_ker] at hf
  rw [Mp, RingHom.mem_ker, RingHom.comp_apply, hf, map_zero]

theorem jacobson_Mid : Mid.jacobson = Mid := by
  refine le_antisymm (fun f hf => ?_) Ideal.le_jacobson
  have hdvd : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ R_36intCoeff f := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    have := (Ideal.mem_sInf.mp hf) ⟨Mid_le_Mp p, Mp_isMaximal p⟩
    rw [Mp, RingHom.mem_ker, RingHom.comp_apply, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact this
  rw [Mid, RingHom.mem_ker]
  by_contra hne
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((R_36intCoeff f).natAbs + 1)
  have h := Int.natAbs_dvd_natAbs.mpr (hdvd p hp)
  rw [Int.natAbs_natCast] at h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h
  omega

/-- A prime containing `x` and no nonzero integer is `M = xℚ[x]`. -/
theorem eq_Mid {P : Ideal R_36} (hP : P.IsPrime) (hint : ∀ n : ℤ, n ≠ 0 → (n : R_36) ∉ P)
    (hx : R_36X ∈ P) : P = Mid := by
  refine le_antisymm (fun f hf => ?_) (fun g hg => ?_)
  · rw [Mid, RingHom.mem_ker]
    by_contra hne
    refine hint _ hne ?_
    have hsub : f - ((R_36intCoeff f : ℤ) : R_36) ∈ Mid := by
      rw [Mid, RingHom.mem_ker, map_sub, map_intCast, Int.cast_id, sub_self]
    have hsub' : f - ((R_36intCoeff f : ℤ) : R_36) ∈ P := by
      -- `f - c ∈ M`, and `M ≤ P` as below
      obtain ⟨h, hh⟩ : X ∣ ((f - ((R_36intCoeff f : ℤ) : R_36) : R_36) : Polynomial ℚ) :=
        Polynomial.X_dvd_iff.mpr (mem_Mid.mp hsub)
      have hsq : (f - ((R_36intCoeff f : ℤ) : R_36)) ^ 2 = R_36X * ⟨X * h ^ 2, X_mul_mem _⟩ := by
        apply Subtype.ext
        change ((f - ((R_36intCoeff f : ℤ) : R_36) : R_36) : Polynomial ℚ) ^ 2 = X * (X * h ^ 2)
        rw [hh]; ring
      exact hP.mem_of_pow_mem 2 (hsq ▸ Ideal.mul_mem_right _ _ hx)
    have := P.sub_mem hf hsub'
    rwa [sub_sub_cancel] at this
  · obtain ⟨h, hh⟩ : X ∣ ((g : R_36) : Polynomial ℚ) := Polynomial.X_dvd_iff.mpr (mem_Mid.mp hg)
    have hsq : g ^ 2 = R_36X * ⟨X * h ^ 2, X_mul_mem _⟩ := by
      apply Subtype.ext
      change ((g : R_36) : Polynomial ℚ) ^ 2 = X * (X * h ^ 2)
      rw [hh]; ring
    exact hP.mem_of_pow_mem 2 (hsq ▸ Ideal.mul_mem_right _ _ hx)

/-- A nonzero prime containing neither `x` nor a nonzero integer is maximal. -/
theorem isMaximal_of_notMem {P : Ideal R_36} (hP : P.IsPrime)
    (hint : ∀ n : ℤ, n ≠ 0 → (n : R_36) ∉ P) (hx : R_36X ∉ P) (hb : P ≠ ⊥) : P.IsMaximal := by
  have hd := disjoint_S36 hint
  set Q := P.map (algebraMap R_36 (Polynomial ℚ)) with hQ
  have hQp : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S36 _ P hP hd
  have hcomap : Q.comap (algebraMap R_36 (Polynomial ℚ)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint S36 _ hP hd
  have hQb : Q ≠ ⊥ := by
    intro h
    apply hb
    rw [← hcomap, h, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective
  have hQm : Q.IsMaximal := IsPrime.to_maximal_ideal hQb
  have hXQ : (X : Polynomial ℚ) ∉ Q := fun h => hx (by
    rw [← hcomap, Ideal.mem_comap]; exact h)
  let := Ideal.Quotient.field Q
  let φ : R_36 →+* Polynomial ℚ ⧸ Q := (Ideal.Quotient.mk Q).comp (algebraMap R_36 _)
  have hXu : Ideal.Quotient.mk Q X ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk Q X)⁻¹
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨⟨X * (u * h), X_mul_mem _⟩, ?_⟩
    change Ideal.Quotient.mk Q (X * (u * h)) = Ideal.Quotient.mk Q h
    rw [map_mul, map_mul, hu, ← mul_assoc, mul_inv_cancel₀ hXu, one_mul]
  have hker : RingHom.ker φ = P := by
    rw [← hcomap, ← RingHom.comap_ker, Ideal.mk_ker]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

end R_36

theorem isJacobsonRing_R_36 : IsJacobsonRing R_36 := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP => ?_
  by_cases hint : ∃ n : ℤ, n ≠ 0 ∧ (n : R_36) ∈ P
  · obtain ⟨n, hn, hmem⟩ := hint
    have := R_36.isMaximal_of_intCast_mem hP hn hmem
    exact Ideal.jacobson_eq_self_of_isMaximal
  push Not at hint
  by_cases hx : R_36X ∈ P
  · rw [R_36.eq_Mid hP hint hx]
    exact R_36.jacobson_Mid
  by_cases hb : P = ⊥
  · rw [hb]
    exact R_36.jacobson_bot
  have := R_36.isMaximal_of_notMem hP hint hx hb
  exact Ideal.jacobson_eq_self_of_isMaximal

/-- **`RING_000036` is a Jacobson ring** (`PROP_000125`). -/
@[dart_ring_property]
theorem P_125_R_36 : P_125 R_36 := ⟨inferInstance, isJacobsonRing_R_36⟩

end DartLean
