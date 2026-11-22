module

public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# `RING_000033` (the algebraic integers) is not an `h`-local domain

`2` lies in infinitely many maximal ideals of `𝔸 ∩ 𝒪 = R_33`, so the finite-character clause of
`h`-locality fails.  DaRT's reason (and the standard proof) is that `2` splits completely in
`ℚ(√d₁, …, √dₙ)` for primes `dᵢ ≡ 1 (mod 8)`.  The formal proof below needs no Galois theory:

* for a prime `d ≡ 1 (mod 8)`, `e_d = (1 + √d)/2` is an algebraic integer with
  `e_d (1 − e_d) ∈ 2·R_33`, so modulo each maximal ideal over `2` it is `0` or `1`;
* if only finitely many maximal ideals contained `2`, two distinct such primes `d ≠ d'` (Dirichlet
  for `1 mod 8`, `Nat.infinite_setOfPred_prime_modEq_one`) would have the same pattern, so
  `u = e_d − e_{d'}` lies in every prime over `2`, i.e. `u ∈ √(2)`;
* `u² = 2(k + k') + 1 − e_{dd'}`, so `f = 1 − e_{dd'} ∈ √(2)`; since `f² ≡ f (mod 2)`, in fact
  `f ∈ (2)`, i.e. `(1 − √(dd'))/4` is an algebraic integer;
* but its minimal polynomial over `ℚ` is `X² − X/2 + (1 − dd')/16` (`√(dd')` is irrational), which
  does not have integer coefficients.
-/

namespace DartLean

namespace R_33

open Polynomial

/-- `√d` as a complex number. -/
noncomputable def sqrtC (d : ℕ) : ℂ := ((Real.sqrt d : ℝ) : ℂ)

theorem sq_mul_self (d : ℕ) : sqrtC d * sqrtC d = d := by
  simp only [sqrtC]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

theorem sq_mul (d d' : ℕ) : sqrtC (d * d') = sqrtC d * sqrtC d' := by
  simp only [sqrtC]
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

/-- `(1 + √d)/2`. -/
noncomputable def eC (d : ℕ) : ℂ := (1 + sqrtC d) / 2

theorem eC_mul_self_sub {d : ℕ} (h : d % 8 = 1) : eC d * eC d - eC d = 2 * ((d / 8 : ℕ) : ℂ) := by
  have hd : (d : ℂ) = 8 * ((d / 8 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (by omega : d = 8 * (d / 8) + 1)
  have h1 := sq_mul_self d
  simp only [eC]
  linear_combination h1 / 4 + hd / 4

theorem eC_isIntegral {d : ℕ} (h : d % 8 = 1) : IsIntegral ℤ (eC d) := by
  have key := eC_mul_self_sub h
  generalize d / 8 = k at key
  refine ⟨X ^ 2 - X - C (2 * (k : ℤ)), by monicity!, ?_⟩
  rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  simp only [map_mul, map_ofNat, map_natCast]
  linear_combination key

/-- `e_d = (1 + √d)/2 ∈ R_33` (for `d ≡ 1 mod 8`; junk `0` otherwise). -/
noncomputable def E (d : ℕ) : R_33 := if h : d % 8 = 1 then ⟨eC d, eC_isIntegral h⟩ else 0

theorem coe_E {d : ℕ} (h : d % 8 = 1) : ((E d : R_33) : ℂ) = eC d := by
  simp [E, h]

theorem not_isSquare_mul {d d' : ℕ} (hd : d.Prime) (hd' : d'.Prime) (hne : d ≠ d') :
    ¬ IsSquare (d * d') := by
  rintro ⟨r, hr⟩
  have h1 : d ∣ r * r := hr ▸ dvd_mul_right d d'
  obtain ⟨t, rfl⟩ : d ∣ r := ((Nat.Prime.dvd_mul hd).mp h1).elim id id
  have h2 : d' = d * (t * t) := by
    have : d * d' = d * (d * (t * t)) := by rw [hr]; ring
    exact Nat.eq_of_mul_eq_mul_left hd.pos this
  exact hne ((Nat.prime_dvd_prime_iff_eq hd hd').mp ⟨t * t, h2⟩)

/-- **`(1 − √D)/4` is not an algebraic integer** when `D` is not a square: its minimal polynomial
over `ℚ` is `X² − X/2 + (1 − D)/16`. -/
theorem not_isIntegral_quarter {D : ℕ} (hD : ¬ IsSquare D) : ¬ IsIntegral ℤ ((1 - sqrtC D) / 4) := by
  intro hint
  set x : ℂ := (1 - sqrtC D) / 4 with hx
  have hQ : IsIntegral ℚ x := hint.tower_top
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  set p : ℚ[X] := X ^ 2 - C (1 / 2 : ℚ) * X + C ((1 - (D : ℚ)) / 16) with hp
  have hpm : p.Monic := by rw [hp]; monicity!
  have hpdeg : p.natDegree = 2 := by rw [hp]; compute_degree!
  have hpx : aeval x p = 0 := by
    rw [hp]
    simp only [map_add, map_sub, map_mul, aeval_X_pow, aeval_X, aeval_C, eq_ratCast]
    have h1 := sq_mul_self D
    rw [hx]
    push_cast
    linear_combination h1 / 16
  have hdvd : minpoly ℚ x ∣ p := minpoly.dvd ℚ x hpx
  have h2 : 2 ≤ (minpoly ℚ x).natDegree := by
    refine (minpoly.two_le_natDegree_iff hQ).mpr ?_
    rintro ⟨q, hq⟩
    refine (irrational_sqrt_natCast_iff.mpr hD) ⟨1 - 4 * q, ?_⟩
    apply Complex.ofReal_injective
    have hq' : (q : ℂ) = (1 - sqrtC D) / 4 := by rw [← hx, ← hq, eq_ratCast]
    simp only [sqrtC] at hq'
    push_cast
    linear_combination -4 * hq'
  have heq : p = minpoly ℚ x :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hQ) hpm hdvd (by omega)
  have hc := congrArg (fun r : ℚ[X] => r.coeff 1) hmin
  simp only [← heq, coeff_map] at hc
  have hp1 : p.coeff 1 = -(1 / 2) := by
    rw [hp]
    simp [coeff_C]
  rw [hp1] at hc
  have h3 : (2 * (minpoly ℤ x).coeff 1 : ℚ) = -1 := by
    rw [show (algebraMap ℤ ℚ) ((minpoly ℤ x).coeff 1) = ((minpoly ℤ x).coeff 1 : ℚ) from rfl] at hc
    linarith
  have h4 : (2 * (minpoly ℤ x).coeff 1 : ℤ) = -1 := by exact_mod_cast h3
  omega

end R_33

open R_33 in
/-- `RING_000033 × PROP_000166`: **the ring of all algebraic integers is not an `h`-local
domain** — `2` lies in infinitely many maximal ideals.  See the module docstring. -/
@[dart_ring_property]
theorem not_P_166_R_33 : ¬ P_166 R_33 := by
  rintro ⟨_, _, hhl⟩
  set I : Ideal R_33 := Ideal.span {(2 : R_33)} with hIdef
  have h2 : (2 : R_33) ≠ 0 := by
    intro h
    have : ((2 : R_33) : ℂ) = 0 := by rw [h]; rfl
    norm_num at this
  have hI0 : I ≠ ⊥ := by rwa [hIdef, Ne, Ideal.span_singleton_eq_bot]
  have c2 : ((2 : R_33) : ℂ) = 2 := map_ofNat (Subalgebra.val R_33) 2
  have hfin := hhl.finite_maximal I hI0
  have hD : {d : ℕ | d.Prime ∧ d ≡ 1 [MOD 8]}.Infinite :=
    Nat.infinite_setOfPred_prime_modEq_one (by norm_num)
  let φ : ℕ → Set (Ideal R_33) := fun d => {m | (m.IsMaximal ∧ I ≤ m) ∧ E d ∈ m}
  have hmaps : Set.MapsTo φ {d : ℕ | d.Prime ∧ d ≡ 1 [MOD 8]}
      (𝒫 {m : Ideal R_33 | m.IsMaximal ∧ I ≤ m}) := fun _ _ _ hm => hm.1
  obtain ⟨d, hd, d', hd', hne, hφ⟩ := hD.exists_ne_map_eq_of_mapsTo hmaps hfin.powerset
  have hd8 : d % 8 = 1 := hd.2
  have hd'8 : d' % 8 = 1 := hd'.2
  -- `e (1 - e) ∈ (2)`
  have hEI : ∀ c : ℕ, c % 8 = 1 → E c * (1 - E c) ∈ I := by
    intro c hc
    rw [hIdef, Ideal.mem_span_singleton]
    refine ⟨-((c / 8 : ℕ) : R_33), Subtype.ext ?_⟩
    push_cast
    rw [coe_E hc, c2]
    linear_combination -(eC_mul_self_sub hc)
  -- `u = e_d - e_{d'}` lies in every prime over `2`
  set u := E d - E d' with hudef
  have hu : u ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hIP, hP⟩
    have hP0 : P ≠ ⊥ := fun h => hI0 (le_bot_iff.mp (h ▸ hIP))
    have hPm : Ideal.IsMaximal P := Ideal.IsPrime.isMaximal hP hP0
    have hiff : E d ∈ P ↔ E d' ∈ P := by
      have h := congrArg (fun s : Set (Ideal R_33) => P ∈ s) hφ
      simp only [φ, Set.mem_ofPred_eq, eq_iff_iff] at h
      exact ⟨fun h1 => (h.mp ⟨⟨hPm, hIP⟩, h1⟩).2, fun h1 => (h.mpr ⟨⟨hPm, hIP⟩, h1⟩).2⟩
    rcases hP.mem_or_mem (hIP (hEI d hd8)) with h1 | h1
    · exact P.sub_mem h1 (hiff.mp h1)
    · rcases hP.mem_or_mem (hIP (hEI d' hd'8)) with h3 | h3
      · exact P.sub_mem (hiff.mpr h3) h3
      · have : u = (1 - E d') - (1 - E d) := by ring
        rw [this]
        exact P.sub_mem h3 h1
  -- `u² = 2(k + k') + 1 - e_{dd'}`
  have hD8 : (d * d') % 8 = 1 := by rw [Nat.mul_mod, hd8, hd'8]
  have hu2 : u * u = 2 * ((d / 8 + d' / 8 : ℕ) : R_33) + (1 - E (d * d')) := by
    rw [hudef]
    apply Subtype.ext
    push_cast
    rw [coe_E hd8, coe_E hd'8, coe_E hD8, c2]
    simp only [eC]
    rw [sq_mul]
    have e1 : (d : ℂ) = 8 * ((d / 8 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : d = 8 * (d / 8) + 1)
    have e2 : (d' : ℂ) = 8 * ((d' / 8 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : d' = 8 * (d' / 8) + 1)
    linear_combination (sq_mul_self d) / 4 + (sq_mul_self d') / 4 + e1 / 4 + e2 / 4
  -- `f = 1 - e_{dd'} ∈ √(2)`, hence `f ∈ (2)`
  set f := 1 - E (d * d') with hfdef
  have hf : f ∈ I.radical := by
    have : f = u * u - 2 * ((d / 8 + d' / 8 : ℕ) : R_33) := by rw [hu2]; ring
    rw [this]
    refine I.radical.sub_mem (I.radical.mul_mem_left _ hu) (Ideal.le_radical ?_)
    exact I.mul_mem_right _ (Ideal.mem_span_singleton_self 2)
  have hff : f * f - f ∈ I := by
    have : f * f - f = -(E (d * d') * (1 - E (d * d'))) := by ring
    rw [this]
    exact I.neg_mem (hEI _ hD8)
  obtain ⟨N, hN⟩ := hf
  have hpow : ∀ n : ℕ, f ^ (n + 1) - f ∈ I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : f ^ (n + 1 + 1) - f = f * (f ^ (n + 1) - f) + (f * f - f) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ ih) hff
  have hfI : f ∈ I := by
    have h1 : f ^ (N + 1) ∈ I := by rw [pow_succ]; exact I.mul_mem_right _ hN
    have := I.sub_mem h1 (hpow N)
    rwa [sub_sub_cancel] at this
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hfI
  have hgC : (g : ℂ) = (1 - sqrtC (d * d')) / 4 := by
    have := congrArg (fun r : R_33 => (r : ℂ)) hg
    rw [hfdef] at this
    push_cast at this
    rw [coe_E hD8, c2] at this
    simp only [eC] at this
    linear_combination this / 2
  have hgint : IsIntegral ℤ (g : ℂ) := g.property
  rw [hgC] at hgint
  exact not_isIntegral_quarter (not_isSquare_mul hd.1 hd'.1 hne) hgint

end DartLean
