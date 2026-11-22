module

public import DartLean.Slop.Rings.R_193.Subsets
public import DartLean.RingProperties.P_125.Def
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.Int.Basic
public import DartLean.Slop.Rings.R_193.IntValuedPolyPadic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Tactic.ENatToNat

@[expose] public section

/-!
# `RING_000193 = Int(ℤ)` is a Jacobson ring

Every prime `P` of `D = Int(ℤ)` is an intersection of maximal ideals:

* if `P` contains a nonzero integer it is maximal (`R_193.R_193_isMaximal_of_intCast_mem`);
* `P = 0` is the Jacobson radical (`R_193_jacobson_eq`);
* otherwise `P = Q ℚ[X] ∩ D` for an irreducible `Q`, and for `f ∉ P` we find a maximal
  `𝔐_{p,α} = {g : g(α) ∈ pℤ_p}` above `P` avoiding `f`.  Write `cQ = q ∈ ℤ[X]`.  By **Schur's
  theorem** (`exists_prime_dvd_eval`, proved here: the values `q(Nc₀m)` have prime factors prime
  to `N`) `q` has a root mod `p` for a prime `p` avoiding a given finite set of denominators; as
  `Q` is separable the root is simple and **Hensel** lifts it to `α ∈ ℤ_p`.  Then every `g ∈ P`
  (a multiple of `Q`) vanishes at `α`, while `aQ + bf = 1` gives `b(α)f(α) = 1` with `b(α)`
  `p`-integral, so `f(α)` is a unit.

Reference: P.-J. Cahen, J.-L. Chabert, *Integer-Valued Polynomials*, AMS Math. Surveys and
Monographs 48 (1997), Ch. V (the prime spectrum of `Int(ℤ)`).
-/

open Polynomial

namespace DartLean

namespace R_193

open R_193 R_193

/-- **Schur's theorem** (with an avoided finite set): a nonconstant integer polynomial has, for
every `N ≠ 0`, a root modulo some prime not dividing `N`. -/
theorem exists_prime_dvd_eval (q : ℤ[X]) (hq : 0 < q.natDegree) {N : ℤ} (hN : N ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ N ∧ ∃ n : ℤ, (p : ℤ) ∣ q.eval n := by
  by_cases hc0 : q.eval 0 = 0
  · obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N.natAbs + 1)
    refine ⟨p, hp, fun h => ?_, 0, by rw [hc0]; exact dvd_zero _⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast] at h1
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h1
    omega
  set c0 := q.eval 0 with hc0def
  set K := N * c0 with hKdef
  have hK : K ≠ 0 := mul_ne_zero hN hc0
  have hex : ∃ m : ℤ, q.eval (K * m) ≠ c0 ∧ q.eval (K * m) ≠ -c0 := by
    by_contra hcon
    push Not at hcon
    set R : ℤ[X] := (q.comp (C K * X) - C c0) * (q.comp (C K * X) + C c0) with hR
    have hR0 : R = 0 := by
      refine Polynomial.funext fun m => ?_
      rw [hR, eval_mul, eval_sub, eval_add, eval_comp, eval_mul, eval_C, eval_X, eval_C, eval_zero]
      by_cases h1 : q.eval (K * m) = c0
      · rw [h1, sub_self, zero_mul]
      · rw [hcon m h1, neg_add_cancel, mul_zero]
    have hdeg : (q.comp (C K * X)).natDegree = q.natDegree := by
      rw [natDegree_comp, natDegree_C_mul_X K hK, mul_one]
    rcases mul_eq_zero.mp hR0 with h | h
    · have := congrArg natDegree (sub_eq_zero.mp h)
      rw [hdeg, natDegree_C] at this
      omega
    · have := congrArg natDegree (eq_neg_of_add_eq_zero_left h)
      rw [hdeg, ← C_neg, natDegree_C] at this
      omega
  obtain ⟨m, hm1, hm2⟩ := hex
  have hdvd : K * m ∣ q.eval (K * m) - c0 := by
    simpa using Polynomial.sub_dvd_eval_sub (K * m) 0 q
  obtain ⟨t, ht⟩ := hdvd
  set y := 1 + N * m * t with hy
  have hqy : q.eval (K * m) = c0 * y := by
    rw [hy, hKdef] at *
    linear_combination ht
  have hy1 : y.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.mp h with h' | h'
    · exact hm1 (by rw [hqy, h']; push_cast; ring)
    · exact hm2 (by rw [hqy, h']; push_cast; ring)
  obtain ⟨π, hπ, hπy⟩ := Int.exists_prime_and_dvd hy1
  refine ⟨π.natAbs, Int.prime_iff_natAbs_prime.mp hπ, fun hdiv => ?_, K * m, ?_⟩
  · have hπN : π ∣ N := Int.natAbs_dvd.mp hdiv
    have h1 : π ∣ 1 := by
      have := dvd_sub hπy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hπN m) t)
      simpa [hy] using this
    exact hπ.not_isUnit (isUnit_of_dvd_one h1)
  · rw [hqy]
    exact Int.natAbs_dvd.mpr (dvd_mul_of_dvd_right hπy c0)

/-- Clearing denominators of a rational polynomial. -/
theorem exists_int_poly (g : ℚ[X]) :
    ∃ (b : ℤ) (G : ℤ[X]), b ≠ 0 ∧ G.map (Int.castRingHom ℚ) = C (b : ℚ) * g := by
  obtain ⟨b, hb, hspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors ℤ) g,
    nonZeroDivisors.ne_zero hb, ?_⟩
  have h1 : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
  rw [← h1, hspec, zsmul_eq_mul, C_eq_intCast]

variable {p : ℕ} [hp : Fact p.Prime]

/-- Evaluation of a rational polynomial at a `p`-adic integer, in `ℚ_p`. -/
noncomputable def ev (α : ℤ_[p]) : ℚ[X] →+* ℚ_[p] :=
  Polynomial.eval₂RingHom (Rat.castHom ℚ_[p]) (α : ℚ_[p])

theorem ev_apply (α : ℤ_[p]) (g : ℚ[X]) : ev α g = eval₂ (Rat.castHom ℚ_[p]) (α : ℚ_[p]) g := rfl

theorem evalQp_eq_ev (f : R_193) (α : ℤ_[p]) : evalQp f α = ev α (f : ℚ[X]) := by
  rw [evalQp, eval_map, ev_apply]

theorem ev_map_int (α : ℤ_[p]) (G : ℤ[X]) :
    ev α (G.map (Int.castRingHom ℚ)) = ((aeval α G : ℤ_[p]) : ℚ_[p]) := by
  rw [ev_apply, eval₂_map]
  have h1 : (Rat.castHom ℚ_[p]).comp (Int.castRingHom ℚ) = Int.castRingHom ℚ_[p] :=
    RingHom.ext_int _ _
  rw [h1]
  have h3 := Polynomial.aeval_algebraMap_apply ℚ_[p] α G
  change _ = algebraMap ℤ_[p] ℚ_[p] (aeval α G)
  rw [← h3, aeval_def]
  have h4 : algebraMap ℤ ℚ_[p] = Int.castRingHom ℚ_[p] := RingHom.ext_int _ _
  rw [h4]
  rfl

theorem ev_C (α : ℤ_[p]) (r : ℚ) : ev α (C r) = (r : ℚ_[p]) := by
  rw [ev_apply, eval₂_C]; rfl

/-- **The maximal ideal avoiding `f`.** -/
theorem exists_maximal {P : Ideal R_193} [hP : P.IsPrime]
    (hc : ∀ n : ℤ, n ≠ 0 → ((n : ℤ) : R_193) ∉ P) (hP0 : P ≠ ⊥) {f : R_193} (hf : f ∉ P) :
    ∃ M : Ideal R_193, M.IsMaximal ∧ P ≤ M ∧ f ∉ M := by
  classical
  set E := R_193_extend P with hEdef
  have hEp : E.IsPrime := R_193_extend_isPrime hc
  have hE0 : E ≠ ⊥ := by
    obtain ⟨g, hgP, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    intro h
    have : (g : ℚ[X]) ∈ E := (coe_mem_R_193_extend_iff hc g).mpr hgP
    rw [h, Ideal.mem_bot] at this
    exact hg0 (Subtype.ext this)
  set Q := Submodule.IsPrincipal.generator E with hQdef
  have hQprime : Prime Q := Submodule.IsPrincipal.prime_generator_of_isPrime E hE0
  have hQirr : Irreducible Q := hQprime.irreducible
  have hmemE : ∀ g : ℚ[X], g ∈ E ↔ Q ∣ g := fun g => Submodule.IsPrincipal.mem_iff_generator_dvd E
  have hfE : ¬ Q ∣ (f : ℚ[X]) := fun h => hf ((coe_mem_R_193_extend_iff hc f).mp ((hmemE _).mpr h))
  -- `aQ + bf = 1`
  obtain ⟨a2, b2, hab2⟩ := (hQirr.coprime_iff_not_dvd).mpr hfE
  -- `Q` is separable: `a₁Q + b₁Q' = 1`
  obtain ⟨a1, b1, hab1⟩ := hQirr.separable
  -- integer forms
  obtain ⟨c, q, hc0, hq⟩ := exists_int_poly Q
  obtain ⟨e1, A1, he1, hA1⟩ := exists_int_poly a1
  obtain ⟨e1', B1, he1', hB1⟩ := exists_int_poly b1
  obtain ⟨e2, B2, he2, hB2⟩ := exists_int_poly b2
  have hQdeg : 0 < Q.natDegree := hQirr.natDegree_pos
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hqdeg : 0 < q.natDegree := by
    have h1 : (q.map (Int.castRingHom ℚ)).natDegree = q.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) q
    rw [← h1, hq, natDegree_C_mul hcQ]
    exact hQdeg
  -- the integer Bézout identity `e₁' A₁ q + e₁ B₁ q' = e₁ e₁' c`
  have hI : C e1' * A1 * q + C e1 * B1 * derivative q = C (e1 * e1' * c) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map, hq,
      hA1, hB1, derivative_mul, derivative_C, zero_mul, zero_add]
    simp only [eq_intCast, Int.cast_mul, C_mul]
    linear_combination (C (e1 : ℚ) * C (e1' : ℚ) * C (c : ℚ)) * hab1
  set N : ℤ := e1 * e1' * c * e2 with hNdef
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero he1 he1') hc0) he2
  obtain ⟨p, hpp, hpN, n, hpn⟩ := exists_prime_dvd_eval q hqdeg hN
  have : Fact p.Prime := ⟨hpp⟩
  -- the root mod `p` is simple
  have hpd : ¬ (p : ℤ) ∣ (derivative q).eval n := by
    intro h
    have hev := congrArg (eval n) hI
    simp only [eval_add, eval_mul, eval_C] at hev
    have h1 : (p : ℤ) ∣ e1 * e1' * c := by
      rw [← hev]
      exact dvd_add (dvd_mul_of_dvd_right hpn _) (dvd_mul_of_dvd_right h _)
    exact hpN (dvd_mul_of_dvd_left h1 _)
  have hint : ∀ (G : ℤ[X]) (z : ℤ), aeval (z : ℤ_[p]) G = ((G.eval z : ℤ) : ℤ_[p]) := by
    intro G z
    rw [← eq_intCast (algebraMap ℤ ℤ_[p]) z, aeval_algebraMap_apply_eq_algebraMap_eval,
      eq_intCast]
  have hnorm1 : ‖aeval (n : ℤ_[p]) q‖ < 1 := by
    rw [hint]; exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hpn
  have hnormd : ‖aeval (n : ℤ_[p]) (derivative q)‖ = 1 := by
    rw [hint]
    exact le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp fun h => hpd ((PadicInt.norm_int_lt_one_iff_dvd _).mp h))
  have hnorm : ‖aeval (n : ℤ_[p]) q‖ < ‖aeval (n : ℤ_[p]) (derivative q)‖ ^ 2 := by
    rw [hnormd, one_pow]; exact hnorm1
  obtain ⟨α, hα, -⟩ := hensels_lemma hnorm
  -- `Q(α) = 0`
  have hevQ : ev α Q = 0 := by
    have h1 : ev α (q.map (Int.castRingHom ℚ)) = 0 := by rw [ev_map_int, hα]; rfl
    rw [hq, map_mul, ev_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hcQ)
  refine ⟨maxIdealAt (p := p) α, maxIdealAt_isMaximal α, fun g hg => ?_, fun hfM => ?_⟩
  · obtain ⟨r, hr⟩ := (hmemE _).mp ((coe_mem_R_193_extend_iff hc g).mpr hg)
    have h0 : evalPadic α g = 0 := by
      apply PadicInt.ext
      rw [coe_evalPadic, evalQp_eq_ev, hr, map_mul, hevQ, zero_mul]
      rfl
    rw [mem_maxIdealAt_iff, h0]
    exact dvd_zero _
  · refine (notMem_maxIdealAt_iff_isUnit.mpr ?_) hfM
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, coe_evalPadic, evalQp_eq_ev]
    have hbf : ev α b2 * ev α f = 1 := by
      have := congrArg (ev α) hab2
      rw [map_add, map_mul, map_mul, hevQ, mul_zero, zero_add, map_one] at this
      exact this
    have he2n : ‖((e2 : ℤ) : ℚ_[p])‖ = 1 := by
      have h1 : ¬ (p : ℤ) ∣ e2 := fun h => hpN (dvd_mul_of_dvd_right h _)
      have h2 : ‖((e2 : ℤ) : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
        (not_lt.mp fun h => h1 ((PadicInt.norm_int_lt_one_iff_dvd _).mp h))
      rw [PadicInt.norm_def] at h2
      simpa using h2
    have hb2 : ‖ev α b2‖ ≤ 1 := by
      have h1 : ev α (B2.map (Int.castRingHom ℚ)) = (e2 : ℚ_[p]) * ev α b2 := by
        rw [hB2, map_mul, ev_C]; push_cast; rfl
      rw [ev_map_int] at h1
      have h2 : ‖((e2 : ℤ) : ℚ_[p]) * ev α b2‖ ≤ 1 := by
        rw [← h1, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
      rwa [norm_mul, he2n, one_mul] at h2
    have hf1 : ‖ev α (f : ℚ[X])‖ ≤ 1 := by
      rw [← evalQp_eq_ev]; exact norm_evalQp_le_one f α
    have hprod : ‖ev α b2‖ * ‖ev α (f : ℚ[X])‖ = 1 := by rw [← norm_mul, hbf, norm_one]
    have hnn1 : 0 ≤ ‖ev α b2‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖ev α (f : ℚ[X])‖ := norm_nonneg _
    nlinarith

end R_193

/-- **`Int(ℤ)` is a Jacobson ring.** -/
theorem R_193_isJacobsonRing : IsJacobsonRing R_193 := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  refine le_antisymm ?_ Ideal.le_jacobson
  by_cases hmax : P.IsMaximal
  · rw [Ideal.jacobson_eq_self_of_isMaximal]
  by_cases hP0 : P = ⊥
  · rw [hP0, Ideal.jacobson_bot, R_193_jacobson_eq]
  have hc : ∀ n : ℤ, n ≠ 0 → ((n : ℤ) : R_193) ∉ P := fun n hn =>
    R_193.R_193_noConst_of_not_isMaximal hmax hn
  intro f hfJ
  by_contra hf
  obtain ⟨M, hM, hPM, hfM⟩ := R_193.exists_maximal hc hP0 hf
  exact hfM ((sInf_le ⟨hPM, hM⟩ : Ideal.jacobson P ≤ M) hfJ)

/-- `RING_000193 × PROP_000125`: **`Int(ℤ)` is a Jacobson ring** (Cahen–Chabert, Ch. V): every
prime is an intersection of maximal ideals.  The primes over a nonzero integer are maximal, `0` is
the Jacobson radical, and a prime `P = Qℚ[X] ∩ Int(ℤ)` is the intersection of the maximal ideals
`𝔐_{p,α}` with `α ∈ ℤ_p` a root of `Q` (Schur's theorem + Hensel), see
`R_193.exists_maximal`. -/
@[dart_ring_property]
theorem P_125_R_193 : P_125 R_193 := ⟨⟨⟨mul_comm⟩⟩, R_193_isJacobsonRing⟩

end DartLean
