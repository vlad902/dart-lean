module

public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_8.Def

@[expose] public section

universe u

namespace DartLean

open scoped Pointwise

/-! # `T_101810` — fully prime NI left Bézout rings are domains

For an NI ring, let `N` be the ideal of nilpotents. The quotient by `N` is reduced. Full
primality makes that quotient prime, hence a domain, so `N` is completely prime. NI also puts
`N` in the Jacobson radical. The left Bézout comparison argument then puts every nilpotent in
the prime radical (the comparison dichotomy is the opposite-ring form of Mazurek–Törner,
*Comparizer Ideals of Rings*, Lemma 1.6). Full primality makes `0` prime, so the prime radical
vanishes and `N = 0`. Therefore `R` is a domain.

The left Bézout assumption is used in the comparison step. The right-handed version follows by
passing to the opposite ring.
-/

variable {R : Type u} [Ring R]

private def nilTwoSidedIdeal (hNI : P_33 R) : TwoSidedIdeal R :=
  (NITwoPrimal.nilIdeal hNI).toTwoSided

private theorem isDomain_of_P_9_of_isReduced (A : Type u) [Ring A] [Nontrivial A]
    (hprime : P_9 A) (hred : IsReduced A) : IsDomain A := by
  have hbot : (⊥ : Ideal A).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have h1 : (1 : A) ∈ (⊥ : Ideal A) := by rw [h]; exact Submodule.mem_top
      simp at h1
    · intro a b hab
      have hab0 : a * b = 0 := by simpa using hab
      rcases hprime a b (fun r =>
        @DistributiveNoetherianDuo.mul_mul_eq_zero A _ hred a b hab0 r) with ha | hb
      · exact Or.inl (by simpa using ha)
      · exact Or.inr (by simpa using hb)
  exact @IsDomain.of_bot_isPrime A ‹Ring A› hbot

private theorem nilIdeal_quotient_isReduced (hNI : P_33 R) :
    IsReduced (R ⧸ (nilTwoSidedIdeal hNI).asIdeal) := by
  constructor
  rintro ⟨x⟩ hx
  obtain ⟨n, hn⟩ := hx
  change (Ideal.Quotient.mk (nilTwoSidedIdeal hNI).asIdeal x) ^ n = 0 at hn
  have hxn : (Ideal.Quotient.mk (nilTwoSidedIdeal hNI).asIdeal) (x ^ n) = 0 := by
    simpa only [map_pow] using hn
  have hmem : x ^ n ∈ (nilTwoSidedIdeal hNI).asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp hxn
  have hnil : IsNilpotent (x ^ n) := by
    simpa [nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using hmem
  have hnilx : IsNilpotent x := hnil.of_pow
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa [nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using hnilx

private theorem nilTwoSidedIdeal_proper [Nontrivial R] (hNI : P_33 R) :
    nilTwoSidedIdeal hNI ≠ ⊤ := by
  intro htop
  have h1 : (1 : R) ∈ nilTwoSidedIdeal hNI := by
    rw [htop]
    exact TwoSidedIdeal.mem_top _
  have hn : IsNilpotent (1 : R) := by
    simpa [nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using h1
  obtain ⟨n, hn⟩ := hn
  have heq : (1 : R) = 0 := by rw [one_pow] at hn; exact hn
  exact (one_ne_zero : (1 : R) ≠ 0) heq

private theorem nilTwoSidedIdeal_quotient_isDomain [Nontrivial R] (h17 : P_17 R)
    (hNI : P_33 R) : IsDomain (R ⧸ (nilTwoSidedIdeal hNI).asIdeal) := by
  let N := nilTwoSidedIdeal hNI
  have hprime : P_9 (R ⧸ N.asIdeal) := h17 N (nilTwoSidedIdeal_proper hNI)
  have hQnontrivial : Nontrivial (R ⧸ N.asIdeal) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : R) ∈ N.asIdeal := by rw [htop]; exact Submodule.mem_top
    have hnil : IsNilpotent (1 : R) := by
      simpa [N, nilTwoSidedIdeal, NITwoPrimal.nilIdeal, TwoSidedIdeal.mem_asIdeal] using h1
    obtain ⟨n, hn⟩ := hnil
    have heq : (1 : R) = 0 := by rw [one_pow] at hn; exact hn
    exact (one_ne_zero : (1 : R) ≠ 0) heq
  exact @isDomain_of_P_9_of_isReduced (R ⧸ N.asIdeal) _ hQnontrivial hprime
    (nilIdeal_quotient_isReduced hNI)

private theorem nilTwoSidedIdeal_isCompletelyPrime [Nontrivial R] (h17 : P_17 R)
    (hNI : P_33 R) : (nilTwoSidedIdeal hNI).asIdeal.IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp (nilTwoSidedIdeal_quotient_isDomain h17 hNI)

private theorem nilTwoSidedIdeal_le_jacobson (hNI : P_33 R) :
    (nilTwoSidedIdeal hNI).asIdeal ≤ Ring.jacobson R :=
  CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := (nilTwoSidedIdeal hNI).asIdeal)
    (fun x hx => by simpa [nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using hx)

private theorem leftBezout_pair_data (hBez : IsBezout R) (a b : R) :
    ∃ c u v x y : R, a = u * c ∧ b = v * c ∧ c = x * a + y * b := by
  let I : Ideal R := Ideal.span ({a, b} : Set R)
  have hfg : I.FG := Submodule.fg_span (Set.toFinite _)
  have hprincipal := @IsBezout.isPrincipal_of_FG R _ hBez I hfg
  let c : R := Submodule.IsPrincipal.generator I
  have hc : Ideal.span {c} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hcmem : c ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hcmem
  have ha : a ∈ Ideal.span {c} := by
    rw [hc]
    exact Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span {c} := by
    rw [hc]
    exact Ideal.subset_span (by simp)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hb
  exact ⟨c, u, v, x, y, hu.symm, hv.symm, hxy.symm⟩

private theorem eq_zero_of_eq_smul_mul_of_isNilpotent {a s t : R}
    (ht : IsNilpotent t) (h : a = s * a * t) : a = 0 := by
  obtain ⟨n, hn⟩ := ht
  have hpow : ∀ k : ℕ, a = s ^ k * a * t ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a = s ^ k * a * t ^ k := ih
        _ = s ^ k * (s * a * t) * t ^ k := by
          exact congrArg (fun z => s ^ k * z * t ^ k) h
        _ = (s ^ k * s) * a * (t * t ^ k) := by noncomm_ring
        _ = s ^ (k + 1) * a * t ^ (k + 1) := by rw [pow_succ, pow_succ']
  rw [hpow n, hn]
  simp

private theorem generator_mul_b_of_left_coefficient_mem (P : TwoSidedIdeal R)
    (hPJ : P.asIdeal ≤ Ring.jacobson R) {a b c u v x y : R}
    (hu : a = u * c) (hv : b = v * c) (hc : c = x * a + y * b)
    (huP : u ∈ P) : ∃ s : R, c = s * b := by
  have hxu : x * u ∈ P := P.mul_mem_left x u huP
  have hJ : x * u ∈ Ring.jacobson R := hPJ (TwoSidedIdeal.mem_asIdeal.mpr hxu)
  have hunit : IsUnit (1 - x * u) := by
    simpa [sub_eq_add_neg, mul_assoc] using
      (DartLean.mem_jacobson_iff_isUnit.mp hJ) (-1) 1
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  have hrel : (1 - x * u) * c = y * b := by
    have hcoef : c = x * u * c + y * v * c := by
      calc
        c = x * a + y * b := hc
        _ = x * (u * c) + y * (v * c) := by rw [hu, hv]
        _ = x * u * c + y * v * c := by noncomm_ring
    calc
      (1 - x * u) * c = c - (x * u) * c := by simp [sub_mul]
      _ = y * v * c := by
        nth_rewrite 1 [hcoef]
        abel
      _ = y * b := by rw [hv]; noncomm_ring
  refine ⟨w * y, ?_⟩
  calc
    c = 1 * c := by simp
    _ = (w * (1 - x * u)) * c := by rw [hw]
    _ = w * ((1 - x * u) * c) := by noncomm_ring
    _ = (w * y) * b := by rw [hrel]; noncomm_ring

private theorem generator_mul_a_of_right_coefficient_mem (P : TwoSidedIdeal R)
    (hPJ : P.asIdeal ≤ Ring.jacobson R) {a b c u v x y : R}
    (hu : a = u * c) (hv : b = v * c) (hc : c = x * a + y * b)
    (hvP : v ∈ P) : ∃ s : R, c = s * a :=
  generator_mul_b_of_left_coefficient_mem (P := P) hPJ (a := b) (b := a)
    (u := v) (v := u) (x := y) (y := x) hv hu (by rw [hc, add_comm]) hvP

private theorem leftPrincipal_move (P : TwoSidedIdeal R) (hPcp : P.asIdeal.IsPrime)
    (hPJ : P.asIdeal ≤ Ring.jacobson R) (hBez : IsBezout R) {a b : R}
    (ha : a ∈ P) (hb : b ∉ P) : ∃ s : R, a = s * b := by
  obtain ⟨c, u, v, x, y, hu, hv, hc⟩ := leftBezout_pair_data hBez a b
  have hcn : c ∉ P := by
    intro h
    apply hb
    rw [hv]
    exact P.mul_mem_left v c h
  have huP : u ∈ P := by
    rcases hPcp.mem_or_mem' (by rw [← hu]; exact ha) with h | h
    · exact h
    · exact (hcn h).elim
  obtain ⟨w, hw⟩ := generator_mul_b_of_left_coefficient_mem P hPJ hu hv hc huP
  exact ⟨u * w, by rw [hu, hw]; noncomm_ring⟩

private theorem leftBezout_comparison (P : TwoSidedIdeal R)
    (hPcp : P.asIdeal.IsPrime) (hPJ : P.asIdeal ≤ Ring.jacobson R)
    (hBez : IsBezout R) (a b : R) :
    (∃ s : R, a = s * b) ∨ ∀ p : R, p ∈ P → ∃ q : R, q ∈ P ∧ p * b = q * a := by
  obtain ⟨c, u, v, x, y, hu, hv, hc⟩ := leftBezout_pair_data hBez a b
  by_cases huP : u ∈ P
  · have hcb := generator_mul_b_of_left_coefficient_mem P hPJ hu hv hc huP
    obtain ⟨s, hs⟩ := hcb
    exact Or.inl ⟨u * s, by rw [hu, hs]; noncomm_ring⟩
  · by_cases hvP : v ∈ P
    · have hca : ∃ s, c = s * a :=
        generator_mul_a_of_right_coefficient_mem P hPJ hu hv hc hvP
      obtain ⟨s, hs⟩ := hca
      right
      intro p hp
      refine ⟨p * v * s, ?_, ?_⟩
      · exact P.mul_mem_right (p * v) s (P.mul_mem_right p v hp)
      · rw [hv, hs]
        noncomm_ring
    · have hPu : ∀ p : R, p ∈ P → ∃ q : R, q ∈ P ∧ p = q * u := by
        intro p hp
        obtain ⟨q, hq⟩ :=
          leftPrincipal_move P hPcp hPJ hBez (a := p) (b := u) hp huP
        have hqP : q ∈ P := by
          rcases hPcp.mem_or_mem' (by simpa [hq] using hp) with h | h
          · exact h
          · exact (huP h).elim
        exact ⟨q, hqP, hq⟩
      have hPbPc : ∀ p : R, p ∈ P → ∃ q : R, q ∈ P ∧ p * b = q * c := by
        intro p hp
        exact ⟨p * v, P.mul_mem_right p v hp, by rw [hv]; noncomm_ring⟩
      have hPcPa : ∀ p : R, p ∈ P → ∃ q : R, q ∈ P ∧ p * c = q * a := by
        intro p hp
        obtain ⟨q, hqP, hq⟩ := hPu p hp
        exact ⟨q, hqP, by rw [hq, hu]; noncomm_ring⟩
      right
      intro p hp
      obtain ⟨q, hqP, hq⟩ := hPbPc p hp
      obtain ⟨q', hq'P, hq'⟩ := hPcPa q hqP
      refine ⟨q', hq'P, ?_⟩
      calc
        p * b = q * c := hq
        _ = q' * a := hq'

private def sandwichSet (t : R) : Set R :=
  {x | ∃ a b : R, x = a * t * b}

private instance sandwichSet_isTwoSided (t : R) :
    (Ideal.span (sandwichSet t)).IsTwoSided := by
  refine ⟨fun r hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, rfl⟩ := hy
    exact Ideal.subset_span ⟨a, b * r, by noncomm_ring⟩
  | zero => simp
  | add x y hx hy hx' hy' => rw [add_mul]; exact add_mem hx' hy'
  | smul a x hx hx' =>
    change a * x * r ∈ Ideal.span (sandwichSet t)
    rw [mul_assoc]
    exact (Ideal.span (sandwichSet t)).smul_mem a hx'

private def sandwichPowerSet (P : Ideal R) (t : R) (n : ℕ) : Set R :=
  {x | ∃ a ∈ P, ∃ b ∈ P, x = a * t ^ n * b}

private instance sandwichPowerSet_one_isTwoSided (P : Ideal R) [P.IsTwoSided] (t : R) :
    (Ideal.span (sandwichPowerSet P t 1)).IsTwoSided := by
  refine ⟨fun r hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a, ha, b * r, Ideal.mul_mem_right r P hb, ?_⟩
    simp [pow_one, mul_assoc]
  | zero => simp
  | add x y hx hy hx' hy' => rw [add_mul]; exact add_mem hx' hy'
  | smul a x hx hx' =>
    change a * x * r ∈ Ideal.span (sandwichPowerSet P t 1)
    rw [mul_assoc]
    exact (Ideal.span (sandwichPowerSet P t 1)).smul_mem a hx'

private theorem nilpotents_le_primeRadical_of_comparison [Nontrivial R]
    (P : TwoSidedIdeal R) (hPcp : P.asIdeal.IsPrime)
    (hPJ : P.asIdeal ≤ Ring.jacobson R) (hBez : IsBezout R)
    (hPnil : ∀ x : R, x ∈ P → IsNilpotent x)
    (hPcontains : ∀ x : R, IsNilpotent x → x ∈ P) :
    ∀ t : R, IsNilpotent t → t ∈ primeRadical R := by
  intro t ht
  classical
  have habsorb : ∀ a n : R, n ∈ P → ∀ p : R, p ∈ P →
      ∃ q : R, q ∈ P ∧ p * a * n = q * a := by
    intro a n hn p hp
    rcases leftBezout_comparison P hPcp hPJ hBez a (a * n) with hleft | hright
    · obtain ⟨s, hs⟩ := hleft
      have hEq : a = s * a * n := by simpa [mul_assoc] using hs
      have hzero : a = 0 := eq_zero_of_eq_smul_mul_of_isNilpotent (hPnil n hn) hEq
      refine ⟨0, P.zero_mem, ?_⟩
      rw [hzero]
      simp
    · obtain ⟨q, hqP, hq⟩ := hright p hp
      exact ⟨q, hqP, by simpa [mul_assoc] using hq⟩
  let S := sandwichSet t
  let I : Ideal R := Ideal.span S
  have hIleP : I ≤ P.asIdeal := by
    apply Ideal.span_le.mpr
    rintro x ⟨a, b, rfl⟩
    have htP : t ∈ P := hPcontains t ht
    exact Ideal.mul_mem_right b P.asIdeal (P.asIdeal.mul_mem_left a htP)
  let W := sandwichPowerSet P.asIdeal t
  let K : Ideal R := Ideal.span (W 1)
  have hKpow : ∀ n : ℕ, 1 ≤ n → K ^ n ≤ Ideal.span (W n) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro hn
      by_cases hn0 : n = 0
      · subst n
        simp [K, Submodule.pow_one]
      · have ih' : K ^ n ≤ Ideal.span (W n) := ih (by omega)
        calc
          K ^ (n + 1) = K * K ^ n := by rw [Ideal.IsTwoSided.pow_succ]
          _ ≤ K * Ideal.span (W n) := Ideal.mul_mono_right ih'
          _ = Ideal.span (W 1 * W n) := by
            change Ideal.span (W 1) * Ideal.span (W n) = _
            exact Ideal.span_mul_span _ _
          _ ≤ Ideal.span (W (n + 1)) := Ideal.span_mono (by
            intro x hx
            rcases hx with ⟨y, hy, z, hz, rfl⟩
            obtain ⟨p, hp, q, hq, hy⟩ := hy
            obtain ⟨p', hp', q', hq', hz⟩ := hz
            have hy' : y = p * t * q := by simpa [pow_one] using hy
            have hmid : q * p' ∈ P.asIdeal := Ideal.mul_mem_right p' P.asIdeal hq
            obtain ⟨p'', hp'', habs⟩ := habsorb t (q * p') hmid p hp
            refine ⟨p'', hp'', q', hq', ?_⟩
            rw [hy', hz]
            calc
              p * t * q * (p' * t ^ n * q') =
                  (p * t * (q * p')) * t ^ n * q' := by noncomm_ring
              _ = (p'' * t) * t ^ n * q' := by rw [habs]
              _ = p'' * t ^ (n + 1) * q' := by rw [pow_succ']; noncomm_ring)
  obtain ⟨m, hm⟩ := ht
  have hmpos : 1 ≤ m := by
    by_contra h
    have hmzero : m = 0 := by omega
    subst m
    have h1 : (1 : R) = 0 := by rw [pow_zero] at hm; exact hm
    exact (one_ne_zero : (1 : R) ≠ 0) h1
  have hKpowbot : K ^ m = ⊥ := by
    apply le_antisymm
    · calc
        K ^ m ≤ Ideal.span (W m) := hKpow m hmpos
        _ ≤ ⊥ := Ideal.span_le.mpr (by
          intro x hx
          obtain ⟨a, ha, b, hb, rfl⟩ := hx
          simp [hm])
    · exact bot_le
  have hIcube : I ^ 3 ≤ K := by
    have hI2 : I ^ 2 = Ideal.span (S * S) := by
      change (Ideal.span S) ^ 2 = _
      rw [show 2 = 1 + 1 by norm_num, Ideal.IsTwoSided.pow_succ, Submodule.pow_one,
        Ideal.span_mul_span]
    have hI3 : I ^ 3 = Ideal.span (S * (S * S)) := by
      change (Ideal.span S) ^ 3 = _
      rw [show 3 = 1 + 2 by norm_num, Ideal.IsTwoSided.pow_succ, hI2,
        Ideal.span_mul_span]
    rw [hI3]
    apply Ideal.span_le.mpr
    intro x hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, b, hy⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz
    obtain ⟨e, f, hcS⟩ := hc
    obtain ⟨g, h, hdS⟩ := hd
    have hleft : a * t * b * e ∈ I := by
      apply Ideal.subset_span
      refine ⟨a, b * e, ?_⟩
      · noncomm_ring
    have hleftP : a * t * b * e ∈ P.asIdeal := hIleP hleft
    have hright : f * g * t * h ∈ I := by
      apply Ideal.subset_span
      exact ⟨f * g, h, by noncomm_ring⟩
    have hrightP : f * g * t * h ∈ P.asIdeal := hIleP hright
    refine Ideal.subset_span ⟨a * t * b * e, hleftP, f * g * t * h, hrightP, ?_⟩
    have hrepr : y * (c * d) = (a * t * b * e) * t * (f * g * t * h) := by
      rw [hy, hcS, hdS]
      noncomm_ring
    simpa [pow_one] using hrepr
  have hpow : I ^ (3 * m) ≤ K ^ m := by
    have hpowEq : ∀ k : ℕ, I ^ (3 * k) = (I ^ 3) ^ k := by
      intro k
      induction k with
      | zero => simp [Submodule.pow_zero]
      | succ k ih =>
        rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add, ih, Ideal.IsTwoSided.pow_add,
          Submodule.pow_one]
    rw [hpowEq m]
    exact Ideal.pow_right_mono hIcube m
  have hIpow : I ^ (3 * m) = ⊥ := by
    apply le_antisymm
    · rw [hKpowbot] at hpow
      exact hpow
    · exact bot_le
  have htI : t ∈ I := by
    apply Ideal.subset_span
    exact ⟨1, 1, by simp⟩
  exact mem_primeRadical_of_pow_eq_bot hIpow htI

private theorem nilTwoSidedIdeal_le_primeRadical [Nontrivial R] (h17 : P_17 R)
    (hNI : P_33 R) (hBez : IsBezout R) :
    nilTwoSidedIdeal hNI ≤ primeRadical R := by
  let P := nilTwoSidedIdeal hNI
  have hPcp : P.asIdeal.IsPrime := nilTwoSidedIdeal_isCompletelyPrime h17 hNI
  have hPJ : P.asIdeal ≤ Ring.jacobson R := nilTwoSidedIdeal_le_jacobson hNI
  intro x hx
  have hnil : IsNilpotent x := by simpa [P, nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using hx
  exact nilpotents_le_primeRadical_of_comparison P hPcp hPJ hBez
    (by intro y hy; simpa [P, nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using hy)
    (by intro y hy; simpa [P, nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using hy)
    x hnil

private theorem P_9_of_P_17 [Nontrivial R] (h17 : P_17 R) : P_9 R := by
  have hq : P_9 (R ⧸ (⊥ : TwoSidedIdeal R).asIdeal) :=
    h17 (⊥ : TwoSidedIdeal R) (by
      intro h
      have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ TwoSidedIdeal.mem_top _
      simp at h1)
  have hp := (prime_quotient_iff (⊥ : TwoSidedIdeal R)).mp hq
  intro a b hab
  have hmem := hp a b (fun r => by simpa using hab r)
  rcases hmem with ha | hb
  · exact Or.inl (by simpa using ha)
  · exact Or.inr (by simpa using hb)

/-- **T_101810** (LOG side codes `0:17 ∧ 0:33 ∧ 2:67 ⟹ 0:8`):
fully prime + NI + left Bézout implies domain. -/
@[dart_ring_theorem]
theorem T_101810 [Nontrivial R] :
    P_17 R ∧ P_33 R ∧ P_67.left R → P_8 R := by
  rintro ⟨h17, hNI, hBez⟩
  have hBez' : IsBezout R := hBez
  have hNbot : nilTwoSidedIdeal hNI = ⊥ := by
    apply le_antisymm
    · intro x hx
      have hxrad : x ∈ primeRadical R :=
        nilTwoSidedIdeal_le_primeRadical h17 hNI hBez' hx
      have hradbot := primeRadical_eq_bot_of_P_9 (P_9_of_P_17 h17)
      rw [hradbot] at hxrad
      simpa using hxrad
    · exact bot_le
  have hred : IsReduced R := by
    constructor
    intro x hx
    have hxN : x ∈ nilTwoSidedIdeal hNI := by
      simpa [nilTwoSidedIdeal, NITwoPrimal.nilIdeal] using hx
    have hx0 : x ∈ (⊥ : TwoSidedIdeal R) := by
      rw [← hNbot]
      exact hxN
    simpa using hx0
  exact isDomain_of_P_9_of_isReduced R (P_9_of_P_17 h17) hred

end DartLean
