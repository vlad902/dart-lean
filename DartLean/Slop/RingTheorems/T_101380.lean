module

public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Valuation.AlmostMaximal
public import DartLean.Slop.Valuation.FGCDecomposition
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

universe u

namespace DartLean

/-! # `T_101380` — FGC ∧ T-nilpotent radical ⟹ nilpotent radical

**Proof.**  Let `A` be FGC with `J = J(A)` T-nilpotent, and `N` the nilradical.
1. `J` is nil (constant sequences), so `J = N`.
2. `A` has finitely many minimal primes (Brandal, LNM 723, 8.5: `IsFGCRing.finite_minimalPrimes`).
3. For a minimal prime `P`, `A_P` is a local FGC ring (Brandal 4.1(3)), so divisibility in it is
   total (Gill–Lafon, Brandal 4.3: `dvd_total_of_isFGCRing`).  Its maximal ideal is nil (`P` is
   minimal), so each of its elements is `q / u` with `q ∈ N ⊆ J`; hence it is T-nilpotent.  A local
   ring with total divisibility and T-nilpotent maximal ideal `m` has `m` nilpotent
   (`FGCTNil.maximalIdeal_pow_eq_bot`): if some `a ∈ m` divides every element of `m`, then
   `m = aA` and `a` is nilpotent; otherwise every `a ∈ m` factors as `a = b c` with `b, c ∈ m`,
   and iterating gives `a = b_n c_0 ⋯ c_{n-1}`, which T-nilpotence makes `0`.
4. Let `n` bound the nilpotency indices in 3.  For `x ∈ N ^ n` and a minimal prime `P` there is
   `s ∉ P` with `s x = 0`.  For `q ∈ N` and a maximal ideal `M`, choose a minimal prime `P ≤ M`;
   in the local FGC ring `A_M` either `s ∣ q` (then `q x / 1 = 0`) or `q ∣ s`, which makes `s / 1`
   nilpotent and puts `s` in `P`.  So `q x = 0` locally everywhere, `N ^ (n + 1) = 0`.

The torch-ring part of Brandal's classification (LNM 723, 9.1, 5.3(6)) is not needed.

**Citation.**  No published source is known; the proof uses Brandal 4.1(3), 4.3 and 8.5.
-/

namespace FGCTNil

open IsLocalRing Finset

/-- **Local rings with total divisibility and T-nilpotent maximal ideal.** -/
theorem maximalIdeal_pow_eq_bot {V : Type*} [CommRing V] [IsLocalRing V]
    (hdvd : ∀ x y : V, x ∣ y ∨ y ∣ x)
    (htn : ∀ f : ℕ → V, (∀ i, f i ∈ maximalIdeal V) → ∃ n, ∏ i ∈ range (n + 1), f i = 0) :
    ∃ n, maximalIdeal V ^ n = ⊥ := by
  classical
  by_cases h : ∃ a ∈ maximalIdeal V, ∀ b ∈ maximalIdeal V, a ∣ b
  · obtain ⟨a, ha, hab⟩ := h
    obtain ⟨n, hn⟩ := htn (fun _ => a) fun _ => ha
    rw [prod_const, card_range] at hn
    refine ⟨n + 1, eq_bot_iff.mpr ?_⟩
    have hle : maximalIdeal V ≤ Ideal.span {a} := fun b hb =>
      Ideal.mem_span_singleton.mpr (hab b hb)
    calc maximalIdeal V ^ (n + 1) ≤ Ideal.span {a} ^ (n + 1) := Ideal.pow_right_mono hle _
      _ = Ideal.span {a ^ (n + 1)} := Ideal.span_singleton_pow a _
      _ = ⊥ := by rw [hn, Ideal.span_singleton_eq_bot]
  · push Not at h
    have hfac : ∀ a : maximalIdeal V, ∃ p : maximalIdeal V × maximalIdeal V,
        (a : V) = p.1 * p.2 := by
      rintro ⟨a, ha⟩
      obtain ⟨b, hb, hnd⟩ := h a ha
      obtain ⟨c, hc⟩ := (hdvd a b).resolve_left hnd
      refine ⟨(⟨b, hb⟩, ⟨c, ?_⟩), hc⟩
      by_contra hcm
      have hu := (IsLocalRing.notMem_maximalIdeal.mp hcm)
      exact hnd ⟨((hu.unit⁻¹ : Vˣ) : V), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
    choose step hstep using hfac
    refine ⟨1, eq_bot_iff.mpr fun a ha => ?_⟩
    rw [pow_one] at ha
    let g : ℕ → maximalIdeal V := fun n => Nat.rec ⟨a, ha⟩ (fun _ x => (step x).1) n
    let c : ℕ → V := fun n => (step (g n)).2.val
    have hg : ∀ n, a = (g n).val * ∏ i ∈ range n, c i := by
      intro n
      induction n with
      | zero => simp [g]
      | succ n ih =>
        rw [prod_range_succ]
        calc a = (g n).val * ∏ i ∈ range n, c i := ih
          _ = (step (g n)).1.val * c n * ∏ i ∈ range n, c i := by rw [hstep (g n)]
          _ = (step (g n)).1.val * ((∏ i ∈ range n, c i) * c n) := by ring
    obtain ⟨n, hn⟩ := htn c fun i => (step (g i)).2.property
    rw [Ideal.mem_bot, hg (n + 1), hn, mul_zero]

variable {A : Type u} [CommRing A]

/-- The commutative form of T-nilpotence. -/
theorem prod_range_eq_zero (htn : P_97.left A) (f : ℕ → A) (hf : ∀ i, f i ∈ Ring.jacobson A) :
    ∃ n, ∏ i ∈ range (n + 1), f i = 0 := by
  obtain ⟨n, hn⟩ := htn f hf
  refine ⟨n, ?_⟩
  rw [List.prod_ofFn, Fin.prod_univ_eq_prod_range (fun i => f i)] at hn
  exact hn

/-- In the localization at a minimal prime, the maximal ideal is nilpotent. -/
theorem exists_pow_eq_bot_atPrime (hR : IsFGCRing A) (htn : P_97.left A) (P : Ideal A)
    (hP : P ∈ minimalPrimes A) :
    ∃ n, maximalIdeal (Localization.AtPrime P (hp := hP.isPrime)) ^ n = ⊥ := by
  classical
  have : P.IsPrime := hP.isPrime
  set V := Localization.AtPrime P
  have hV : IsFGCRing V := isFGCRing_of_isLocalization hR P.primeCompl V
  refine maximalIdeal_pow_eq_bot (dvd_total_of_isFGCRing hV) fun z hz => ?_
  -- each element of the maximal ideal is `q / u` with `q` nilpotent
  have hrep : ∀ i, ∃ q : A, ∃ u : P.primeCompl, IsNilpotent q ∧
      z i * algebraMap A V u = algebraMap A V q := by
    intro i
    have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := V) P ⊥ hP
    rw [Ideal.map_bot, IsLocalization.AtPrime.map_eq_maximalIdeal] at hrad
    obtain ⟨k, hk⟩ : ∃ k, z i ^ k ∈ (⊥ : Ideal V) := hrad ▸ hz i
    rw [Ideal.mem_bot] at hk
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective P.primeCompl (z i)
    change IsLocalization.mk' V p s = z i at hps
    have h0 : IsLocalization.mk' V (p ^ k) (s ^ k) = 0 := by
      rw [IsLocalization.mk'_pow, hps, hk]
    obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp h0
    refine ⟨t * p, t * s, ⟨k + 1, ?_⟩, ?_⟩
    · calc (t * p : A) ^ (k + 1) = (t : A) ^ k * (t * p ^ k) * p := by ring
        _ = 0 := by rw [ht, mul_zero, zero_mul]
    · rw [← hps, Submonoid.coe_mul, map_mul, map_mul, ← mul_assoc,
        mul_comm _ (algebraMap A V t), mul_assoc, IsLocalization.mk'_spec]
  choose q u hq hqu using hrep
  obtain ⟨n, hn⟩ := prod_range_eq_zero htn q fun i =>
    (nilradical_le_jacobson (R := A)) (mem_nilradical.mpr (hq i))
  refine ⟨n, ?_⟩
  have hunit : IsUnit (algebraMap A V (∏ i ∈ range (n + 1), (u i : A))) := by
    rw [map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      fun i _ => IsLocalization.map_units V (u i)
  have key : (∏ i ∈ range (n + 1), z i) * algebraMap A V (∏ i ∈ range (n + 1), (u i : A)) =
      algebraMap A V (∏ i ∈ range (n + 1), q i) := by
    rw [map_prod, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => hqu i
  rw [hn, map_zero] at key
  exact (hunit.mul_left_eq_zero).mp key

/-- **FGC ∧ T-nilpotent radical ⟹ nilpotent radical** (commutative form). -/
theorem isNilpotent_jacobson (hR : IsFGCRing A) (htn : P_97.left A) :
    IsNilpotent (Ring.jacobson A) := by
  classical
  have hfin := hR.finite_minimalPrimes
  have : Finite (minimalPrimes A) := hfin.to_subtype
  have : Fintype (minimalPrimes A) := Fintype.ofFinite _
  choose n hn using fun P : minimalPrimes A => exists_pow_eq_bot_atPrime hR htn P.val P.property
  set n0 := Finset.univ.sup n
  -- `x ∈ N ^ n0` dies at every minimal prime
  have hdie : ∀ x ∈ nilradical A ^ n0, ∀ P : minimalPrimes A,
      ∃ s ∉ P.val, s * x = 0 := by
    intro x hx P
    have : P.val.IsPrime := P.property.isPrime
    have hmap : algebraMap A (Localization.AtPrime P.val) x = 0 := by
      have h1 : Ideal.map (algebraMap A (Localization.AtPrime P.val)) (nilradical A ^ n0) ≤ ⊥ := by
        rw [Ideal.map_pow, ← hn P]
        calc Ideal.map (algebraMap A (Localization.AtPrime P.val)) (nilradical A) ^ n0
            ≤ maximalIdeal (Localization.AtPrime P.val) ^ n0 := by
              refine Ideal.pow_right_mono ?_ _
              rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P.val]
              exact Ideal.map_mono (nilradical_le_prime P.val)
          _ ≤ maximalIdeal (Localization.AtPrime P.val) ^ n P :=
              Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ P))
      exact (Ideal.mem_bot).mp (h1 (Ideal.mem_map_of_mem _ hx))
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff P.val.primeCompl _ x).mp hmap
    exact ⟨s, hs, hsx⟩
  have hkill : ∀ q ∈ nilradical A, ∀ x ∈ nilradical A ^ n0, q * x = 0 := by
    intro q hq x hx
    refine eq_zero_of_localization _ fun M hM => ?_
    obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := M) bot_le
    obtain ⟨s, hsP, hsx⟩ := hdie x hx ⟨P, hP⟩
    set W := Localization.AtPrime M
    have hW : IsFGCRing W := isFGCRing_of_isLocalization hR M.primeCompl W
    rcases dvd_total_of_isFGCRing hW (algebraMap A W s) (algebraMap A W q) with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [map_mul, hw, mul_comm _ w, mul_assoc, ← map_mul, hsx, map_zero, mul_zero]
    · exfalso
      have hsn : IsNilpotent (algebraMap A W s) := by
        rw [hw]
        exact Commute.isNilpotent_mul_right (Commute.all _ _)
          ((mem_nilradical.mp hq).map (algebraMap A W))
      obtain ⟨k, hk⟩ := hsn
      rw [← map_pow] at hk
      obtain ⟨⟨t, ht⟩, htk⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl _ _).mp hk
      have hPp := hP.isPrime
      have : t * s ^ k ∈ P := by rw [htk]; exact P.zero_mem
      rcases hPp.mem_or_mem this with h | h
      · exact ht (hPM h)
      · exact hsP (hPp.mem_of_pow_mem k h)
  have hJN : Ring.jacobson A ≤ nilradical A := fun x hx => by
    obtain ⟨m, hm⟩ := prod_range_eq_zero htn (fun _ => x) fun _ => hx
    rw [prod_const, card_range] at hm
    exact mem_nilradical.mpr ⟨_, hm⟩
  refine ⟨n0 + 1, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  calc Ring.jacobson A ^ (n0 + 1) ≤ nilradical A ^ (n0 + 1) := Ideal.pow_right_mono hJN _
    _ = nilradical A * nilradical A ^ n0 := pow_succ' _ _
    _ ≤ ⊥ := Ideal.mul_le.mpr fun q hq x hx => (Ideal.mem_bot).mpr (hkill q hq x hx)

end FGCTNil

/-- **T_101380** (matching `T_101380/LOG.yaml`, side codes `0:168 ∧ 2:97 ⟹ 0:21`):
*FGC ∧ T-nilpotent radical (left) ⟹ nilpotent radical.* -/
@[dart_ring_theorem]
theorem T_101380 {R : Type u} [Ring R] : P_168 R ∧ P_97.left R → P_21 R := by
  rintro ⟨⟨hcomm, hfgc⟩, htn⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact FGCTNil.isNilpotent_jacobson hfgc htn

/-- **T_101380, mirror** (`0:168 ∧ 3:97 ⟹ 0:21`), through `Rᵐᵒᵖ`. -/
theorem T_101380_right {R : Type u} [Ring R] : P_168 R ∧ P_97.right R → P_21 R := by
  rintro ⟨h168, htn⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_21).mpr
    (T_101380 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_168).mp h168, htn⟩)

end DartLean
