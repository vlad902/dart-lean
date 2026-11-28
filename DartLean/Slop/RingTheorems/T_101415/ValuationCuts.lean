module

public import DartLean.Slop.RingTheorems.T_101415.Spectrum
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

/-! # Uniform valuation cuts in J-2 local domains

For a family of valuations (v_i) and thresholds (c_i < 1), the ideals
({x : v_i(x)^{n+1} le c_i 	ext{for all }i}) are increasing. If they exhaust the
maximal ideal, the J-2 chain obstruction makes one of them equal the maximal ideal.
Multiplying (n+1) elements then gives the bound (v_i(x) le c_i) on a whole ideal power. -/

namespace DartLean.J2Krull

open IsLocalRing

universe u v

section Cuts

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {ι : Type v} (V : ι → ValuationSubring K)
    (hV : ∀ i x, algebraMap R K x ∈ V i)
    (c : (i : ι) → (V i).ValueGroup)

private def cut (n k : ℕ) : Ideal R where
  carrier := {x | ∀ i, (V i).valuation (algebraMap R K x) ^ (n + 1) ≤ c i ^ k}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by
    rw [map_add]
    refine ((V i).valuation.map_add' (algebraMap R K x) (algebraMap R K y)).elim (fun h => ?_) (fun h => ?_)
    · exact (pow_le_pow_left' h _).trans (hx i)
    · exact (pow_le_pow_left' h _).trans (hy i)
  smul_mem' a x hx i := by
    have hv := ((V i).valuation_le_one_iff _).mpr (hV i a)
    rw [smul_eq_mul, map_mul, map_mul, mul_pow]
    exact (mul_le_of_le_one_left' (pow_le_one' hv _)).trans (hx i)

private theorem cut_mul_le (n k l : ℕ) :
    cut V hV c n k * cut V hV c n l ≤ cut V hV c n (k + l) := by
  refine Ideal.mul_le.mpr fun x hx y hy i => ?_
  rw [map_mul, map_mul, mul_pow, pow_add (c i)]
  exact mul_le_mul' (hx i) (hy i)

private theorem cut_pow_le (n : ℕ) (k : ℕ) (hk : 0 < k) :
    cut V hV c n 1 ^ k ≤ cut V hV c n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ]
      exact (Ideal.mul_mono_left (ih hk)).trans (cut_mul_le V hV c n k 1)

include hV in
/-- The chain obstruction turns a pointwise power bound on the maximal ideal into a uniform
bound on one of its ideal powers. -/
theorem exists_pow_le_cut [IsLocalRing R] [Nonempty ι] (hJ : IsJ2 R) (hc : ∀ i, c i < 1)
    (hcov : ∀ x ∈ maximalIdeal R, ∃ n : ℕ, ∀ i,
      (V i).valuation (algebraMap R K x) ^ n ≤ c i) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ maximalIdeal R ^ n, ∀ i,
      (V i).valuation (algebraMap R K x) ≤ c i := by
  let J := fun n => cut V hV c n 1
  have hle : ∀ n, J n ≤ maximalIdeal R := by
    intro n x hx
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [mem_maximalIdeal]
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have hval : (V i).valuation (algebraMap R K x) = 1 := by
      apply le_antisymm (((V i).valuation_le_one_iff _).mpr (hV i x))
      have hvaly := ((V i).valuation_le_one_iff _).mpr (hV i y)
      have h1 : (V i).valuation (algebraMap R K x) *
          (V i).valuation (algebraMap R K y) = 1 := by
        rw [← map_mul, ← map_mul, hy, map_one, map_one]
      rw [← h1]
      exact mul_le_of_le_one_right' hvaly
    have hxi : (V i).valuation (algebraMap R K x) ^ (n+1) ≤ (c i)^1 := hx i
    rw [hval, one_pow, pow_one] at hxi
    exact (not_le_of_gt (hc i)) hxi
  have hmono : Monotone J := by
    intro n m hnm x hx i
    have hv := ((V i).valuation_le_one_iff _).mpr (hV i x)
    exact (pow_le_pow_right_of_le_one' hv (Nat.succ_le_succ hnm)).trans (hx i)
  have hcover : ∀ x ∈ maximalIdeal R, ∃ n, x ∈ J n := by
    intro x hx
    obtain ⟨n, hn⟩ := hcov x hx
    exact ⟨n, fun i => by
      rw [pow_one]
      exact (pow_le_pow_right_of_le_one' (((V i).valuation_le_one_iff _).mpr (hV i x))
        (Nat.le_succ n)).trans (hn i)⟩
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  obtain ⟨n, hn⟩ : ∃ n, J n = maximalIdeal R := by
    by_contra! h
    exact NotJ2.not_isJ2_of_chain_ne _ J hmono hle hcover h hJ
  refine ⟨n + 1, Nat.succ_pos _, fun x hx i => ?_⟩
  have hm : x ∈ cut V hV c n (n + 1) := cut_pow_le V hV c n (n + 1) (Nat.succ_pos _)
    (by rw [← hn] at hx; exact hx)
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) zero_le (hm i)

end Cuts

section LocalDomain

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- A nonzero maximal ideal of a J-2 domain is never idempotent. -/
theorem maximalIdeal_ne_sq (hJ : IsJ2 R) (h𝔪 : maximalIdeal R ≠ ⊥) :
    maximalIdeal R ≠ maximalIdeal R ^ 2 := by
  classical
  obtain ⟨F, hFfg, hF𝔪, h𝔪F⟩ := exists_fg_le_radical hJ (maximalIdeal R)
  obtain ⟨S, hS⟩ := hFfg
  let K := FractionRing R
  let f := algebraMap R K
  let A := LocalSubring.range f
  obtain ⟨V, hV⟩ := A.exists_le_valuationSubring
  let v := V.valuation
  have hf : ∀ x : R, f x ∈ V := fun x => hV.1 ⟨x, rfl⟩
  have hv𝔪 : ∀ x ∈ maximalIdeal R, v (f x) < 1 := by
    intro x hx
    rw [← V.valuation_lt_one_iff (⟨f x, hf x⟩ : V)]
    let fr : R →+* A.toSubring := f.rangeRestrict
    have : IsLocalHom fr := (show Function.Surjective fr from f.rangeRestrict_surjective).isLocalHom
    have h₁ : fr x ∈ maximalIdeal A.toSubring := map_nonunit fr x hx
    have : IsLocalHom (Subring.inclusion hV.1) := hV.2
    exact map_nonunit (Subring.inclusion hV.1) _ h₁
  let c := S.sup (fun x => v (f x))
  have hx : ∃ x ∈ S, x ≠ 0 := by
    by_contra! h
    have hF0 : F = ⊥ := le_bot_iff.mp (hS ▸ Ideal.span_le.mpr fun x hx =>
      Ideal.mem_bot.mpr (h _ hx))
    have hbot : F.radical = ⊥ := hF0.symm ▸ (show nilradical R = ⊥ by
      rw [nilradical_eq_zero]
      rfl)
    exact h𝔪 (le_bot_iff.mp (h𝔪F.trans hbot.le))
  have hSne : S.Nonempty := by obtain ⟨x, hxS, _⟩ := hx; exact ⟨x, hxS⟩
  obtain ⟨a, haS, hac⟩ := Finset.exists_mem_eq_sup S hSne (fun x => v (f x))
  have ha : a ∈ maximalIdeal R := hF𝔪 (hS ▸ Ideal.subset_span haS)
  have hc : c < 1 := by
    change S.sup (fun x => v (f x)) < 1
    rw [hac]
    exact hv𝔪 a ha
  have hc0 : 0 < c := by
    obtain ⟨x, hxS, hx0⟩ := hx
    exact (v.pos_iff.mpr (fun h => hx0 ((IsFractionRing.injective R K) (h.trans (map_zero f).symm)))).trans_le
      (Finset.le_sup (f := fun x => v (f x)) hxS)
  have hFc : ∀ x ∈ F, v (f x) ≤ c := by
    let I := cut (ι := Unit) (fun _ => V) (fun _ => hf) (fun _ => c) 0 1
    have hFI : F ≤ I := hS ▸ Ideal.span_le.mpr fun x hx _ => by
      simpa only [zero_add, pow_one] using (Finset.le_sup (f := fun x => v (f x)) hx)
    intro x hx
    simpa only [zero_add, pow_one] using hFI hx ()
  obtain ⟨n, hn, hpow⟩ := exists_pow_le_cut (ι := Unit) (fun _ => V) (fun _ => hf)
    (fun _ => c ^ 2) hJ (fun _ => pow_lt_one₀ zero_le hc two_ne_zero) fun x hx => by
      obtain ⟨k, hk⟩ := h𝔪F hx
      refine ⟨k * 2, fun _ => ?_⟩
      rw [pow_mul]
      exact pow_le_pow_left' (by simpa only [map_pow] using hFc _ hk) 2
  intro hsq
  have hall (k : ℕ) (hk : 0 < k) : maximalIdeal R = maximalIdeal R ^ k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [pow_succ, ← ih hk, ← pow_two, ← hsq]
  have hcc : v (f a) ≤ c ^ 2 := hpow a (hall n hn ▸ ha) ()
  change v (f a) ≤ (S.sup fun x => v (f x)) ^ 2 at hcc
  rw [hac, pow_two] at hcc
  rw [← hac] at hcc
  exact (not_le_of_gt (mul_lt_of_lt_one_right hc0 hc)) hcc

end LocalDomain

end DartLean.J2Krull
