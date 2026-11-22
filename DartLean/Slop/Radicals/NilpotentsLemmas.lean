module

public import DartLean.Ring
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # Nilpotent and idempotent elements: lemmas

`nilpotents_trivSqZeroExt_of_isReduced` (nilpotents of `R ⋉ M`), `isNilpotent_zmod_iff` (nilpotents
of `ZMod n`), `nilpotents_eq_maximalIdeal_of_isUnit_or_isNilpotent` (local rings),
`squarefree_dvd_of_forall_prime_dvd` and `isIdempotentElem_zmod_iff_of_squarefree` (idempotents
of `ZMod n` for squarefree `n`).
-/

@[expose] public section

namespace DartLean

open TrivSqZeroExt in
/-- **Nilpotents of a trivial extension `R ⋉ M`** over a reduced ring `R`: the elements
with zero first coordinate. -/
theorem nilpotents_trivSqZeroExt_of_isReduced {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] [IsReduced R] :
    nilpotents (TrivSqZeroExt R M) = {x | TrivSqZeroExt.fst x = 0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have := congrArg TrivSqZeroExt.fst hn
    rw [TrivSqZeroExt.fst_pow] at this
    exact IsReduced.eq_zero _ ⟨n, by simpa using this⟩
  · intro h
    have hx : x = inr (TrivSqZeroExt.snd x) := by
      ext <;> simp [h]
    rw [hx]
    exact ⟨2, by rw [pow_two, inr_mul_inr]⟩

/-- **Nilpotents of `ℤ/n`**: `x` is nilpotent iff every prime dividing `n` divides `x`. -/
theorem isNilpotent_zmod_iff {n : ℕ} [NeZero n] (x : ZMod n) :
    IsNilpotent x ↔ ∀ q : ℕ, q.Prime → q ∣ n → q ∣ x.val := by
  have hx : ((x.val : ℕ) : ZMod n) = x := ZMod.natCast_zmod_val x
  constructor
  · rintro ⟨m, hm⟩ q hq hqn
    rw [← hx, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hm
    exact hq.dvd_of_dvd_pow (hqn.trans hm)
  · intro h
    refine ⟨n, ?_⟩
    rw [← hx, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    rcases Nat.eq_zero_or_pos x.val with h0 | hpos
    · rw [h0, zero_pow (NeZero.ne n)]
      exact dvd_zero n
    · rw [← Nat.factorization_prime_le_iff_dvd (NeZero.ne n) (pow_ne_zero _ hpos.ne')]
      intro p hp
      by_cases hpn : p ∣ n
      · have h1 : 1 ≤ x.val.factorization p :=
          (hp.factorization_pos_of_dvd hpos.ne' (h p hp hpn))
        rw [Nat.factorization_pow]
        simp only [Finsupp.smul_apply, smul_eq_mul]
        calc n.factorization p ≤ n := (Nat.factorization_lt p (NeZero.ne n)).le
          _ = n * 1 := (mul_one n).symm
          _ ≤ n * x.val.factorization p := Nat.mul_le_mul_left _ h1
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Nat.zero_le _

/-- In a nontrivial commutative ring in which every element is a unit or nilpotent, the nilpotents
are exactly the non-units, i.e. the maximal ideal of the (local) ring. -/
theorem nilpotents_eq_maximalIdeal_of_isUnit_or_isNilpotent {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) :
    nilpotents R = (IsLocalRing.maximalIdeal R : Set R) := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro hx hu
    exact not_isUnit_zero (M₀ := R) (by
      obtain ⟨n, hn⟩ := hx
      exact hn ▸ hu.pow n)
  · intro hx
    exact (h x).resolve_left hx

/-- A squarefree `n` divides `m` as soon as every prime divisor of `n` divides `m`. -/
theorem squarefree_dvd_of_forall_prime_dvd {n m : ℕ} (hn : Squarefree n)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ m) : n ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dvd_zero n
  rw [← Nat.factorization_prime_le_iff_dvd hn.ne_zero hm.ne']
  intro p hp
  by_cases hpn : p ∣ n
  · have h1 : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm.ne' (h p hp hpn)
    exact (hn.natFactorization_le_one p).trans h1
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
    exact Nat.zero_le _

/-- **Idempotents of `ℤ/n`, `n` squarefree**: `e² = e` iff modulo every prime divisor `q` of `n`,
`e ≡ 0` or `e ≡ 1`. -/
theorem isIdempotentElem_zmod_iff_of_squarefree {n : ℕ} [NeZero n] (hn : Squarefree n)
    (e : ZMod n) :
    IsIdempotentElem e ↔ ∀ q : ℕ, q.Prime → q ∣ n → q ∣ e.val ∨ q ∣ e.val - 1 := by
  have he : ((e.val : ℕ) : ZMod n) = e := ZMod.natCast_zmod_val e
  set a := e.val with ha
  have h1 : IsIdempotentElem e ↔ n ∣ a * (a - 1) := by
    have h0 : IsIdempotentElem e ↔ ((a : ℕ) : ZMod n) * ((a : ℕ) : ZMod n) = ((a : ℕ) : ZMod n) := by
      rw [he]; rfl
    rw [h0, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' (Nat.le_mul_self a), Nat.mul_sub_one]
  rw [h1]
  constructor
  · intro h q hq hqn
    exact (Nat.Prime.dvd_mul hq).mp (hqn.trans h)
  · intro h
    exact squarefree_dvd_of_forall_prime_dvd hn fun q hq hqn => (Nat.Prime.dvd_mul hq).mpr (h q hq hqn)

end DartLean
