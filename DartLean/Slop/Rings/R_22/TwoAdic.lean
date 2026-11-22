module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_22.NormalForm
public import DartLean.Slop.Rings.R_22.Triangular

@[expose] public section

namespace DartLean

/-! # `2`-adically separated, `2`-torsion-free rings have neither monolith nor socle

`TwoAdicSep R`: `2` is a non-zero-divisor on the additive group and `⋂ₙ 2ⁿ R = 0`.  Such a ring
has no minimal nonzero two-sided ideal (`not_P_178_of_twoAdicSep`) and no minimal one-sided ideal
(`socle_eq_bot_of_twoAdicSep`).  Stated with `•` so that it transports to `Rᵐᵒᵖ` for free. -/

/-- `2` is regular and the `2`-adic filtration is separated. -/
def TwoAdicSep (R : Type*) [Ring R] : Prop :=
  (∀ s : R, 2 • s = 0 → s = 0) ∧ ∀ s : R, s ≠ 0 → ∃ n : ℕ, ∀ w : R, s ≠ (2 ^ n) • w

theorem op_nsmul' {R : Type*} [Ring R] (n : ℕ) (a : R) :
    MulOpposite.op (n • a) = n • MulOpposite.op a :=
  map_nsmul (MulOpposite.opAddEquiv (α := R)) n a

theorem TwoAdicSep.op {R : Type*} [Ring R] (h : TwoAdicSep R) : TwoAdicSep Rᵐᵒᵖ := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · induction s using MulOpposite.rec' with | _ t =>
    rw [← op_nsmul', MulOpposite.op_eq_zero_iff] at hs
    rw [h.1 t hs, MulOpposite.op_zero]
  · induction s using MulOpposite.rec' with | _ t =>
    obtain ⟨n, hn⟩ := h.2 t fun h0 => hs (by rw [h0, MulOpposite.op_zero])
    refine ⟨n, fun w hw => ?_⟩
    induction w using MulOpposite.rec' with | _ u =>
    rw [← op_nsmul', MulOpposite.op_inj] at hw
    exact hn u hw

theorem pow_two_smul_ne_zero {R : Type*} [Ring R] [Nontrivial R] (h : TwoAdicSep R) (n : ℕ) :
    (2 ^ n) • (1 : R) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h0
    apply ih
    apply h.1
    rw [← mul_smul]
    rwa [pow_succ'] at h0

/-- A `2`-adically separated, `2`-torsion-free nontrivial ring is not subdirectly irreducible. -/
theorem not_P_178_of_twoAdicSep (R : Type*) [Ring R] [Nontrivial R] (h : TwoAdicSep R) :
    ¬ P_178 R := by
  rintro ⟨I, hI, hmin⟩
  let J : ℕ → TwoSidedIdeal R := fun n =>
    TwoSidedIdeal.mk' {z | ∃ w, z = (2 ^ n) • w} ⟨0, by simp⟩
      (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (smul_add _ _ _).symm⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨-a, (smul_neg _ _).symm⟩)
      (by rintro x _ ⟨a, rfl⟩; exact ⟨x * a, mul_smul_comm _ _ _⟩)
      (by rintro _ y ⟨a, rfl⟩; exact ⟨a * y, smul_mul_assoc _ _ _⟩)
  have hJ : ∀ n, J n ≠ ⊥ := by
    intro n h0
    have : ((2 ^ n) • (1 : R)) ∈ J n := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨1, rfl⟩
    rw [h0, TwoSidedIdeal.mem_bot] at this
    exact pow_two_smul_ne_zero h n this
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (by
      apply le_antisymm _ bot_le
      intro z hz
      rw [TwoSidedIdeal.mem_bot]; exact hcon z hz)
  obtain ⟨n, hn⟩ := h.2 z hz0
  have : z ∈ J n := hmin (J n) (hJ n) hzI
  obtain ⟨w, hw⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp this
  exact hn w hw

/-- In a `2`-adically separated, `2`-torsion-free ring there are no minimal left ideals, so the
socle vanishes. -/
theorem socle_eq_bot_of_twoAdicSep (R : Type*) [Ring R] (h : TwoAdicSep R) : Ring.socle R = ⊥ := by
  rw [socle_eq_sSup_atoms, sSup_eq_bot]
  intro p hp
  exfalso
  obtain ⟨s, hsp, hs0⟩ : ∃ s ∈ p, s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp.1 ((Submodule.eq_bot_iff _).2 hcon)
  -- one halving step
  have step : ∀ s ∈ p, s ≠ 0 → ∃ s' ∈ p, s' ≠ 0 ∧ s = 2 • s' := by
    intro s hsp hs0
    have h2 : (2 : ℕ) • s ∈ p := p.smul_of_tower_mem _ hsp
    have hle : Ideal.span {(2 : ℕ) • s} ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr h2
    have hne : Ideal.span {(2 : ℕ) • s} ≠ ⊥ := by
      intro h0
      exact hs0 (h.1 s (by simpa using h0))
    have heq := (hp.le_iff.mp hle).resolve_left hne
    have hs : s ∈ Ideal.span {(2 : ℕ) • s} := by rw [heq]; exact hsp
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hs
    have e : s = 2 • (r * s) := hr.symm.trans (mul_smul_comm _ _ _)
    refine ⟨r * s, p.mul_mem_left r hsp, ?_, e⟩
    intro h0
    apply hs0
    rw [e, h0, smul_zero]
  have key : ∀ n : ℕ, ∃ w ∈ p, w ≠ 0 ∧ s = (2 ^ n) • w := by
    intro n
    induction n with
    | zero => exact ⟨s, hsp, hs0, by simp⟩
    | succ n ih =>
      obtain ⟨w, hwp, hw0, hw⟩ := ih
      obtain ⟨w', hw'p, hw'0, hw'⟩ := step w hwp hw0
      exact ⟨w', hw'p, hw'0, by rw [hw, hw', ← mul_smul, pow_succ]⟩
  obtain ⟨n, hn⟩ := h.2 s hs0
  obtain ⟨w, -, -, hw⟩ := key n
  exact hn w hw

/-! ## `R_22` is `2`-adically separated and `2`-torsion-free -/

namespace R_22

open Polynomial

theorem natCast_mul_normalForm (k : ℕ) (p q : Polynomial ℤ) :
    k • (evalx p + evalx q * y) = evalx (C (k : ℤ) * p) + evalx (C (k : ℤ) * q) * y := by
  rw [nsmul_eq_mul, show (k : R_22) = evalx (C (k : ℤ)) by simp]
  simp only [mul_add, ← mul_assoc, ← map_mul]

theorem two_smul_eq_zero {s : R_22} (h : 2 • s = 0) : s = 0 := by
  obtain ⟨p, q, rfl⟩ := exists_normalForm s
  rw [natCast_mul_normalForm, normalForm_eq_zero_iff] at h
  have hc : (C ((2 : ℕ) : ℤ) : Polynomial ℤ) ≠ 0 := by simp
  rw [(mul_eq_zero.mp h.1).resolve_left hc, (mul_eq_zero.mp h.2).resolve_left hc]
  simp

theorem eq_of_smul_normalForm {k : ℕ} {p q p' q' : Polynomial ℤ}
    (h : evalx p + evalx q * y = k • (evalx p' + evalx q' * y)) :
    p = C (k : ℤ) * p' ∧ q = C (k : ℤ) * q' := by
  rw [natCast_mul_normalForm, ← sub_eq_zero] at h
  have h' : evalx (p - C (k : ℤ) * p') + evalx (q - C (k : ℤ) * q') * y = 0 := by
    rw [map_sub, map_sub, sub_mul, ← h]
    abel
  obtain ⟨h1, h2⟩ := normalForm_eq_zero_iff.mp h'
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

theorem exists_not_two_pow_smul {s : R_22} (hs : s ≠ 0) :
    ∃ n : ℕ, ∀ w : R_22, s ≠ (2 ^ n) • w := by
  obtain ⟨p, q, rfl⟩ := exists_normalForm s
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hs (by rw [hcon.1, hcon.2]; simp)
  -- a nonzero coefficient `c` of `p` or `q`, divisible by every `2ⁿ` if `s ∈ 2ⁿ R`
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℤ, c ≠ 0 ∧ ∀ n : ℕ, ∀ p' q' : Polynomial ℤ,
      evalx p + evalx q * y = (2 ^ n) • (evalx p' + evalx q' * y) → ((2 ^ n : ℕ) : ℤ) ∣ c := by
    rcases hpq with hp | hq
    · obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hp (AddMonoidAlgebra.ext <| Finsupp.ext fun k => by simpa using hcon k)
      refine ⟨p.coeff k, hk, fun n p' q' h => ?_⟩
      have := congrArg (fun r => r.coeff k) (eq_of_smul_normalForm h).1
      simp only [coeff_C_mul] at this
      exact ⟨p'.coeff k, by rw [this]⟩
    · obtain ⟨k, hk⟩ : ∃ k, q.coeff k ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hq (AddMonoidAlgebra.ext <| Finsupp.ext fun k => by simpa using hcon k)
      refine ⟨q.coeff k, hk, fun n p' q' h => ?_⟩
      have := congrArg (fun r => r.coeff k) (eq_of_smul_normalForm h).2
      simp only [coeff_C_mul] at this
      exact ⟨q'.coeff k, by rw [this]⟩
  refine ⟨c.natAbs, fun w hw => ?_⟩
  obtain ⟨p', q', rfl⟩ := exists_normalForm w
  have hd := hc _ p' q' hw
  have h1 : 2 ^ c.natAbs ∣ c.natAbs := Int.natCast_dvd.mp hd
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) h1
  exact absurd (Nat.lt_two_pow_self (n := c.natAbs)) (not_lt.mpr h2)

theorem twoAdicSep : TwoAdicSep R_22 := ⟨fun _ h => two_smul_eq_zero h, fun _ h => exists_not_two_pow_smul h⟩

end R_22

end DartLean
