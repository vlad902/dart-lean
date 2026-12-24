module

public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # Growth of nilpotence exponents modulo a prime

This is the lifted growth sequence: in an NI ring, modulo a prime ideal `P`, a nilpotent whose
last nonzero power survives modulo `P` can be modified by adding a multiple of its last nonzero
power so that the last nonzero exponent increases by one, while the correction is itself a
product containing a nilpotent factor.

No published source is known; the proof is this project's own.
-/

namespace DartLean.NISemilocalFPF

universe u

variable {R : Type u} [Ring R]

private theorem add_pow_eq_of_mul_eq_zero {A : Type u} [Ring A] {y z : A}
    (hyz : y * z = 0) (hz2 : z * z = 0) :
    ∀ {k : ℕ}, 1 ≤ k → (y + z) ^ k = y ^ k + z * y ^ (k - 1) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    have hyz_pow : ∀ j : ℕ, y ^ (j + 1) * z = 0 := by
      intro j
      rw [pow_succ, mul_assoc, hyz, mul_zero]
    have hzyz : z * y ^ m * z = 0 := by
      cases m with
      | zero => simpa using hz2
      | succ j => rw [mul_assoc, hyz_pow j, mul_zero]
    have hy_step : (y + z) ^ (m + 1) = y ^ (m + 1) + z * y ^ m := ih (by omega)
    calc (y + z) ^ (m + 1 + 1)
        = (y + z) ^ (m + 1) * (y + z) := by rw [pow_succ]
      _ = (y ^ (m + 1) + z * y ^ m) * (y + z) := by rw [hy_step]
      _ = y ^ (m + 1) * y + y ^ (m + 1) * z + z * y ^ m * y + z * y ^ m * z := by
          noncomm_ring
      _ = y ^ (m + 2) + z * y ^ (m + 1) := by
          have h2 : y ^ (m + 1) * y = y ^ (m + 2) := by
            simpa using (pow_succ y (m + 1)).symm
          rw [hyz_pow m, hzyz, add_zero, add_zero, h2, mul_assoc, ← pow_succ]

private theorem exists_middle {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {x y : R} (hx : x ∉ P) (hy : y ∉ P) : ∃ t : R, x * t * y ∉ P := by
  by_contra! h
  exact (hP.2 x y h).elim hx hy

/-- A nilpotent correction raises the last surviving exponent modulo the prime by one. -/
theorem prime_growth_step (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    {y : R} (hy : IsNilpotent y) {n : ℕ} (hn : 1 ≤ n)
    (hb : y ^ n ∉ P) (hnext : y ^ (n + 1) ∈ P) :
    ∃ r : R, IsNilpotent r ∧
      let z := y ^ n * r
      (y + z) ^ (n + 1) ∉ P ∧ (y + z) ^ (n + 2) ∈ P := by
  classical
  let π := Ideal.Quotient.mk P.asIdeal
  have hπ (x : R) : π x = 0 ↔ x ∈ P := by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  let b := y ^ n
  let Y := π y
  let B := π b
  have hB : B ≠ 0 := fun h => hb ((hπ _).mp h)
  have hpow : Y ^ n = B := (map_pow π y n).symm
  have hY : Y ^ (n + 1) = 0 := (map_pow π y _).symm.trans ((hπ _).mpr hnext)
  have hbNil : IsNilpotent b := hy.pow_of_pos (by omega)
  obtain ⟨t, ht⟩ := exists_middle hP hb hb
  let w := b * t * b
  let C := π (b * t)
  obtain ⟨m, hm⟩ := (h33.2.2 b t hbNil).map π
  have hex : ∃ k : ℕ, C ^ k * B = 0 := ⟨m, by rw [hm, zero_mul]⟩
  let k := Nat.find hex
  have hk : 0 < k := by
    by_contra! h
    exact hB (by simpa [k, Nat.eq_zero_of_le_zero h] using Nat.find_spec hex)
  let d := (b * t) ^ (k - 1)
  have hdb : d * b ∉ P := by
    intro h
    apply Nat.find_min hex (show k - 1 < k by omega)
    simpa [d, C, B, map_mul, map_pow] using (hπ _).mpr h
  have hdw : π d * π w = 0 := by
    change π ((b * t) ^ (k - 1)) * π (b * t * b) = 0
    rw [map_pow, map_mul π (b * t) b, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    exact Nat.find_spec hex
  obtain ⟨g, hg⟩ := exists_middle hP ht hdb
  let r := t * b * g * d
  let Z := π w * π g * π d
  have hr : IsNilpotent r :=
    h33.2.2 _ d (h33.2.2 _ g (h33.2.1 b t hbNil))
  have hz : π (b * r) = Z := by
    simp only [r, w, Z, map_mul]
    noncomm_ring
  have hZB : Z * B ≠ 0 := by
    intro h
    apply hg
    change w * g * (d * b) ∈ P
    apply (hπ _).mp
    rw [map_mul π (w * g), map_mul π w, map_mul π d, ← mul_assoc]
    exact h
  have hYB : Y * B = 0 := by rw [← hpow, ← pow_succ', hY]
  have hYZ : Y * Z = 0 := by
    have he : Y * Z = (Y * B) * (π t * B * π g * π d) := by
      simp only [Z, w, map_mul, B]
      noncomm_ring
    rw [he, hYB, zero_mul]
  have hZZ : Z * Z = 0 := by
    have he : Z * Z = (π w * π g) * (π d * π w) * (π g * π d) := by
      dsimp [Z]
      noncomm_ring
    rw [he, hdw, mul_zero, zero_mul]
  refine ⟨r, hr, ?_, ?_⟩
  · intro h
    change (y + b * r) ^ (n + 1) ∈ P at h
    have h' : (Y + Z) ^ (n + 1) = 0 := by
      simpa only [map_pow, map_add, hz] using (hπ _).mpr h
    rw [add_pow_eq_of_mul_eq_zero hYZ hZZ (by omega), hY, zero_add, Nat.add_sub_cancel, hpow] at h'
    exact hZB h'
  · change (y + b * r) ^ (n + 2) ∈ P
    apply (hπ _).mp
    rw [map_pow, map_add, hz]
    change (Y + Z) ^ (n + 2) = 0
    rw [add_pow_eq_of_mul_eq_zero hYZ hZZ (by omega),
      show n + 2 - 1 = n + 1 by omega, pow_succ Y (n + 1), hY, zero_mul, mul_zero, add_zero]

/-- For every `k` there are `k` nilpotent elements whose product with a final nilpotent `T₀`
does not lie in a prime `P` missing some nilpotent. -/
lemma exists_nil_product_last (h33 : P_33 R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P)
    (hnot : ∃ x : R, IsNilpotent x ∧ x ∉ P) (k : ℕ) :
    ∃ (l : List R) (T₀ : R), l.length = k ∧
      (∀ a ∈ l, IsNilpotent a) ∧ IsNilpotent T₀ ∧ l.prod * T₀ ∉ P := by
  classical
  induction k with
  | zero =>
      obtain ⟨x, hx, hxP⟩ := hnot
      refine ⟨[], x, rfl, by simp, hx, ?_⟩
      simpa using hxP
  | succ k ih =>
      obtain ⟨l, T₀, hlen, hnil, hT0nil, hprod⟩ := ih
      -- Find a nilpotent `a` with `a * (l.prod * T₀) ∉ P`.
      have hex : ∃ a : R, IsNilpotent a ∧ a * (l.prod * T₀) ∉ P := by
        by_contra h
        push Not at h
        obtain ⟨x, hx, hxP⟩ := hnot
        rcases hP.2 x (l.prod * T₀) (fun r => by
          have hxr : IsNilpotent (x * r) := h33.2.2 x r hx
          have hmem := h (x * r) hxr
          simpa [mul_assoc] using hmem) with h | h
        · exact hxP h
        · exact hprod h
      obtain ⟨a, ha, haP⟩ := hex
      refine ⟨a :: l, T₀, ?_, ?_, hT0nil, ?_⟩
      · simp [hlen]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hnil x hx
      · simpa [List.prod_cons, mul_assoc] using haP

end DartLean.NISemilocalFPF
