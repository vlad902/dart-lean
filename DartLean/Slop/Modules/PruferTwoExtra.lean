module

public import DartLean.Slop.Modules.PruferTwoGroup

@[expose] public section

universe u

namespace Pru2

/-! # Extra arithmetic of the Prüfer `2`-group `ℤ(2^∞)`

`DartLean/Slop/Modules/PruferTwoGroup.lean` builds `ℤ(2^∞) = ℚ ⧸ ℤ_(2)` and proves it divisible and
uniserial.  This file adds the three facts the socle/Kasch column of `RING_000063` needs:

* `eq_zero_of_odd_smul` — an **odd** integer acts *injectively* (`ℤ(2^∞)` is a `2`-group), the
  companion of `divisible` (which gives surjectivity of every nonzero scalar);
* `exists_smul_eq_e_one` — **`e 1` is reachable from every nonzero element**, i.e. `ℤ ∙ e 1`
  (the subgroup of order `2`) is the *minimum* nonzero submodule;
* `smul_e_ne_e_succ` — `e (k+1) ∉ ℤ ∙ e k`, so the chain `ℤ ∙ e 0 < ℤ ∙ e 1 < ⋯` is strict and
  `ℤ(2^∞)` has **no maximal submodule**.

Each is restated for the universe-polymorphic copy `PruferTwo.{u}`.
-/

/-- **An odd integer acts injectively on `ℤ(2^∞)`**: if `b * (n q) ∈ ℤ` with `b, n` odd then
`(bn) q ∈ ℤ` with `bn` odd. -/
theorem eq_zero_of_odd_smul {n : ℤ} (hn : Odd n) {y : Pru} (h : n • y = 0) : y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H q =>
    rw [mk_smul, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨b, hb, a, hab⟩ := h
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨b * n, hb.mul hn, a, ?_⟩
    rw [← hab]
    push_cast
    ring

/-- **`e 1` — the element of order `2` — lies in every nonzero cyclic submodule.** -/
theorem exists_smul_eq_e_one {x : Pru} (hx : x ≠ 0) : ∃ n : ℤ, n • x = e 1 := by
  obtain ⟨k, ⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_e_span x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (by rw [← ha, e_zero, smul_zero]) hx
  · obtain ⟨m, hm⟩ := e_mem_span (show 1 ≤ k from hk)
    exact ⟨m * b, by rw [mul_smul, hb, hm]⟩

/-- **`e (k+1)` is not a multiple of `e k`**: multiplying by `2^k` kills `e k` but sends
`e (k+1)` to `e 1 ≠ 0`. -/
theorem smul_e_ne_e_succ (k : ℕ) (n : ℤ) : n • e k ≠ e (k + 1) := by
  intro h
  have h2 : ((2:ℤ)^k) • e (k + 1) = e 1 := two_pow_smul_e k 1
  have hz : ((2:ℤ)^k) • (n • e k) = 0 := by
    rw [smul_smul, mul_comm, ← smul_smul, two_pow_smul_e_self, smul_zero]
  rw [h, h2] at hz
  exact e_one_ne_zero hz

/-- `2 • e 1 = 0`. -/
theorem two_smul_e_one : (2 : ℤ) • e 1 = 0 := by
  simpa using two_pow_smul_e_self 1


/-- `e k ≠ 0` for `k ≥ 1`: multiplying by `2^{k-1}` sends it to `e 1`. -/
theorem e_ne_zero {k : ℕ} (hk : 1 ≤ k) : e k ≠ 0 := by
  intro h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact e_one_ne_zero (by rw [← two_pow_smul_e j 1, h, smul_zero])

/-- **The order of `e k` is exactly `2^k`.** -/
theorem smul_e_eq_zero_iff (k : ℕ) (n : ℤ) : n • e k = 0 ↔ (2 : ℤ) ^ k ∣ n := by
  constructor
  · intro h
    by_contra hdvd
    have hn0 : n ≠ 0 := by rintro rfl; exact hdvd (dvd_zero _)
    obtain ⟨i, n', hn', rfl⟩ := exists_two_pow_mul_odd hn0
    have hik : i < k := by
      by_contra hik
      exact hdvd (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) n')
    obtain ⟨j, hj⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
    have hstep : ((2 : ℤ) ^ i * n') • e k = n' • e (j + 1) := by
      rw [hj, mul_comm, mul_smul, two_pow_smul_e]
    rw [hstep] at h
    exact e_ne_zero (Nat.le_add_left 1 j) (eq_zero_of_odd_smul hn' h)
  · rintro ⟨m, rfl⟩
    rw [mul_comm, mul_smul, two_pow_smul_e_self, smul_zero]

/-- **Every element of `ℤ(2^∞)` has an order of the form `2^k`.** -/
theorem exists_order_exponent (w : Pru) : ∃ k : ℕ, ∀ n : ℤ, n • w = 0 ↔ (2 : ℤ) ^ k ∣ n := by
  obtain ⟨k, ⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_e_span w
  refine ⟨k, fun n => ?_⟩
  rw [← smul_e_eq_zero_iff k n]
  constructor
  · intro h
    rw [← hb, smul_comm, h, smul_zero]
  · intro h
    rw [← ha, smul_comm, h, smul_zero]

namespace PruferTwo

/-- `e k` in the universe-polymorphic copy. -/
def e (k : ℕ) : PruferTwo.{u} := equivPru.symm (Pru2.e k)

@[simp] theorem equivPru_e (k : ℕ) : equivPru (e k : PruferTwo.{u}) = Pru2.e k :=
  equivPru.apply_symm_apply _

theorem e_one_ne_zero : (e 1 : PruferTwo.{u}) ≠ 0 := fun h => by
  have := congrArg equivPru h
  rw [equivPru_e, map_zero] at this
  exact Pru2.e_one_ne_zero this

theorem two_smul_e_one : (2 : ℤ) • (e 1 : PruferTwo.{u}) = 0 :=
  equivPru.injective (by rw [map_zsmul, equivPru_e, Pru2.two_smul_e_one, map_zero])

theorem eq_zero_of_odd_smul {n : ℤ} (hn : Odd n) {y : PruferTwo.{u}} (h : n • y = 0) : y = 0 :=
  equivPru.injective (by
    rw [map_zero]
    refine Pru2.eq_zero_of_odd_smul hn (y := equivPru y) ?_
    rw [← map_zsmul, h, map_zero])

theorem exists_smul_eq_e_one {x : PruferTwo.{u}} (hx : x ≠ 0) : ∃ n : ℤ, n • x = e 1 := by
  obtain ⟨n, hn⟩ := Pru2.exists_smul_eq_e_one (x := equivPru x)
    (fun hc => hx (equivPru.injective (by rw [hc, map_zero])))
  exact ⟨n, equivPru.injective (by rw [map_zsmul, hn, equivPru_e])⟩

theorem smul_e_ne_e_succ (k : ℕ) (n : ℤ) : n • (e k : PruferTwo.{u}) ≠ e (k + 1) := fun h => by
  refine Pru2.smul_e_ne_e_succ k n ?_
  have := congrArg equivPru h
  rwa [map_zsmul, equivPru_e, equivPru_e] at this

theorem exists_smul_e (x : PruferTwo.{u}) : ∃ (k : ℕ) (m : ℤ), m • e k = x := by
  obtain ⟨k, m, hm⟩ := Pru2.exists_smul_e (equivPru x)
  exact ⟨k, m, equivPru.injective (by rw [map_zsmul, equivPru_e, hm])⟩

theorem smul_e_eq_zero_iff (k : ℕ) (n : ℤ) : n • (e k : PruferTwo.{u}) = 0 ↔ (2 : ℤ) ^ k ∣ n := by
  rw [← Pru2.smul_e_eq_zero_iff k n]
  constructor
  · intro h
    have := congrArg equivPru h
    rwa [map_zsmul, equivPru_e, map_zero] at this
  · intro h
    refine equivPru.injective ?_
    rw [map_zsmul, equivPru_e, h, map_zero]

theorem exists_order_exponent (w : PruferTwo.{u}) :
    ∃ k : ℕ, ∀ n : ℤ, n • w = 0 ↔ (2 : ℤ) ^ k ∣ n := by
  obtain ⟨k, hk⟩ := Pru2.exists_order_exponent (equivPru w)
  refine ⟨k, fun n => ?_⟩
  rw [← hk n]
  constructor
  · intro h
    have := congrArg equivPru h
    rwa [map_zsmul, map_zero] at this
  · intro h
    refine equivPru.injective ?_
    rw [map_zsmul, h, map_zero]

end PruferTwo

end Pru2
