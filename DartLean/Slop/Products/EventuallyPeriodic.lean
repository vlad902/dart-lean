module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

namespace DartLean

/-! # Periodic and eventually periodic sequences

`PeriodicSeq D` is the subring of `ℕ → D` of periodic sequences (`RING_000227` is `D = ℚ`).
`EvPeriodic S`, for a subring `S` of `D`, is the subring of sequences which from some index on are
periodic and have values in `S`: `RING_000231` is `D = ℚ`, `S = ⊤`; `RING_000228` and
`RING_000229` are isomorphic to the cases `D = ℤ`, `S = ⊤` and `D = ℚ`, `S = ℤ`. -/

variable {D : Type*} [CommRing D]

/-- The periodic sequences in `D`. -/
def PeriodicSeq (D : Type*) [CommRing D] : Subring (ℕ → D) where
  carrier := {a | ∃ n, 0 < n ∧ Function.Periodic a n}
  mul_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨m * n, Nat.mul_pos hm hn, (ha.nat_mul m).mul (by rw [mul_comm]; exact hb.nat_mul n)⟩
  one_mem' := ⟨1, one_pos, fun _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨m * n, Nat.mul_pos hm hn, (ha.nat_mul m).add (by rw [mul_comm]; exact hb.nat_mul n)⟩
  zero_mem' := ⟨1, one_pos, fun _ ↦ rfl⟩
  neg_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, fun i ↦ congrArg Neg.neg (ha i)⟩

theorem mem_periodicSeq {a : ℕ → D} :
    a ∈ PeriodicSeq D ↔ ∃ n, 0 < n ∧ Function.Periodic a n := Iff.rfl

omit [CommRing D] in
/-- A sequence which is periodic from `N` on agrees from `N` on with a periodic sequence, whose values
are among those of `a` from `N` on. -/
theorem exists_periodic_tail {a : ℕ → D} {n N : ℕ} (hn : 0 < n)
    (h : ∀ i ≥ N, a (i + n) = a i) :
    ∃ p : ℕ → D, Function.Periodic p n ∧ (∀ i ≥ N, p i = a i) ∧ ∀ i, ∃ j ≥ N, p i = a j := by
  have hk : ∀ k, ∀ i ≥ N, a (i + k * n) = a i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i hi
      rw [Nat.succ_mul, ← add_assoc, h _ (by omega), ih i hi]
  refine ⟨fun i => a (i % n + N * n), fun i => by simp, fun i hi => ?_, fun i =>
    ⟨i % n + N * n, (Nat.le_mul_of_pos_right N hn).trans (Nat.le_add_left _ _), rfl⟩⟩
  have hN : N ≤ i % n + N * n :=
    (Nat.le_mul_of_pos_right N hn).trans (Nat.le_add_left _ _)
  calc a (i % n + N * n) = a (i % n + N * n + i / n * n) := (hk _ _ hN).symm
    _ = a (i + N * n) := by
        congr 1
        have := Nat.mod_add_div i n
        rw [mul_comm n] at this
        omega
    _ = a i := hk _ _ hi

/-- The sequences which from some index on are periodic with values in `S`. -/
def EvPeriodic (S : Subring D) : Subring (ℕ → D) where
  carrier := {a | ∃ n, 0 < n ∧ ∃ N, ∀ i ≥ N, a (i + n) = a i ∧ a i ∈ S}
  one_mem' := ⟨1, one_pos, 0, fun _ _ => ⟨rfl, S.one_mem⟩⟩
  zero_mem' := ⟨1, one_pos, 0, fun _ _ => ⟨rfl, S.zero_mem⟩⟩
  neg_mem' := by
    rintro a ⟨n, hn, N, h⟩
    exact ⟨n, hn, N, fun i hi => ⟨congrArg Neg.neg (h i hi).1, S.neg_mem (h i hi).2⟩⟩
  add_mem' := by
    rintro a b ⟨n, hn, N, ha⟩ ⟨m, hm, M, hb⟩
    obtain ⟨p, hp, hpa, -⟩ := exists_periodic_tail hn fun i hi => (ha i hi).1
    obtain ⟨q, hq, hqb, -⟩ := exists_periodic_tail hm fun i hi => (hb i hi).1
    obtain ⟨k, hk, hpq⟩ := (PeriodicSeq D).add_mem ⟨n, hn, hp⟩ ⟨m, hm, hq⟩
    refine ⟨k, hk, max N M, fun i hi => ⟨?_, S.add_mem (ha i (le_of_max_le_left hi)).2
      (hb i (le_of_max_le_right hi)).2⟩⟩
    have := hpq i
    simp only [Pi.add_apply] at this ⊢
    rwa [hpa _ (by omega), hpa _ (by omega), hqb _ (by omega), hqb _ (by omega)] at this
  mul_mem' := by
    rintro a b ⟨n, hn, N, ha⟩ ⟨m, hm, M, hb⟩
    obtain ⟨p, hp, hpa, -⟩ := exists_periodic_tail hn fun i hi => (ha i hi).1
    obtain ⟨q, hq, hqb, -⟩ := exists_periodic_tail hm fun i hi => (hb i hi).1
    obtain ⟨k, hk, hpq⟩ := (PeriodicSeq D).mul_mem ⟨n, hn, hp⟩ ⟨m, hm, hq⟩
    refine ⟨k, hk, max N M, fun i hi => ⟨?_, S.mul_mem (ha i (le_of_max_le_left hi)).2
      (hb i (le_of_max_le_right hi)).2⟩⟩
    have := hpq i
    simp only [Pi.mul_apply] at this ⊢
    rwa [hpa _ (by omega), hpa _ (by omega), hqb _ (by omega), hqb _ (by omega)] at this

variable {S : Subring D}

theorem mem_evPeriodic {a : ℕ → D} :
    a ∈ EvPeriodic S ↔ ∃ n, 0 < n ∧ ∃ N, ∀ i ≥ N, a (i + n) = a i ∧ a i ∈ S := Iff.rfl

/-- `a` is in `EvPeriodic S` iff it eventually agrees with a periodic `S`-valued sequence. -/
theorem mem_evPeriodic_iff_exists_periodic {a : ℕ → D} :
    a ∈ EvPeriodic S ↔ ∃ p ∈ PeriodicSeq D, (∀ i, p i ∈ S) ∧ ∃ N, ∀ i ≥ N, a i = p i := by
  constructor
  · rintro ⟨n, hn, N, h⟩
    obtain ⟨p, hp, hpa, hj⟩ := exists_periodic_tail hn fun i hi => (h i hi).1
    refine ⟨p, ⟨n, hn, hp⟩, fun i => ?_, N, fun i hi => (hpa i hi).symm⟩
    obtain ⟨j, hj, e⟩ := hj i
    exact e ▸ (h j hj).2
  · rintro ⟨p, ⟨n, hn, hp⟩, hS, N, h⟩
    exact ⟨n, hn, N, fun i hi => ⟨by rw [h _ (by omega), h _ hi, hp], h i hi ▸ hS i⟩⟩

/-- Two periodic sequences which eventually agree are equal. -/
theorem eq_of_periodic_of_eventually_eq {p q : ℕ → D} (hp : p ∈ PeriodicSeq D)
    (hq : q ∈ PeriodicSeq D) {N : ℕ} (h : ∀ i ≥ N, p i = q i) : p = q := by
  obtain ⟨n, hn, hpq⟩ := (PeriodicSeq D).sub_mem hp hq
  funext i
  have h1 := hpq.nat_mul N i
  simp only [Nat.cast_id, Pi.sub_apply] at h1
  rw [h (i + N * n) ((Nat.le_mul_of_pos_right N hn).trans (Nat.le_add_left _ _)), sub_self] at h1
  exact sub_eq_zero.mp h1.symm

theorem periodicSeq_le_evPeriodic_top : PeriodicSeq D ≤ EvPeriodic (⊤ : Subring D) :=
  fun _ ⟨n, hn, h⟩ => ⟨n, hn, 0, fun i _ => ⟨h i, trivial⟩⟩

/-- The periodic sequence with which `a` eventually agrees. -/
theorem EvPeriodic.existsUnique_tail (a : EvPeriodic S) :
    ∃! p : PeriodicSeq D, ∃ N, ∀ i ≥ N, a.val i = p.val i := by
  obtain ⟨p, hp, -, N, hN⟩ := mem_evPeriodic_iff_exists_periodic.mp a.property
  refine ⟨⟨p, hp⟩, ⟨N, hN⟩, ?_⟩
  rintro q ⟨M, hM⟩
  exact Subtype.ext <| eq_of_periodic_of_eventually_eq q.property hp (N := max N M) fun i hi =>
    (hM i (le_of_max_le_right hi)).symm.trans (hN i (le_of_max_le_left hi))

/-- The *periodic tail*: the ring homomorphism sending an eventually periodic sequence to the
periodic sequence with which it eventually agrees. -/
noncomputable def EvPeriodic.tail (S : Subring D) : EvPeriodic S →+* PeriodicSeq D where
  toFun a := (existsUnique_tail a).choose
  map_one' := ((existsUnique_tail (1 : EvPeriodic S)).choose_spec.2 1 ⟨0, fun _ _ => rfl⟩).symm
  map_zero' := ((existsUnique_tail (0 : EvPeriodic S)).choose_spec.2 0 ⟨0, fun _ _ => rfl⟩).symm
  map_add' a b := by
    obtain ⟨N, hN⟩ := (existsUnique_tail a).choose_spec.1
    obtain ⟨M, hM⟩ := (existsUnique_tail b).choose_spec.1
    exact ((existsUnique_tail (a + b)).choose_spec.2 _ ⟨max N M, fun i hi =>
      congrArg₂ (· + ·) (hN i (le_of_max_le_left hi)) (hM i (le_of_max_le_right hi))⟩).symm
  map_mul' a b := by
    obtain ⟨N, hN⟩ := (existsUnique_tail a).choose_spec.1
    obtain ⟨M, hM⟩ := (existsUnique_tail b).choose_spec.1
    exact ((existsUnique_tail (a * b)).choose_spec.2 _ ⟨max N M, fun i hi =>
      congrArg₂ (· * ·) (hN i (le_of_max_le_left hi)) (hM i (le_of_max_le_right hi))⟩).symm

theorem EvPeriodic.exists_tail (a : EvPeriodic S) :
    ∃ N, ∀ i ≥ N, a.val i = (tail S a).val i := (existsUnique_tail a).choose_spec.1

theorem EvPeriodic.tail_eq {a : EvPeriodic S} {p : PeriodicSeq D} {N : ℕ}
    (h : ∀ i ≥ N, a.val i = p.val i) : tail S a = p :=
  ((existsUnique_tail a).choose_spec.2 p ⟨N, h⟩).symm

theorem EvPeriodic.tail_surjective : Function.Surjective (tail (⊤ : Subring D)) := fun p =>
  ⟨⟨p.val, periodicSeq_le_evPeriodic_top p.property⟩, tail_eq (N := 0) fun _ _ => rfl⟩

end DartLean
