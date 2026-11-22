module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The sets `(A : c)_K` of Anderson–Dobbs–Roitman

For a commutative ring `A`, an `A`-algebra `K` and `c : A`, set

  `colonPow K c = {b ∈ K | c • b ^ i ∈ A for all i}`

(written `(A : c)_K` in D. F. Anderson, D. E. Dobbs, M. Roitman, *When is a power series ring
n-root closed?*, J. Pure Appl. Algebra 114 (1997) 111–131, §0; the case `i = 0` only adds the
harmless condition `c ∈ A`). An element of `K` is almost integral over `A` (Mathlib's
`IsAlmostIntegral`) iff it lies in `colonPow K c` for some non-zero-divisor `c`.

## Main results

For `A` integrally closed with fraction ring `K` (ADR Lemma 1.1, specialised from "seminormal"
to "integrally closed"):

* `DartLean.colonPow_pow` — (i) `colonPow K (c ^ m) = colonPow K c` for `m ≠ 0`;
* `DartLean.mem_colonPow_of_forall_smul_pow_mem` — (iv) if `c • b ^ i ∈ colonPow K c` for all
  `i` then `b ∈ colonPow K c`;
* `DartLean.colonPowSubalgebra` — (v) `colonPow K c` is an `A`-subalgebra of `K`.

For `A` integrally closed and satisfying ADR's property `(P₁)` relative to the complete integral
closure (`DartLean.HasColonP1`: `a ∈ A`, `b ∈ A*`, `a b ∈ A ⟹ a b² ∈ A`):

* `DartLean.HasColonP1.mul_mem_of_pow_mul_mem` — (I2) `x ^ k u ∈ A ⟹ x u ∈ A` for `u ∈ A*`;
* `DartLean.HasColonP1.mul_mul_mem` — `x u, x v ∈ A ⟹ x u v ∈ A` for `u, v ∈ A*`;
* `DartLean.HasColonP1.mul_mem_of_mem_adjoin` — the generators test: if `x u ∈ A` for every
  generator `u ∈ A*` of an `A`-subalgebra `B`, then `x B ⊆ A`.
-/

@[expose] public section

namespace DartLean

open scoped nonZeroDivisors

section Basic

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

variable (K) in
/-- ADR's `(A : c)_K`: the elements `b` of `K` with `c • b ^ i ∈ A` for every `i`. -/
def colonPow (c : A) : Set K := {b | ∀ i : ℕ, c • b ^ i ∈ (algebraMap A K).range}

theorem mem_colonPow {c : A} {b : K} :
    b ∈ colonPow K c ↔ ∀ i : ℕ, c • b ^ i ∈ (algebraMap A K).range := Iff.rfl

/-- Almost integral elements are exactly the members of some `colonPow K c` with `c ∈ A⁰`. -/
theorem isAlmostIntegral_iff_exists_mem_colonPow {b : K} :
    IsAlmostIntegral A b ↔ ∃ c ∈ A⁰, b ∈ colonPow K c := Iff.rfl

theorem isAlmostIntegral_of_mem_colonPow {c : A} (hc : c ∈ A⁰) {b : K} (hb : b ∈ colonPow K c) :
    IsAlmostIntegral A b := ⟨c, hc, hb⟩

theorem algebraMap_mem_colonPow (c a : A) : algebraMap A K a ∈ colonPow K c := fun i =>
  ⟨c * a ^ i, by simp [Algebra.smul_def]⟩

theorem smul_mem_of_mem_colonPow {c : A} {b : K} (hb : b ∈ colonPow K c) :
    c • b ∈ (algebraMap A K).range := by
  simpa using hb 1

/-- `colonPow K c ⊆ colonPow K (c ^ m)` for `m ≠ 0`. -/
theorem colonPow_subset_colonPow_pow (c : A) {m : ℕ} (hm : m ≠ 0) :
    colonPow K c ⊆ colonPow K (c ^ m) := by
  intro b hb i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [pow_succ, mul_smul]
  exact Subalgebra.smul_mem (Algebra.ofId A K).range (hb i) _

end Basic

section IntegrallyClosed

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A]

/-- In an integrally closed domain, an element of `K` some positive power of which lies in `A`
lies in `A`. -/
theorem mem_range_of_pow_mem_range {x : K} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n ∈ (algebraMap A K).range) : x ∈ (algebraMap A K).range := by
  obtain ⟨a, ha⟩ := hx
  have : IsIntegral A (x ^ n) := ha ▸ isIntegral_algebraMap
  exact IsIntegrallyClosed.isIntegral_iff.mp (this.of_pow (Nat.pos_of_ne_zero hn))

/-- The descent step of ADR Lemma 1.1(i): `c ^ (k + 2) b ^ i ∈ A ∀ i ⟹ c ^ (k + 1) b ^ i ∈ A ∀ i`. -/
theorem mem_colonPow_pow_of_succ {c : A} {b : K} {k : ℕ}
    (h : b ∈ colonPow K (c ^ (k + 2))) : b ∈ colonPow K (c ^ (k + 1)) := by
  intro i
  apply mem_range_of_pow_mem_range (n := 2) two_ne_zero
  have : (c ^ (k + 1) • b ^ i) ^ 2 = c ^ k • (c ^ (k + 2) • b ^ (2 * i)) := by
    simp only [smul_pow, smul_smul, ← pow_mul, ← pow_add]
    ring_nf
  rw [this]
  exact Subalgebra.smul_mem (Algebra.ofId A K).range (h _) _

/-- ADR Lemma 1.1(i), for `A` integrally closed: `(A : c ^ m)_K = (A : c)_K` for `m ≠ 0`. -/
theorem colonPow_pow (c : A) {m : ℕ} (hm : m ≠ 0) :
    colonPow K (c ^ m) = colonPow K c := by
  refine subset_antisymm ?_ (colonPow_subset_colonPow_pow c hm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  intro b hb
  induction m with
  | zero => simpa using hb
  | succ m ih => exact ih (Nat.succ_ne_zero _) (mem_colonPow_pow_of_succ hb)

/-- ADR Lemma 1.1(iv) (the inclusion that matters), for `A` integrally closed:
`((A : c)_K : c)_K ⊆ (A : c)_K`. -/
theorem mem_colonPow_of_forall_smul_pow_mem {c : A} {b : K}
    (h : ∀ i : ℕ, c • b ^ i ∈ colonPow K c) : b ∈ colonPow K c := by
  rw [← colonPow_pow c two_ne_zero]
  intro i
  simpa [pow_two, mul_smul] using h i 1

/-- ADR Lemma 1.1(iv), for `A` integrally closed: `((A : c)_K : c)_K = (A : c)_K`. -/
theorem forall_smul_pow_mem_colonPow_iff {c : A} {b : K} :
    (∀ i : ℕ, c • b ^ i ∈ colonPow K c) ↔ b ∈ colonPow K c := by
  refine ⟨mem_colonPow_of_forall_smul_pow_mem, fun hb i j => ?_⟩
  rcases j with _ | j
  · simpa using algebraMap_mem_colonPow (K := K) c c 0
  · rw [smul_pow, ← pow_mul, smul_smul, ← pow_succ']
    exact colonPow_subset_colonPow_pow c (Nat.succ_ne_zero (j + 1)) hb _

variable (K) in
/-- ADR Lemma 1.1(v), for `A` integrally closed: `(A : c)_K` is an `A`-subalgebra of `K`. -/
def colonPowSubalgebra (c : A) : Subalgebra A K where
  carrier := colonPow K c
  mul_mem' {a b} ha hb := by
    rw [← colonPow_pow c two_ne_zero]
    intro i
    rw [mul_pow, pow_two, mul_smul_mul_comm]
    exact mul_mem (ha i) (hb i)
  add_mem' {a b} ha hb := by
    rw [← colonPow_pow c two_ne_zero]
    intro i
    simp only [add_pow, Finset.smul_sum, pow_two, ← smul_mul_assoc _ (_ * _),
      ← smul_mul_smul_comm _ (a ^ _)]
    exact sum_mem fun j _ => mul_mem (mul_mem (ha _) (hb _)) (by simp)
  algebraMap_mem' a := algebraMap_mem_colonPow c a

theorem mem_colonPowSubalgebra {c : A} {b : K} :
    b ∈ colonPowSubalgebra K c ↔ b ∈ colonPow K c := Iff.rfl

end IntegrallyClosed

section P1

variable (A K : Type*) [CommRing A] [CommRing K] [Algebra A K]

/-- ADR's property `(P₁)` for the pair `(A, A*)`, `A*` the complete integral closure of `A` in
`K`: if `a ∈ A`, `b ∈ A*` and `a b ∈ A`, then `a b² ∈ A`. -/
def HasColonP1 : Prop :=
  ∀ (a : A) (b : K), IsAlmostIntegral A b → algebraMap A K a * b ∈ (algebraMap A K).range →
    algebraMap A K a * b ^ 2 ∈ (algebraMap A K).range

variable {A K} [IsFractionRing A K] [IsIntegrallyClosed A]

/-- (I2): if `A` is integrally closed with `(P₁)`, `u ∈ A*` and `x ^ k u ∈ A`, then `x u ∈ A`. -/
theorem HasColonP1.mul_mem_of_pow_mul_mem (hP : HasColonP1 A K) {x : A} {u : K}
    (hu : IsAlmostIntegral A u) {k : ℕ} (hk : algebraMap A K x ^ k * u ∈ (algebraMap A K).range) :
    algebraMap A K x * u ∈ (algebraMap A K).range := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [pow_zero, one_mul] at hk
    exact mul_mem ⟨x, rfl⟩ hk
  -- `x ^ k u ^ j ∈ A` for all `j`, by iterating `(P₁)` on `(x ^ k u ^ j, u)`.
  have key : ∀ j : ℕ, algebraMap A K x ^ k * u ^ j ∈ (algebraMap A K).range ∧
      algebraMap A K x ^ k * u ^ (j + 1) ∈ (algebraMap A K).range := by
    intro j
    induction j with
    | zero => exact ⟨⟨x ^ k, by simp⟩, by simpa using hk⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨a, ha⟩ := ih.1
      have h1 : algebraMap A K a * u ∈ (algebraMap A K).range := by
        rw [ha, mul_assoc, ← pow_succ]
        exact ih.2
      have h2 := hP a u hu h1
      rwa [ha, mul_assoc, ← pow_add] at h2
  apply mem_range_of_pow_mem_range (n := k) hk0.ne'
  rw [mul_pow]
  exact (key k).1

/-- If `A` is integrally closed with `(P₁)`, `u, v ∈ A*` and `x u, x v ∈ A`, then `x u v ∈ A`:
indeed `(x u v)² = (x u²)(x v²)`. -/
theorem HasColonP1.mul_mul_mem (hP : HasColonP1 A K) {x : A} {u v : K}
    (hu : IsAlmostIntegral A u) (hv : IsAlmostIntegral A v)
    (hxu : algebraMap A K x * u ∈ (algebraMap A K).range)
    (hxv : algebraMap A K x * v ∈ (algebraMap A K).range) :
    algebraMap A K x * (u * v) ∈ (algebraMap A K).range := by
  apply mem_range_of_pow_mem_range (n := 2) two_ne_zero
  have : (algebraMap A K x * (u * v)) ^ 2 =
      (algebraMap A K x * u ^ 2) * (algebraMap A K x * v ^ 2) := by ring
  rw [this]
  exact mul_mem (hP x u hu hxu) (hP x v hv hxv)

variable (K) in
/-- For `A` integrally closed with `(P₁)` and `x : A`, the elements `b ∈ A*` with `x b ∈ A`
form an `A`-subalgebra of `K`. -/
def HasColonP1.mulSubalgebra (hP : HasColonP1 A K) (x : A) : Subalgebra A K where
  carrier := {b | IsAlmostIntegral A b ∧ algebraMap A K x * b ∈ (algebraMap A K).range}
  mul_mem' ha hb := ⟨(completeIntegralClosure A K).mul_mem ha.1 hb.1,
    hP.mul_mul_mem ha.1 hb.1 ha.2 hb.2⟩
  add_mem' ha hb := ⟨(completeIntegralClosure A K).add_mem ha.1 hb.1, by
    rw [mul_add]; exact add_mem ha.2 hb.2⟩
  algebraMap_mem' a := ⟨(completeIntegralClosure A K).algebraMap_mem a,
    ⟨x * a, by simp⟩⟩

/-- The generators test: if `A` is integrally closed with `(P₁)`, every element of `s` is almost
integral and `x u ∈ A` for each `u ∈ s`, then `x b ∈ A` for every `b ∈ Algebra.adjoin A s`. -/
theorem HasColonP1.mul_mem_of_mem_adjoin (hP : HasColonP1 A K) {x : A} {s : Set K}
    (hs : ∀ u ∈ s, IsAlmostIntegral A u ∧ algebraMap A K x * u ∈ (algebraMap A K).range)
    {b : K} (hb : b ∈ Algebra.adjoin A s) : algebraMap A K x * b ∈ (algebraMap A K).range :=
  (Algebra.adjoin_le (S := hP.mulSubalgebra K x) (fun u hu => hs u hu) hb).2

end P1

end DartLean
