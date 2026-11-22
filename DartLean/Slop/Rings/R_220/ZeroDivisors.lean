module

public import DartLean.Slop.Rings.R_220.Def
public import Mathlib.Algebra.BigOperators.Associated
public import DartLean.Ring
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

/-! # Ghost supports and zero divisors of `R_220`

Call `U ⊆ ℕ+` **admissible** if every `n ∈ U` has a bound `N` with `n pⁱ ∈ U` for all primes
`p > N` and all `i ≥ 1`.

* `admissible_support`: the ghost support `{n | ψ n a ≠ 0}` of any `a : R_220` is admissible. If
  `ψ (n pⁱ) a = 0` then `p ∣ ψ n a` (`ψ_mul_pow_sub_dvd`), so `p ≤ |ψ n a|`.
* `exists_support_eq`: conversely every admissible `U` is the ghost support of some element. Its
  necklace coordinates are built by recursion (`supportCoeff`). At `n`, the ghost value
  `ψ n = n aₙ + cₙ` (with `cₙ = ∑_{d ∣ n, d < n} d a_d`) is chosen as `0` when `n ∉ U`. When
  `n ∈ U` it is chosen nonzero and divisible by `p^{v_p(n)+1}` for each of the finitely many "bad"
  primes `p` with `n pⁱ ∉ U` for some `i ≥ 1` (`exists_crt`). Solvability needs
  `p^{v_p(n)} ∣ cₙ`, which follows from the congruence `ψ_{pm} ≡ ψ_m (mod p^{v_p(pm)})` and the
  divisibility already arranged at `m = n / p`.
* `mem_zeroDivisors_iff`: `x` is a zero divisor iff `ψ n x = 0` on a nonempty admissible set.
-/

namespace DartLean

namespace R_220

/-- `U ⊆ ℕ+` is **admissible** (open in the "ghost-support topology"): every `n ∈ U` has a bound
`N` such that `n * p ^ i ∈ U` for every prime `p > N` and every `i ≥ 1`. -/
def Admissible (U : Set ℕ+) : Prop :=
  ∀ n ∈ U, ∃ N : ℕ, ∀ p : ℕ+, (p : ℕ).Prime → N < (p : ℕ) → ∀ i : ℕ, 1 ≤ i → n * p ^ i ∈ U

/-- `p ∣ ψ (n pⁱ) a − ψ n a`. -/
theorem ψ_mul_pow_sub_dvd (a : R_220) {p : ℕ+} (hp : (p : ℕ).Prime) (n : ℕ+) (i : ℕ) :
    ((p : ℕ) : ℤ) ∣ ψ (n * p ^ i) a - ψ n a := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ψ_sub_ψ_div_dvd a hp (n := n * p ^ (i + 1)) (m := n * p ^ i)
      (by rw [PNat.mul_coe, PNat.mul_coe, PNat.pow_coe, PNat.pow_coe, pow_succ]; ring)
    have := dvd_add h ih
    rwa [sub_add_sub_cancel] at this

/-- **Ghost supports are admissible.** -/
theorem admissible_support (a : R_220) : Admissible {n | ψ n a ≠ 0} := by
  intro n hn
  refine ⟨(ψ n a).natAbs, fun p hp hpN i _ h0 ↦ ?_⟩
  have hd := ψ_mul_pow_sub_dvd a hp n i
  rw [h0, zero_sub, dvd_neg] at hd
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hn) (Int.natAbs_dvd_natAbs.2 hd)
  rw [Int.natAbs_natCast] at this
  omega

/-- If `p^{v_p(m)} ∣ c` for every prime `p`, then `m ∣ c`. -/
theorem natCast_dvd_of_forall_prime_pow_dvd {m : ℕ} (hm : m ≠ 0) {c : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ^ m.factorization p ∣ c) : (m : ℤ) ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  have hc' : c.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hc
  rw [Int.natCast_dvd]
  refine (Nat.factorization_prime_le_iff_dvd hm hc').1 fun p hp ↦ ?_
  rw [← hp.pow_dvd_iff_le_factorization hc']
  have := Int.natAbs_dvd_natAbs.2 (h p hp)
  rwa [Int.natAbs_pow, Int.natAbs_natCast] at this

/-- **Chinese remainder step**: if `p^{v_p(n)} ∣ c` for the primes `p` of a finite set `S`, some
nonzero `t ≡ c (mod n)` is divisible by `p^{v_p(n)+1}` for every `p ∈ S`. -/
theorem exists_crt {n : ℕ} (hn : n ≠ 0) (c : ℤ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hc : ∀ p ∈ S, (p : ℤ) ^ n.factorization p ∣ c) :
    ∃ t : ℤ, (n : ℤ) ∣ t - c ∧ t ≠ 0 ∧ ∀ p ∈ S, (p : ℤ) ^ (n.factorization p + 1) ∣ t := by
  set D : ℕ := ∏ p ∈ S, p ^ (n.factorization p + 1) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero
  have hpD : ∀ p ∈ S, (p : ℤ) ^ (n.factorization p + 1) ∣ (D : ℤ) := fun p hp ↦ by
    exact_mod_cast Finset.dvd_prod_of_mem (fun p ↦ p ^ (n.factorization p + 1)) hp
  set g := Nat.gcd n D with hgdef
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hn
  have hg : (g : ℤ) ∣ c := by
    refine natCast_dvd_of_forall_prime_pow_dvd hg0 fun p hp ↦ ?_
    by_cases hpS : p ∈ S
    · refine (pow_dvd_pow _ ?_).trans (hc p hpS)
      exact (Nat.factorization_le_iff_dvd hg0 hn).2 (Nat.gcd_dvd_left n D) p
    · have hpg : ¬ p ∣ g := fun hpg ↦ by
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1
          (hpg.trans (Nat.gcd_dvd_right n D))
        have := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).1 (hp.dvd_of_dvd_pow hpq)
        exact hpS (this ▸ hq)
      rw [Nat.factorization_eq_zero_of_not_dvd hpg, pow_zero]
      exact one_dvd _
  obtain ⟨c', rfl⟩ := hg
  have hb := Nat.gcd_eq_gcd_ab n D
  set t0 : ℤ := (D : ℤ) * Nat.gcdB n D * c' with ht0def
  have h1 : (n : ℤ) ∣ t0 - g * c' :=
    ⟨-(Nat.gcdA n D * c'), by rw [ht0def, hgdef]; linear_combination (-c') * hb⟩
  by_cases ht0 : t0 = 0
  · refine ⟨n * D, ?_, mul_ne_zero (by exact_mod_cast hn) (by exact_mod_cast hD0), fun p hp ↦ (hpD p hp).mul_left _⟩
    rw [ht0, zero_sub, dvd_neg] at h1
    exact dvd_sub (dvd_mul_right _ _) h1
  · exact ⟨t0, h1, ht0, fun p hp ↦ ((hpD p hp).mul_right _).mul_right _⟩

/-- The ghost value at `n` splits as `n aₙ + ∑_{d ∣ n, d < n} d a_d`. -/
theorem ψ_eq_add_properDivisors (a : R_220) (n : ℕ+) :
    ψ n a = (n : ℕ) * coeff a n + ∑ d ∈ (n : ℕ).properDivisors, (d : ℤ) * coeff a d := by
  rw [ψ_apply, ghost_apply, ← Nat.cons_self_properDivisors n.ne_zero, Finset.sum_cons]

/-- If `n = p m` and `p^{v_p(m)+1} ∣ ψ m a`, then `p^{v_p(n)}` divides `ψ n a − n aₙ`. -/
theorem pow_dvd_ψ_sub_of_dvd (a : R_220) {p : ℕ} (hp : p.Prime) {n m : ℕ+}
    (hnm : (n : ℕ) = p * m) (hm : (p : ℤ) ^ ((m : ℕ).factorization p + 1) ∣ ψ m a) :
    (p : ℤ) ^ ((n : ℕ).factorization p) ∣ ψ n a - (n : ℕ) * coeff a n := by
  have hv : (n : ℕ).factorization p = (m : ℕ).factorization p + 1 := by
    rw [hnm, Nat.factorization_mul hp.ne_zero m.ne_zero, Finsupp.add_apply,
      hp.factorization_self]
    ring
  have h1 := ψ_sub_ψ_dvd_pow a hp hnm (Nat.ordProj_dvd (m : ℕ) p)
  have h2 : (p : ℤ) ^ ((n : ℕ).factorization p) ∣ ((n : ℕ) : ℤ) := by
    exact_mod_cast Nat.ordProj_dvd (n : ℕ) p
  rw [hv] at h2 ⊢
  have := dvd_sub (dvd_add h1 hm) (h2.mul_right (coeff a n))
  rwa [sub_add_cancel] at this

/-! ### Admissible sets are ghost supports -/

section Construction

open Classical in
/-- The primes `p ≤ N n` with `n pⁱ ∉ U` for some `i ≥ 1`. -/
noncomputable def badPrimes (U : Set ℕ+) (N : ℕ+ → ℕ) (n : ℕ+) : Finset ℕ :=
  (Finset.range (N n + 1)).filter fun p ↦ p.Prime ∧ ∃ i, 1 ≤ i ∧ n * p.toPNat' ^ i ∉ U

open Classical in
/-- A nonzero `t ≡ c (mod n)` divisible by `p^{v_p(n)+1}` for the bad primes (`0` if none). -/
noncomputable def pick (U : Set ℕ+) (N : ℕ+ → ℕ) (n : ℕ+) (c : ℤ) : ℤ :=
  if h : ∃ t : ℤ, ((n : ℕ) : ℤ) ∣ t - c ∧ t ≠ 0 ∧
      ∀ p ∈ badPrimes U N n, (p : ℤ) ^ ((n : ℕ).factorization p + 1) ∣ t then h.choose
  else 0

open Classical in
/-- The necklace coordinates of the element with ghost support `U`. -/
noncomputable def supportCoeff (U : Set ℕ+) (N : ℕ+ → ℕ) (n : ℕ) : ℤ :=
  if hn : 0 < n then
    if (⟨n, hn⟩ : ℕ+) ∈ U then
      (pick U N ⟨n, hn⟩ (∑ d ∈ n.properDivisors.attach, (d.val : ℤ) * supportCoeff U N d.val)
        - ∑ d ∈ n.properDivisors.attach, (d.val : ℤ) * supportCoeff U N d.val) / n
    else -(∑ d ∈ n.properDivisors.attach, (d.val : ℤ) * supportCoeff U N d.val) / n
  else 0
termination_by n
decreasing_by all_goals exact (Nat.mem_properDivisors.1 d.property).2

theorem supportCoeff_zero (U : Set ℕ+) (N : ℕ+ → ℕ) : supportCoeff U N 0 = 0 := by
  rw [supportCoeff]; simp

open Classical in
theorem supportCoeff_pos (U : Set ℕ+) (N : ℕ+ → ℕ) (n : ℕ+) :
    supportCoeff U N n =
      if n ∈ U then
        (pick U N n (∑ d ∈ (n : ℕ).properDivisors, (d : ℤ) * supportCoeff U N d)
          - ∑ d ∈ (n : ℕ).properDivisors, (d : ℤ) * supportCoeff U N d) / (n : ℕ)
      else -(∑ d ∈ (n : ℕ).properDivisors, (d : ℤ) * supportCoeff U N d) / (n : ℕ) := by
  rw [supportCoeff]
  simp only [n.pos, ↓reduceDIte]
  rw [Finset.sum_attach (n : ℕ).properDivisors (fun d ↦ (d : ℤ) * supportCoeff U N d)]
  rfl

/-- The element with necklace coordinates `supportCoeff U N`. -/
noncomputable def supportElt (U : Set ℕ+) (N : ℕ+ → ℕ) : R_220 :=
  fun n ↦ supportCoeff U N n

theorem coeff_supportElt (U : Set ℕ+) (N : ℕ+ → ℕ) (k : ℕ) :
    coeff (supportElt U N) k = supportCoeff U N k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeff_zero_index, supportCoeff_zero]
  · simp only [coeff, hk, ↓reduceDIte]; rfl

/-- **The construction works**: for `N` witnessing admissibility of `U`, the ghost support of
`supportElt U N` is exactly `U`, and at each `n` the ghost value is divisible by
`p^{v_p(n)+1}` whenever `n pⁱ ∉ U` for some `i ≥ 1`. -/
theorem supportElt_spec (U : Set ℕ+) (N : ℕ+ → ℕ)
    (hN : ∀ n ∈ U, ∀ p : ℕ+, (p : ℕ).Prime → N n < (p : ℕ) → ∀ i : ℕ, 1 ≤ i → n * p ^ i ∈ U)
    (n : ℕ+) :
    (n ∉ U → ψ n (supportElt U N) = 0) ∧ (n ∈ U → ψ n (supportElt U N) ≠ 0) ∧
      ∀ p : ℕ+, (p : ℕ).Prime → ∀ i : ℕ, 1 ≤ i → n * p ^ i ∉ U →
        ((p : ℕ) : ℤ) ^ ((n : ℕ).factorization p + 1) ∣ ψ n (supportElt U N) := by
  classical
  set y := supportElt U N
  induction hk : (n : ℕ) using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    subst hk
    set c : ℤ := ∑ d ∈ (n : ℕ).properDivisors, (d : ℤ) * supportCoeff U N d with hcdef
    have hy : ∀ k, coeff y k = supportCoeff U N k := coeff_supportElt U N
    have hψ : ψ n y = (n : ℕ) * supportCoeff U N n + c := by
      simp only [ψ_eq_add_properDivisors, hy, hcdef]
    -- `p^{v_p(n)} ∣ c` whenever `p ∣ n → n pⁱ ∉ U` for some `i ≥ 0`.
    have hc : ∀ p : ℕ, p.Prime → (p ∣ (n : ℕ) → ∃ i, n * p.toPNat' ^ i ∉ U) →
        (p : ℤ) ^ ((n : ℕ).factorization p) ∣ c := by
      intro p hp hpU
      by_cases hpn : p ∣ (n : ℕ)
      · obtain ⟨i, hi⟩ := hpU hpn
        obtain ⟨m, hm⟩ := hpn
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
        have hmn : m < (n : ℕ) := by rw [hm]; exact lt_mul_left hm0 hp.one_lt
        have hpp : ((p.toPNat' : ℕ+) : ℕ) = p := by simp [Nat.toPNat'_coe, hp.pos]
        set m' : ℕ+ := ⟨m, hm0⟩ with hm'
        have hm'c : (m' : ℕ) = m := rfl
        have hIH := (ih m hmn (n := m') rfl).2.2 p.toPNat' (by rwa [hpp]) (i + 1)
          (by omega) (by
            have : m' * p.toPNat' ^ (i + 1) = n * p.toPNat' ^ i := by
              apply PNat.eq
              simp only [PNat.mul_coe, PNat.pow_coe, hm'c, hpp, hm, pow_succ]
              ring
            rwa [this])
        rw [hpp] at hIH
        have := pow_dvd_ψ_sub_of_dvd y hp (n := n) (m := m') hm hIH
        rwa [hψ, hy, add_sub_cancel_left] at this
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn, pow_zero]
        exact one_dvd _
    have hn0 : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    by_cases hnU : n ∈ U
    · have hex : ∃ t : ℤ, ((n : ℕ) : ℤ) ∣ t - c ∧ t ≠ 0 ∧
          ∀ p ∈ badPrimes U N n, (p : ℤ) ^ ((n : ℕ).factorization p + 1) ∣ t :=
        exists_crt n.ne_zero c _ (fun p hp ↦ (Finset.mem_filter.1 hp).2.1) fun p hp ↦ by
          obtain ⟨-, hp, i, -, hi⟩ := Finset.mem_filter.1 hp
          exact hc p hp fun _ ↦ ⟨i, hi⟩
      have hpick : pick U N n c = hex.choose := by rw [pick, dite_eq_left_of_eq_true (eq_true hex)]
      obtain ⟨hdvd, hne, hbad⟩ := hex.choose_spec
      have hval : ψ n y = hex.choose := by
        rw [hψ, supportCoeff_pos, ite_eq_left_of_eq_true _ _ (eq_true hnU), ← hcdef, hpick, Int.mul_ediv_cancel' hdvd]
        ring
      refine ⟨fun h ↦ absurd hnU h, fun _ ↦ hval ▸ hne, fun p hp i hi hpi ↦ ?_⟩
      rw [hval]
      refine hbad p (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hp, i, hi, ?_⟩)
      · by_contra hlt
        exact hpi (hN n hnU p hp (by omega) i hi)
      · rwa [PNat.coe_toPNat']
    · have hdvd : ((n : ℕ) : ℤ) ∣ c :=
        natCast_dvd_of_forall_prime_pow_dvd n.ne_zero fun p hp ↦
          hc p hp fun _ ↦ ⟨0, by simpa using hnU⟩
      have hval : ψ n y = 0 := by
        rw [hψ, supportCoeff_pos, ite_eq_right_of_eq_false _ _ (eq_false hnU), ← hcdef, Int.mul_ediv_cancel' (dvd_neg.2 hdvd)]
        ring
      exact ⟨fun _ ↦ hval, fun h ↦ absurd h hnU, fun _ _ _ _ _ ↦ hval ▸ dvd_zero _⟩

/-- **Every admissible set is a ghost support.** -/
theorem exists_support_eq {U : Set ℕ+} (hU : Admissible U) :
    ∃ y : R_220, {n | ψ n y ≠ 0} = U := by
  choose! N hN using hU
  refine ⟨supportElt U N, Set.ext fun n ↦ ⟨fun h ↦ ?_, (supportElt_spec U N hN n).2.1⟩⟩
  by_contra hn
  exact h ((supportElt_spec U N hN n).1 hn)

end Construction

/-- **Zero divisors of `R_220`**: `x` is a zero divisor iff its ghost coordinates vanish on a
nonempty admissible set. -/
theorem mem_zeroDivisors_iff (x : R_220) :
    x ∈ zeroDivisors R_220 ↔
      ∃ U : Set ℕ+, U.Nonempty ∧ Admissible U ∧ ∀ n ∈ U, ψ n x = 0 := by
  simp only [zeroDivisors, Set.mem_ofPred_eq, mem_nonZeroDivisors_iff_right, not_forall]
  constructor
  · rintro ⟨y, hyx, hy⟩
    refine ⟨{n | ψ n y ≠ 0}, ?_, admissible_support y, fun n hn ↦ ?_⟩
    · by_contra h
      exact hy (eq_zero_of_ψ fun n ↦ by
        by_contra hn
        exact h ⟨n, hn⟩)
    · have := congrArg (ψ n) hyx
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hn
  · rintro ⟨U, ⟨n₀, hn₀⟩, hU, hx⟩
    obtain ⟨y, hy⟩ := exists_support_eq hU
    have hy' : ∀ n, ψ n y ≠ 0 ↔ n ∈ U := fun n ↦ Set.ext_iff.1 hy n
    refine ⟨y, eq_zero_of_ψ fun n ↦ ?_, fun h ↦ ?_⟩
    · rw [map_mul]
      by_cases hn : n ∈ U
      · rw [hx n hn, mul_zero]
      · have : ¬ ψ n y ≠ 0 := fun h ↦ hn ((hy' n).1 h)
        rw [not_not.1 this, zero_mul]
    · have : ψ n₀ y ≠ 0 := (hy' n₀).2 hn₀
      rw [h, map_zero] at this
      exact this rfl

end R_220

end DartLean
