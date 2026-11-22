module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Factorization.Basic
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-! # DART `RING_000220`: the necklace ring of `ℤ`

DART's description: *"`R = ∏_{i=1}^∞ ℤ`, where addition is done pointwise, but the product `ab` is
done via the rule `(ab)_n := ∑ {gcd(i,j) a_i b_j | lcm(i,j) = n}`."*

`R_220` is literally that: functions `ℕ+ → ℤ`, pointwise addition, and the product above (the
pairs with `lcm(i, j) = n` are summed over `i, j ∈ divisors n`, which contains all of them).

The ring axioms are not checked by hand. The **ghost map** `ghost a n = ∑_{d ∣ n} d · a_d`
(N. Metropolis, G.-C. Rota, *Witt vectors and the algebra of necklaces*, Adv. Math. 50 (1983)
95–125; K. Varadarajan, K. Wehrhahn, *Aperiodic rings, necklace rings, and Witt vectors*, Adv.
Math. 81 (1990) 1–29, Prop. 4.2) is injective because `ℤ` is torsion-free (`ghost_injective`),
additive, and turns the necklace product into the pointwise product (`ghost_mul`, using
`gcd(i,j) · lcm(i,j) = i · j`). So the ring structure is pulled back from `ℕ+ → ℤ` along
`ghost` by `Function.Injective.commRing`, and `ghostHom : R_220 →+* (ℕ+ → ℤ)` is a ring
embedding. Its coordinates `ψ n : R_220 →+* ℤ` are surjective (`ψ_surjective`) and carry most
cell proofs.

`R_220` is a plain `def` (not `@[implicit_reducible]`): its carrier `ℕ+ → ℤ` has the pointwise
`Pi` ring structure, which must never be found for `R_220`.
-/

/-- RING_000220: the necklace ring of `ℤ`. -/
def R_220 : Type := ℕ+ → ℤ

namespace R_220

/-- The coefficient `a_i`, extended by `0` at `i = 0`. -/
def coeff (a : R_220) (i : ℕ) : ℤ := if h : 0 < i then a ⟨i, h⟩ else 0

theorem coeff_zero_index (a : R_220) : coeff a 0 = 0 := by simp [coeff]

theorem coeff_pnat (a : R_220) (n : ℕ+) : coeff a n = a n := by simp [coeff, n.pos]; rfl

theorem ext_coeff {a b : R_220} (h : ∀ k, coeff a k = coeff b k) : a = b :=
  funext fun n ↦ by simpa [coeff_pnat] using h n

instance : Zero R_220 := ⟨fun _ ↦ 0⟩
instance : One R_220 := ⟨fun n ↦ if (n : ℕ) = 1 then 1 else 0⟩
instance : Add R_220 := ⟨fun a b n ↦ a n + b n⟩
instance : Neg R_220 := ⟨fun a n ↦ -a n⟩
instance : Sub R_220 := ⟨fun a b n ↦ a n - b n⟩
instance : SMul ℕ R_220 := ⟨fun k a n ↦ k • a n⟩
instance : SMul ℤ R_220 := ⟨fun k a n ↦ k • a n⟩
instance : NatCast R_220 := ⟨fun k n ↦ if (n : ℕ) = 1 then k else 0⟩
instance : IntCast R_220 := ⟨fun k n ↦ if (n : ℕ) = 1 then k else 0⟩

/-- DART's necklace product: `(ab)_n = ∑ {gcd(i,j) a_i b_j | lcm(i,j) = n}`. -/
instance : Mul R_220 := ⟨fun a b n ↦ ∑ i ∈ (n : ℕ).divisors, ∑ j ∈ (n : ℕ).divisors,
  if Nat.lcm i j = n then (Nat.gcd i j : ℤ) * coeff a i * coeff b j else 0⟩

instance : Pow R_220 ℕ := ⟨fun a k ↦ npowRec k a⟩

theorem coeff_zero (k : ℕ) : coeff (0 : R_220) k = 0 := by
  unfold coeff; split_ifs <;> rfl

theorem coeff_one (k : ℕ) : coeff (1 : R_220) k = if k = 1 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [coeff]
  · simp only [coeff, h, ↓reduceDIte]; rfl

theorem coeff_natCast (m k : ℕ) : coeff (m : R_220) k = if k = 1 then (m : ℤ) else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [coeff]
  · simp only [coeff, h, ↓reduceDIte]; rfl

theorem coeff_intCast (m : ℤ) (k : ℕ) : coeff (m : R_220) k = if k = 1 then m else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [coeff]
  · simp only [coeff, h, ↓reduceDIte]; rfl

theorem coeff_add (a b : R_220) (k : ℕ) : coeff (a + b) k = coeff a k + coeff b k := by
  unfold coeff; split_ifs <;> rfl

theorem coeff_neg (a : R_220) (k : ℕ) : coeff (-a) k = -coeff a k := by
  unfold coeff; split_ifs <;> rfl

theorem coeff_sub (a b : R_220) (k : ℕ) : coeff (a - b) k = coeff a k - coeff b k := by
  unfold coeff; split_ifs <;> rfl

theorem coeff_nsmul (m : ℕ) (a : R_220) (k : ℕ) : coeff (m • a) k = m • coeff a k := by
  unfold coeff; split_ifs <;> rfl

theorem coeff_zsmul (m : ℤ) (a : R_220) (k : ℕ) : coeff (m • a) k = m • coeff a k := by
  unfold coeff; split_ifs
  · rfl
  · simp

/-- The product's `d`-th coefficient, for `d ∣ n`, as a sum over `divisors n`: the pairs with
`lcm(i, j) = d` all lie in `divisors d ⊆ divisors n`. -/
theorem coeff_mul_of_dvd (a b : R_220) {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n) (hn : n ≠ 0) :
    coeff (a * b) d = ∑ i ∈ n.divisors, ∑ j ∈ n.divisors,
      if Nat.lcm i j = d then (Nat.gcd i j : ℤ) * coeff a i * coeff b j else 0 := by
  simp only [coeff, hd, ↓reduceDIte]
  change ∑ i ∈ d.divisors, ∑ j ∈ d.divisors, _ = _
  have hsub : d.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn hdn
  calc _ = ∑ i ∈ d.divisors, ∑ j ∈ n.divisors,
        if Nat.lcm i j = d then (Nat.gcd i j : ℤ) * coeff a i * coeff b j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset hsub fun j _ hj ↦ by
          rw [ite_eq_right]
          intro h
          exact hj (Nat.mem_divisors.2 ⟨h ▸ Nat.dvd_lcm_right i j, hd.ne'⟩)
    _ = _ := Finset.sum_subset hsub fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [ite_eq_right]
          intro h
          exact hi (Nat.mem_divisors.2 ⟨h ▸ Nat.dvd_lcm_left i j, hd.ne'⟩)

/-! ### The ghost map -/

/-- The ghost map, `ghost a n = ∑_{d ∣ n} d · a_d`. -/
def ghost (a : R_220) : ℕ+ → ℤ := fun n ↦ ∑ d ∈ (n : ℕ).divisors, (d : ℤ) * coeff a d

theorem ghost_apply (a : R_220) (n : ℕ+) :
    ghost a n = ∑ d ∈ (n : ℕ).divisors, (d : ℤ) * coeff a d := rfl

theorem ghost_mul (a b : R_220) : ghost (a * b) = ghost a * ghost b := by
  funext n
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  simp only [Pi.mul_apply, ghost_apply]
  rw [Finset.sum_mul_sum]
  set D := (n : ℕ).divisors
  calc ∑ d ∈ D, (d : ℤ) * coeff (a * b) d
      = ∑ d ∈ D, ∑ i ∈ D, ∑ j ∈ D, if Nat.lcm i j = d then
          (d : ℤ) * ((Nat.gcd i j : ℤ) * coeff a i * coeff b j) else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [coeff_mul_of_dvd a b (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd) hn,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_ite, mul_zero]
    _ = ∑ i ∈ D, ∑ j ∈ D, ∑ d ∈ D, if Nat.lcm i j = d then
          (d : ℤ) * ((Nat.gcd i j : ℤ) * coeff a i * coeff b j) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i ∈ D, ∑ j ∈ D, ((Nat.lcm i j : ℕ) : ℤ) *
          ((Nat.gcd i j : ℤ) * coeff a i * coeff b j) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_ite_eq, ite_eq_left]
        exact Nat.mem_divisors.2
          ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hi) (Nat.dvd_of_mem_divisors hj), hn⟩
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h : ((Nat.lcm i j : ℕ) : ℤ) * (Nat.gcd i j : ℤ) = (i : ℤ) * j := by
          rw [mul_comm]; exact_mod_cast Nat.gcd_mul_lcm i j
        linear_combination (coeff a i * coeff b j) * h

theorem ghost_zero : ghost 0 = 0 := by
  funext n; simp [ghost_apply, coeff_zero]

theorem ghost_one : ghost 1 = 1 := by
  funext n
  rw [ghost_apply, Finset.sum_eq_single 1]
  · simp [coeff_one]
  · intro d _ hd; simp [coeff_one, hd]
  · intro h; exact absurd (Nat.one_mem_divisors.2 n.ne_zero) h

theorem ghost_add (a b : R_220) : ghost (a + b) = ghost a + ghost b := by
  funext n; simp [ghost_apply, coeff_add, mul_add, Finset.sum_add_distrib]

theorem ghost_neg (a : R_220) : ghost (-a) = -ghost a := by
  funext n; simp [ghost_apply, coeff_neg]

theorem ghost_sub (a b : R_220) : ghost (a - b) = ghost a - ghost b := by
  funext n; simp [ghost_apply, coeff_sub, mul_sub]

theorem ghost_nsmul (m : ℕ) (a : R_220) : ghost (m • a) = m • ghost a := by
  funext n; simp [ghost_apply, coeff_nsmul, Finset.mul_sum, mul_left_comm]

theorem ghost_zsmul (m : ℤ) (a : R_220) : ghost (m • a) = m • ghost a := by
  funext n; simp [ghost_apply, coeff_zsmul, Finset.mul_sum, mul_left_comm]

theorem ghost_natCast (m : ℕ) : ghost (m : R_220) = m := by
  funext n
  rw [ghost_apply, Finset.sum_eq_single 1]
  · simp [coeff_natCast]
  · intro d _ hd; simp [coeff_natCast, hd]
  · intro h; exact absurd (Nat.one_mem_divisors.2 n.ne_zero) h

theorem ghost_intCast (m : ℤ) : ghost (m : R_220) = m := by
  funext n
  change _ = m
  rw [ghost_apply, Finset.sum_eq_single 1]
  · simp [coeff_intCast]
  · intro d _ hd; simp [coeff_intCast, hd]
  · intro h; exact absurd (Nat.one_mem_divisors.2 n.ne_zero) h

theorem ghost_npow (a : R_220) (m : ℕ) : ghost (a ^ m) = ghost a ^ m := by
  induction m with
  | zero => change ghost 1 = _; rw [pow_zero]; exact ghost_one
  | succ m ih =>
    change ghost (npowRec m a * a) = _
    rw [ghost_mul, pow_succ]
    exact congrArg (· * ghost a) ih

/-- The ghost map is injective: `ℤ` is torsion-free, and `ghost a n` is `n · a_n` plus terms in
the `a_d`, `d` a proper divisor of `n` (Varadarajan–Wehrhahn, Prop. 4.2(i)). -/
theorem ghost_injective : Function.Injective ghost := by
  intro a b hab
  refine ext_coeff fun k ↦ ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [coeff_zero_index, coeff_zero_index]
    · have h : ∑ d ∈ k.divisors, (d : ℤ) * coeff a d = ∑ d ∈ k.divisors, (d : ℤ) * coeff b d :=
        congrFun hab ⟨k, hk⟩
      rw [← Nat.insert_self_properDivisors hk.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
        Finset.sum_insert Nat.self_notMem_properDivisors, add_comm, add_comm (_ * coeff b k)] at h
      have hp : ∑ d ∈ k.properDivisors, (d : ℤ) * coeff a d =
          ∑ d ∈ k.properDivisors, (d : ℤ) * coeff b d :=
        Finset.sum_congr rfl fun d hd ↦ by rw [ih d (Nat.mem_properDivisors.1 hd).2]
      rw [hp] at h
      exact mul_left_cancel₀ (by exact_mod_cast hk.ne') (add_left_cancel h)

instance : CommRing R_220 :=
  ghost_injective.commRing ghost ghost_zero ghost_one ghost_add ghost_mul ghost_neg ghost_sub
    ghost_nsmul ghost_zsmul ghost_npow ghost_natCast ghost_intCast

/-- The ghost map as a ring embedding `R_220 →+* ∏_{ℕ+} ℤ`. -/
def ghostHom : R_220 →+* (ℕ+ → ℤ) where
  toFun := ghost
  map_one' := ghost_one
  map_mul' := ghost_mul
  map_zero' := ghost_zero
  map_add' := ghost_add

theorem ghostHom_apply (a : R_220) : ghostHom a = ghost a := rfl

theorem ghostHom_injective : Function.Injective ghostHom := ghost_injective

/-- The `n`-th ghost coordinate, a ring hom `R_220 →+* ℤ`. -/
def ψ (n : ℕ+) : R_220 →+* ℤ := (Pi.evalRingHom (fun _ : ℕ+ ↦ ℤ) n).comp ghostHom

theorem ψ_apply (n : ℕ+) (a : R_220) : ψ n a = ghost a n := rfl

theorem eq_of_ψ_eq {a b : R_220} (h : ∀ n, ψ n a = ψ n b) : a = b :=
  ghost_injective (funext h)

theorem eq_zero_of_ψ {a : R_220} (h : ∀ n, ψ n a = 0) : a = 0 :=
  eq_of_ψ_eq fun n ↦ by rw [h, map_zero]

/-- `e k`, the sequence with a single `1` in position `k` (`e 0 = 0`). -/
def e (k : ℕ) : R_220 := fun n ↦ if (n : ℕ) = k then 1 else 0

theorem coeff_e (k i : ℕ) (hk : 0 < k) : coeff (e k) i = if i = k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [coeff, hk.ne]
  · simp only [coeff, hi, ↓reduceDIte]; rfl

/-- `ψ n (e k) = k` if `k ∣ n`, and `0` otherwise. -/
theorem ψ_e (n : ℕ+) {k : ℕ} (hk : 0 < k) : ψ n (e k) = if k ∣ (n : ℕ) then (k : ℤ) else 0 := by
  rw [ψ_apply, ghost_apply]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · simp [coeff_e k k hk]
    · intro d _ hd; simp [coeff_e k d hk, hd]
    · intro h; exact absurd (Nat.mem_divisors.2 ⟨hkn, n.ne_zero⟩) h
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [coeff_e k d hk, ite_eq_right, mul_zero]
    rintro rfl
    exact hkn (Nat.dvd_of_mem_divisors hd)

theorem ψ_surjective (n : ℕ+) : Function.Surjective (ψ n) :=
  fun m ↦ ⟨m, by simp⟩

/-- `ψ 1` is the first coefficient. -/
theorem ψ_one_apply (a : R_220) : ψ 1 a = coeff a 1 := by
  simp [ψ_apply, ghost_apply]

/-- Ghost coordinates are congruent along prime steps: if `p` is prime and `p ∣ n`, then
`ψ (n / p) a ≡ ψ n a (mod p)`, since every divisor of `n` that does not divide `n / p` is a
multiple of `p`. -/
theorem ψ_sub_ψ_div_dvd (a : R_220) {p : ℕ} (hp : p.Prime) {n m : ℕ+} (hnm : (n : ℕ) = p * m) :
    (p : ℤ) ∣ ψ n a - ψ m a := by
  rw [ψ_apply, ψ_apply, ghost_apply, ghost_apply, hnm]
  have hsub : (m : ℕ).divisors ⊆ (p * m).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_ne_zero hp.ne_zero m.ne_zero) (dvd_mul_left _ _)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.dvd_sum fun d hd ↦ ?_
  obtain ⟨hdn, hdm⟩ := Finset.mem_sdiff.1 hd
  have hpd : p ∣ d := by
    by_contra hpd
    exact hdm (Nat.mem_divisors.2 ⟨((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
      hpd)).dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hdn)), m.ne_zero⟩)
  exact Dvd.dvd.mul_right (by exact_mod_cast hpd) _

/-- A divisor of `2m` that does not divide `m` is a multiple of `4`, when `m` is even. -/
theorem four_dvd_of_dvd_two_mul {d m : ℕ} (hm : 2 ∣ m) (hd : d ∣ 2 * m) (hdm : ¬ d ∣ m) :
    4 ∣ d := by
  rcases Nat.even_or_odd d with ⟨d', rfl⟩ | hodd
  · rw [← two_mul] at hd hdm ⊢
    have hd' : d' ∣ m := (Nat.mul_dvd_mul_iff_left two_pos).mp hd
    rcases Nat.even_or_odd d' with ⟨d'', rfl⟩ | hodd'
    · rw [← two_mul, ← mul_assoc]; exact dvd_mul_right _ _
    · obtain ⟨k, rfl⟩ := hm
      have : d' ∣ k := (Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.coprime_two_right.mpr hodd') hd')
      exact absurd (Nat.mul_dvd_mul_left 2 this) hdm
  · exact absurd (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hodd) hd) hdm

/-- The `2`-adic refinement of `ψ_sub_ψ_div_dvd`: if `m` is even, `ψ (2m) ≡ ψ m (mod 4)`. -/
theorem ψ_sub_ψ_dvd_four (a : R_220) {n m : ℕ+} (hnm : (n : ℕ) = 2 * m) (hm : 2 ∣ (m : ℕ)) :
    (4 : ℤ) ∣ ψ n a - ψ m a := by
  rw [ψ_apply, ψ_apply, ghost_apply, ghost_apply, hnm]
  have hsub : (m : ℕ).divisors ⊆ (2 * (m : ℕ)).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_ne_zero two_ne_zero m.ne_zero) (dvd_mul_left _ _)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.dvd_sum fun d hd ↦ ?_
  obtain ⟨hdn, hdm⟩ := Finset.mem_sdiff.1 hd
  have h4 : 4 ∣ d := four_dvd_of_dvd_two_mul hm (Nat.dvd_of_mem_divisors hdn)
    fun h ↦ hdm (Nat.mem_divisors.2 ⟨h, m.ne_zero⟩)
  exact Dvd.dvd.mul_right (by exact_mod_cast h4) _

/-- A divisor of `p m` that does not divide `m` carries the full `p`-part of `p m`. -/
theorem pow_succ_dvd_of_dvd_mul {p d m k : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (hm : p ^ k ∣ m)
    (hd : d ∣ p * m) (hdm : ¬ d ∣ m) : p ^ (k + 1) ∣ d := by
  have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm0
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hpm hd
  rw [hp.pow_dvd_iff_le_factorization hd0]
  by_contra hlt
  apply hdm
  refine (Nat.factorization_le_iff_dvd hd0 hm0).1 (Finsupp.le_def.2 fun r ↦ ?_)
  have h1 := Finsupp.le_def.1 ((Nat.factorization_le_iff_dvd hd0 hpm).2 hd) r
  rw [Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply, hp.factorization] at h1
  by_cases hr : r = p
  · subst hr
    have := (hp.pow_dvd_iff_le_factorization hm0).1 hm
    omega
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hr)] at h1
    omega

/-- **The ghost congruence `ψ_{pm} ≡ ψ_m (mod p^{v_p(pm)})`**: if `p^k ∣ m` then
`p^{k+1} ∣ ψ (p m) − ψ m`. -/
theorem ψ_sub_ψ_dvd_pow (a : R_220) {p k : ℕ} (hp : p.Prime) {n m : ℕ+}
    (hnm : (n : ℕ) = p * m) (hm : p ^ k ∣ (m : ℕ)) :
    (p : ℤ) ^ (k + 1) ∣ ψ n a - ψ m a := by
  rw [ψ_apply, ψ_apply, ghost_apply, ghost_apply, hnm]
  have hsub : (m : ℕ).divisors ⊆ (p * (m : ℕ)).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_ne_zero hp.ne_zero m.ne_zero) (dvd_mul_left _ _)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.dvd_sum fun d hd ↦ ?_
  obtain ⟨hdn, hdm⟩ := Finset.mem_sdiff.1 hd
  have h := pow_succ_dvd_of_dvd_mul hp m.ne_zero hm (Nat.dvd_of_mem_divisors hdn)
    fun h ↦ hdm (Nat.mem_divisors.2 ⟨h, m.ne_zero⟩)
  exact Dvd.dvd.mul_right (by exact_mod_cast h) _

/-- Along the powers of a prime: `q^j ∣ ψ (q^l) − ψ (q^j)` for `j ≤ l`. -/
theorem ψ_prime_pow_congr (a : R_220) {q : ℕ+} (hp : (q : ℕ).Prime) {j l : ℕ} (h : j ≤ l) :
    ((q : ℕ) : ℤ) ^ j ∣ ψ (q ^ l) a - ψ (q ^ j) a := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l hjl ih =>
    have hstep := ψ_sub_ψ_dvd_pow a (k := l) hp (n := q ^ (l + 1)) (m := q ^ l)
      (by rw [pow_succ, mul_comm, PNat.mul_coe, PNat.pow_coe]) (by simp only [PNat.pow_coe, dvd_rfl])
    have : ((q : ℕ) : ℤ) ^ j ∣ ((q : ℕ) : ℤ) ^ (l + 1) := pow_dvd_pow _ (by omega)
    have := dvd_add (this.trans hstep) ih
    rwa [sub_add_sub_cancel] at this

end R_220

instance : Nontrivial R_220 :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg (R_220.ψ 1) h⟩⟩

attribute [dart_ring] R_220

end DartLean
