module

public import DartLean.Slop.Rings.R_100209.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingTheorems.T_58
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # A hereditary ring whose adic completion is not semihereditary

Let `pₙ` be the `n`-th prime and
`R = {s ∈ ∏ₙ ℤ_(pₙ) : s is eventually constant}` (all coordinates inside `ℚ`, so the eventual
value is a rational number; every rational lies in `ℤ_(pₙ)` for `n ≫ 0`).

* **`R` is hereditary** (`P_70_R`).  Every localization is `ℤ_(pₙ)` or `ℚ` (the germ ring at `∞` is
  the *field* `ℚ`, which is exactly what fails for DART's `R_168`, eventually constant sequences
  in `ℤ`).  Concretely, for an ideal `J`: either some `s ∈ J` has nonzero eventual value `c`, and
  then (as `c` is a unit of `ℤ_(pₙ)` for `n ≫ 0`) `J` contains the idempotent `f = 1_{[N, ∞)}`;
  or all elements of `J` are eventually `0` and we put `f = 0`.  Either way `(1 - f) x` is finitely
  supported for `x ∈ J`, and with `aₙ` an element of `J`'s `n`-th coordinate of minimal
  `pₙ`-adic valuation, `x ↦ (f x, (((1-f)x)ₙ / aₙ)ₙ)` splits
  `(fR) ⊕ ⨁ₙ R → J`.  So `J` is projective.
* **Its completion along `I = (pₙ eₙ : n)` is not semihereditary** (`not_P_71_completion`): with
  `P = lim Σ_{i even} pᵢⁱ eᵢ`, `Q = lim Σ_{i odd} pᵢⁱ eᵢ` one has `Q P = 0`, but no `u` with
  `u P = P`, `Q u = 0`: reading at level `i + 1`, coordinate `i`, the eventual value `c` of a level-1
  representative of `u` would be `≡ 1 (mod pᵢ)` for all large even `i` and `≡ 0 (mod pᵢ)` for all
  large odd `i`, impossible for a rational number.  (The valuations `v_{pᵢ}` of elements of the
  completion can grow along any sequence; the ultrafilter-local rings of the completion are
  valuation rings of infinite rank.)

This refutes `MP_13 P_70` (hereditary).  It also re-refutes `MP_13 P_71` from a base that is
hereditary, not just semihereditary. -/

noncomputable section

namespace DartLean

namespace R_100210

/-! ### The primes and the local rings `ℤ_(p) ⊆ ℚ` -/

/-- The `n`-th prime. -/
def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime n

theorem pr_prime (n : ℕ) : (pr n).Prime := Nat.prime_nth_prime n

theorem le_pr (n : ℕ) : n ≤ pr n := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n

/-- `q ∈ ℤ_(p)`. -/
def InA (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

variable {p : ℕ}

theorem inA_add (hp : p.Prime) {q r : ℚ} (hq : InA p q) (hr : InA p r) : InA p (q + r) :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd q r))).elim hq hr

theorem inA_mul (hp : p.Prime) {q r : ℚ} (hq : InA p q) (hr : InA p r) : InA p (q * r) :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd q r))).elim hq hr

theorem inA_neg {q : ℚ} (hq : InA p q) : InA p (-q) := by simpa [InA] using hq

theorem inA_intCast (hp : p.Prime) (z : ℤ) : InA p z := by
  simp [InA, hp.ne_one]

theorem inA_zero (hp : p.Prime) : InA p 0 := by simpa using inA_intCast hp 0

theorem inA_one (hp : p.Prime) : InA p 1 := by simpa using inA_intCast hp 1

theorem inA_iff (hp : p.Prime) {q : ℚ} (_hq : q ≠ 0) : InA p q ↔ 0 ≤ padicValRat p q := by
  have := Fact.mk hp
  rw [padicValRat_def, InA]
  constructor
  · intro h
    rw [multiplicity_eq_zero_of_not_dvd h]
    simp [padicValInt]
  · intro h hd
    have hnum : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hn
      have h2 := Nat.dvd_gcd h1 hd
      rw [q.reduced.gcd_eq_one] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    rw [padicValInt.eq_zero_of_not_dvd hnum] at h
    have := one_le_multiplicity_of_dvd q.den_nz hd
    omega

/-- If `q ≠ 0` and `q ∈ p ℤ_(p)` then `p ≤ |num q|`. -/
theorem le_natAbs_num (hp : p.Prime) {q : ℚ} (hq0 : q ≠ 0) (hq : InA p q) (hqp : InA p (q / p)) :
    p ≤ q.num.natAbs := by
  have := Fact.mk hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 := (inA_iff hp (div_ne_zero hq0 hp0)).mp hqp
  rw [padicValRat.div hq0 hp0, padicValRat.self hp.one_lt] at h1
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hq] at h1
  have h2 : 1 ≤ padicValInt p q.num := by omega
  have h3 : (p : ℤ) ^ 1 ∣ q.num := (padicValInt_dvd_iff 1 q.num).mpr (Or.inr h2)
  have h4 : p ∣ q.num.natAbs := Int.natCast_dvd.mp (by simpa using h3)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0)) h4

/-! ### The ring `R` -/

/-- Eventually constant sequences with `sₙ ∈ ℤ_(pₙ)`. -/
def Rsub : Subring (ℕ → ℚ) where
  carrier := {s | (∀ n, InA (pr n) (s n)) ∧ ∃ c N, ∀ n, N ≤ n → s n = c}
  mul_mem' {a b} ha hb := ⟨fun n => inA_mul (pr_prime n) (ha.1 n) (hb.1 n), by
    obtain ⟨c, N, hN⟩ := ha.2
    obtain ⟨d, M, hM⟩ := hb.2
    exact ⟨c * d, max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩⟩
  one_mem' := ⟨fun n => inA_one (pr_prime n), 1, 0, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨fun n => inA_add (pr_prime n) (ha.1 n) (hb.1 n), by
    obtain ⟨c, N, hN⟩ := ha.2
    obtain ⟨d, M, hM⟩ := hb.2
    exact ⟨c + d, max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩⟩
  zero_mem' := ⟨fun n => inA_zero (pr_prime n), 0, 0, fun _ _ => rfl⟩
  neg_mem' {a} ha := ⟨fun n => inA_neg (ha.1 n), by
    obtain ⟨c, N, hN⟩ := ha.2
    exact ⟨-c, N, fun n hn => by simp [hN n hn]⟩⟩

/-- The ring `R`. -/
abbrev R : Type := ↥Rsub

@[simp] theorem mul_apply (a b : R) (n : ℕ) : (a * b).val n = a.val n * b.val n := rfl
@[simp] theorem add_apply (a b : R) (n : ℕ) : (a + b).val n = a.val n + b.val n := rfl
@[simp] theorem sub_apply (a b : R) (n : ℕ) : (a - b).val n = a.val n - b.val n := rfl
@[simp] theorem one_apply (n : ℕ) : (1 : R).val n = 1 := rfl
@[simp] theorem zero_apply (n : ℕ) : (0 : R).val n = 0 := rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → R) (n : ℕ) :
    (∑ i ∈ s, f i).val n = ∑ i ∈ s, (f i).val n :=
  map_sum ((Pi.evalRingHom (fun _ : ℕ => ℚ) n).comp Rsub.subtype) f s

theorem ext' {a b : R} (h : ∀ n, a.val n = b.val n) : a = b := Subtype.ext (funext h)

/-- The element with `q` at coordinate `n` and `0` elsewhere. -/
def sing (n : ℕ) (q : ℚ) (hq : InA (pr n) q) : R :=
  ⟨Pi.single n q, fun m => by
    by_cases h : m = n
    · subst h; simpa using hq
    · simpa [h] using inA_zero (pr_prime m), 0, n + 1, fun m hm => by
      simp [show m ≠ n by omega]⟩

theorem sing_apply (n : ℕ) (q : ℚ) (hq : InA (pr n) q) (m : ℕ) :
    (sing n q hq).val m = if m = n then q else 0 := by
  simp [sing, Pi.single_apply]

theorem sing_zero_apply (n m : ℕ) : (sing n 0 (inA_zero (pr_prime n))).val m = 0 := by
  simp [sing_apply]

/-! ### `R` is hereditary -/

/-- A generator of the `n`-th coordinate of an ideal: an element of minimal valuation. -/
theorem exists_gen (J : Ideal R) (n : ℕ) : ∃ a : ℚ, ∃ ha : InA (pr n) a, sing n a ha ∈ J ∧
    ∀ x ∈ J, InA (pr n) (x.val n / a) ∧ x.val n / a * a = x.val n := by
  have hp := pr_prime n
  by_cases h : ∃ x ∈ J, x.val n ≠ 0
  · have hex : ∃ k : ℕ, ∃ x ∈ J, x.val n ≠ 0 ∧ padicValRat (pr n) (x.val n) = k := by
      obtain ⟨x, hx, hx0⟩ := h
      have := (inA_iff hp hx0).mp (x.property.1 n)
      exact ⟨(padicValRat (pr n) (x.val n)).toNat, x, hx, hx0, (Int.toNat_of_nonneg this).symm⟩
    classical
    obtain ⟨y, hy, hy0, hyv⟩ := Nat.find_spec hex
    refine ⟨y.val n, y.property.1 n, ?_, fun x hx => ?_⟩
    · have : sing n (y.val n) (y.property.1 n) = sing n 1 (inA_one hp) * y := ext' fun m => by
        by_cases hm : m = n <;> simp [sing_apply, hm]
      rw [this]; exact J.mul_mem_left _ hy
    · by_cases hx0 : x.val n = 0
      · simp [hx0, inA_zero hp]
      · refine ⟨(inA_iff hp (div_ne_zero hx0 hy0)).mpr ?_, div_mul_cancel₀ _ hy0⟩
        have := Fact.mk hp
        rw [padicValRat.div hx0 hy0, hyv]
        have hxv := (inA_iff hp hx0).mp (x.property.1 n)
        have hmin := Nat.find_min' hex ⟨x, hx, hx0, (Int.toNat_of_nonneg hxv).symm⟩
        omega
  · push Not at h
    refine ⟨0, inA_zero hp, ?_, fun x hx => ?_⟩
    · have : sing n 0 (inA_zero hp) = 0 := ext' fun m => sing_zero_apply n m
      rw [this]; exact J.zero_mem
    · simp [h x hx, inA_zero hp]

/-- The idempotent part of an ideal. -/
theorem exists_idem (J : Ideal R) : ∃ F : R, F ∈ J ∧ F * F = F ∧
    ∀ x ∈ J, ∃ M, ∀ k, M ≤ k → ((1 - F) * x).val k = 0 := by
  by_cases hA : ∃ s ∈ J, ∃ c N, c ≠ 0 ∧ ∀ n, N ≤ n → s.val n = c
  · obtain ⟨s, hs, c, N, hc, hN⟩ := hA
    set N' := max N (c.num.natAbs + 1) with hN'
    have hinv : ∀ n, N' ≤ n → InA (pr n) c⁻¹ := fun n hn => by
      have hp := pr_prime n
      have := Fact.mk hp
      rw [inA_iff hp (inv_ne_zero hc), padicValRat.inv, padicValRat_def]
      have hnd : ¬ ((pr n : ℤ) ∣ c.num) := fun hd => by
        have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc))
          (Int.natCast_dvd.mp hd)
        have h2 := le_pr n
        have h3 : c.num.natAbs + 1 ≤ N' := le_max_right _ _
        omega
      rw [padicValInt.eq_zero_of_not_dvd hnd]
      simp
    let u : R := ⟨fun n => if N' ≤ n then c⁻¹ else 0, fun n => by
      by_cases h : N' ≤ n
      · simpa [h] using hinv n h
      · simpa [h] using inA_zero (pr_prime n), c⁻¹, N', fun n hn => by simp [hn]⟩
    have hF : ∀ n, (u * s).val n = if N' ≤ n then 1 else 0 := fun n => by
      by_cases h : N' ≤ n
      · simp only [mul_apply, u, h, ite_true]
        rw [hN n (le_trans (le_max_left _ _) h), inv_mul_cancel₀ hc]
      · simp [u, h]
    refine ⟨u * s, J.mul_mem_left _ hs, ext' fun n => ?_, fun x _ => ⟨N', fun k hk => ?_⟩⟩
    · rw [mul_apply, hF]; split_ifs <;> simp
    · rw [mul_apply, sub_apply, one_apply, hF, ite_eq_left hk]; ring
  · refine ⟨0, J.zero_mem, by simp, fun x hx => ?_⟩
    obtain ⟨c, N, hN⟩ := x.property.2
    have hc : c = 0 := by
      by_contra hc
      exact hA ⟨x, hx, c, N, hc, hN⟩
    exact ⟨N, fun k hk => by simp [hN k hk, hc]⟩

/-- **`R` is hereditary**: every ideal is projective. -/
theorem P_70_R : P_70.left R := by
  intro J
  classical
  obtain ⟨F, hFJ, hFF, htail⟩ := exists_idem J
  choose a ha hsing hdiv using exists_gen J
  have hmemJ : ∀ x : J, ((1 - F) * x : R) ∈ J := fun x => J.mul_mem_left _ x.property
  let φ : ℕ → J → R := fun n x => sing n (((1 - F) * x : R).val n / a n) (hdiv n _ (hmemJ x)).1
  have φ_apply : ∀ n x m, (φ n x).val m = if m = n then ((1 - F) * x : R).val n / a n else 0 :=
    fun n x m => sing_apply _ _ _ _
  have φ_tail : ∀ x : J, ∀ M, (∀ k, M ≤ k → ((1 - F) * x : R).val k = 0) → ∀ n, M ≤ n →
      φ n x = 0 := fun x M hM n hn => ext' fun m => by
    rw [φ_apply]; split_ifs <;> simp [hM n hn]
  let co : J → Option ℕ → R := fun x o => o.elim (F * x) (fun n => φ n x)
  have hfin : ∀ x : J, (Function.support (co x)).Finite := by
    intro x
    obtain ⟨M, hM⟩ := htail x x.property
    refine Set.Finite.subset
      ((insert none ((Finset.range M).image some) : Finset (Option ℕ)).finite_toSet) ?_
    intro o ho
    rcases o with _ | n
    · simp
    · by_cases hn : n < M
      · simp [hn]
      · exact absurd (φ_tail x M hM n (by omega)) ho
  let i : J →ₗ[R] (Option ℕ →₀ R) :=
    { toFun := fun x => Finsupp.ofSupportFinite (co x) (hfin x)
      map_add' := fun x y => by
        ext o : 1
        rcases o with _ | n
        · simp [co, Finsupp.ofSupportFinite_coe, mul_add]
        · simp only [Finsupp.ofSupportFinite_coe, Finsupp.coe_add, Pi.add_apply, co,
            Option.elim_some]
          exact ext' fun m => by
            simp only [φ_apply, add_apply]; split_ifs <;> simp; ring
      map_smul' := fun r x => by
        ext o : 1
        rcases o with _ | n
        · simp [co, Finsupp.ofSupportFinite_coe]; ring
        · simp only [Finsupp.ofSupportFinite_coe, Finsupp.coe_smul, Pi.smul_apply, co,
            Option.elim_some, RingHom.id_apply, smul_eq_mul]
          exact ext' fun m => by
            simp only [φ_apply, mul_apply, SetLike.val_smul, smul_eq_mul]
            split_ifs with hm
            · subst hm; ring
            · simp }
  let gen : Option ℕ → J := fun o => o.elim ⟨F, hFJ⟩ (fun n => ⟨sing n (a n) (ha n), hsing n⟩)
  refine Module.Projective.of_split i (Finsupp.linearCombination R gen) (LinearMap.ext fun x => ?_)
  obtain ⟨M, hM⟩ := htail x x.property
  have hix : i x = Finsupp.single none (F * x) +
      ∑ n ∈ Finset.range M, Finsupp.single (some n) (φ n x) := by
    ext o : 1
    rcases o with _ | k
    · simp [i, co, Finsupp.ofSupportFinite_coe]
    · simp only [i, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.ofSupportFinite_coe, co,
        Option.elim_some, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq,
        ite_false, zero_add, Finsupp.finsetSum_apply, Option.some.injEq]
      rw [Finset.sum_ite_eq']
      split_ifs with hk
      · rfl
      · exact φ_tail x M hM k (by simpa using hk)
  apply Subtype.ext
  rw [LinearMap.comp_apply, hix, map_add, map_sum]
  simp only [Finsupp.linearCombination_single, LinearMap.id_apply]
  refine ext' fun m => ?_
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, gen,
    Option.elim_none, Option.elim_some, add_apply, sum_apply, mul_apply, φ_apply, sing_apply,
    ite_mul, zero_mul]
  have hFm : F.val m * F.val m = F.val m := by rw [← mul_apply, hFF]
  have hd := (hdiv m _ (hmemJ x)).2
  simp only [mul_apply, sub_apply, one_apply] at hd
  rw [Finset.sum_ite_eq]
  simp only [ite_true, Finset.mem_range, sub_apply, one_apply]
  split_ifs with hm
  · rw [hd]; linear_combination (x.val.val m) * hFm
  · have := hM m (by omega)
    rw [mul_apply, sub_apply, one_apply] at this
    linear_combination (x.val.val m) * hFm - this

/-! ### The completion along `I = (pₙ eₙ)` -/

theorem inA_natCast (n : ℕ) (m : ℕ) : InA (pr n) (m : ℚ) := by
  simpa using inA_intCast (pr_prime n) m

/-- `pₙ eₙ`. -/
def gI (n : ℕ) : R := sing n (pr n) (inA_natCast n _)

/-- `I = (pₙ eₙ : n ∈ ℕ)`. -/
def I : Ideal R := Ideal.span (Set.range gI)

/-- The elements divisible by `pₙᵏ` in every coordinate. -/
def D (k : ℕ) : Ideal R where
  carrier := {s | ∀ n, InA (pr n) (s.val n / (pr n : ℚ) ^ k)}
  add_mem' {a b} ha hb n := by
    simpa [add_div] using inA_add (pr_prime n) (ha n) (hb n)
  zero_mem' n := by simpa using inA_zero (pr_prime n)
  smul_mem' r {a} ha n := by
    simpa [mul_div_assoc] using inA_mul (pr_prime n) (r.property.1 n) (ha n)

theorem pr_ne_zero (n : ℕ) : (pr n : ℚ) ≠ 0 := by exact_mod_cast (pr_prime n).ne_zero

theorem D_mul {a b : ℕ} {x y : R} (hx : x ∈ D a) (hy : y ∈ D b) : x * y ∈ D (a + b) := by
  intro n
  have : (x * y).val n / (pr n : ℚ) ^ (a + b) =
      (x.val n / (pr n : ℚ) ^ a) * (y.val n / (pr n : ℚ) ^ b) := by
    rw [mul_apply, pow_add]; field_simp
  rw [this]; exact inA_mul (pr_prime n) (hx n) (hy n)

theorem I_le_D1 : I ≤ D 1 := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩ m
  by_cases h : m = n
  · subst h
    simp only [gI, sing_apply, ite_true, pow_one]
    rw [div_self (pr_ne_zero _)]; exact inA_one (pr_prime _)
  · simp [gI, sing_apply, h, inA_zero (pr_prime m)]

theorem pow_le_D (k : ℕ) : I ^ k ≤ D k := by
  induction k with
  | zero => intro x _ n; simpa using x.property.1 n
  | succ k ih =>
    rw [pow_succ]
    exact Ideal.mul_le.mpr fun x hx y hy => D_mul (ih hx) (I_le_D1 hy)

theorem not_inA_inv (n : ℕ) : ¬ InA (pr n) (1 / (pr n : ℚ)) := by
  simp [InA, (pr_prime n).ne_zero]

theorem I_ne_top : I ≠ ⊤ := fun h => by
  have : (1 : R) ∈ D 1 := I_le_D1 (h ▸ Submodule.mem_top)
  exact not_inA_inv 0 (by simpa using this 0)

theorem gI_pow (n k : ℕ) (hk : 1 ≤ k) : (gI n ^ k).val = Pi.single n ((pr n : ℚ) ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simp [gI, sing]
  | succ k hk ih =>
    rw [pow_succ]
    funext m
    change (gI n ^ k).val m * (gI n).val m = _
    rw [ih]
    by_cases h : m = n
    · subst h; simp [gI, sing, pow_succ]
    · simp [gI, sing, h]

/-- The sequence `Σ_{i < m, E i} pᵢⁱ eᵢ`. -/
def trunc (E : ℕ → Prop) [DecidablePred E] (m : ℕ) : R :=
  ⟨fun i => if i < m ∧ E i then (pr i : ℚ) ^ i else 0, fun i => by
    dsimp only
    split_ifs
    · simpa using inA_natCast i (pr i ^ i)
    · exact inA_zero (pr_prime i), 0, m, fun i hi => by simp [show ¬ i < m by omega]⟩

theorem trunc_apply (E : ℕ → Prop) [DecidablePred E] (m i : ℕ) :
    (trunc E m).val i = if i < m ∧ E i then (pr i : ℚ) ^ i else 0 := rfl

theorem trunc_step (E : ℕ → Prop) [DecidablePred E] (m : ℕ) :
    trunc E m - trunc E (m + 1) ∈ I ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have key : ∀ i, (trunc E m - trunc E (m + 1)).val i =
      if E m then -(gI m ^ m).val i else 0 := fun i => by
    rw [sub_apply, trunc_apply, trunc_apply, gI_pow m m hm0]
    by_cases hi : i = m
    · subst hi; by_cases hE : E i <;> simp [hE]
    · have : i < m ↔ i < m + 1 := by omega
      simp [hi, this]
  by_cases hE : E m
  · have : trunc E m - trunc E (m + 1) = -(gI m ^ m) :=
      ext' fun i => by rw [key, ite_eq_left hE]; rfl
    rw [this]
    exact neg_mem (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self m)) m)
  · have : trunc E m - trunc E (m + 1) = 0 := ext' fun i => by rw [key, ite_eq_right hE]; rfl
    rw [this]; exact zero_mem _

/-- `lim_m Σ_{i < m, E i} pᵢⁱ eᵢ ∈ R̂`. -/
def lim (E : ℕ → Prop) [DecidablePred E] : AdicCompletion I R :=
  AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ (trunc E) fun m => by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]; exact trunc_step E m)

theorem mk_mul (s t : AdicCompletion.AdicCauchySequence I R) :
    AdicCompletion.mk _ _ s * AdicCompletion.mk _ _ t = AdicCompletion.mk _ _ (s * t) := rfl

/-- Reading an equality of `R̂` at level `n`, coordinate `i`. -/
theorem coord_of_eq {s t : AdicCompletion.AdicCauchySequence I R}
    (h : AdicCompletion.mk _ _ s = AdicCompletion.mk _ _ t) (n i : ℕ) :
    InA (pr i) (((s.val n).val i - (t.val n).val i) / (pr i : ℚ) ^ n) := by
  have := congrArg (AdicCompletion.evalₐ I n) h
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.eq] at this
  simpa using pow_le_D n this i

/-- Level `1` and level `n` of a Cauchy sequence agree modulo `pᵢ` at coordinate `i`. -/
theorem coord_level (s : AdicCompletion.AdicCauchySequence I R) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    InA (pr i) (((s.val 1).val i - (s.val n).val i) / (pr i : ℚ)) := by
  have := s.property hn
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at this
  simpa using pow_le_D 1 this i

theorem alg_odd {p a : ℚ} (hp : p ≠ 0) (i : ℕ) : (p ^ i * a - 0) / p ^ (i + 1) = a / p := by
  field_simp; ring

theorem alg_even {p a : ℚ} (hp : p ≠ 0) (i : ℕ) :
    (a * p ^ i - p ^ i) / p ^ (i + 1) = (a - 1) / p := by
  field_simp; ring

/-- **The completion is not Rickart**: `(P)` with `P = lim Σ_{i even} pᵢⁱ eᵢ` does not split. -/
theorem not_split : ¬ ∀ f : AdicCompletion I R,
    ∃ u, u * f = f ∧ ∀ g, g * f = 0 → g * u = 0 := by
  intro h
  obtain ⟨u, hu1, hu2⟩ := h (lim Even)
  have hQP : lim (fun i => ¬ Even i) * lim Even = 0 := by
    rw [lim, lim, mk_mul, ← map_zero (AdicCompletion.mk I R)]
    congr 1
    refine Subtype.ext (funext fun n => ext' fun i => ?_)
    change (trunc _ n).val i * (trunc _ n).val i = 0
    rw [trunc_apply, trunc_apply]
    split_ifs <;> simp_all
  have hu2 := hu2 _ hQP
  obtain ⟨su, rfl⟩ := AdicCompletion.mk_surjective I R u
  obtain ⟨c, N, hN⟩ := (su.val 1).property.2
  rw [lim, mk_mul] at hu1
  rw [lim, mk_mul, ← map_zero (AdicCompletion.mk I R)] at hu2
  have hodd : ∀ i, N ≤ i → ¬ Even i → InA (pr i) (c / pr i) := by
    intro i hi hi'
    have key := coord_of_eq hu2 (i + 1) i
    have hl := coord_level su (n := i + 1) (by omega) i
    change InA (pr i) (((trunc _ (i + 1)).val i * (su.val (i + 1)).val i - 0) / (pr i : ℚ) ^ (i + 1))
      at key
    rw [trunc_apply, ite_eq_left ⟨by omega, hi'⟩, alg_odd (pr_ne_zero i)] at key
    have := inA_add (pr_prime i) hl key
    rwa [← add_div, sub_add_cancel, hN i hi] at this
  have heven : ∀ i, N ≤ i → Even i → InA (pr i) ((c - 1) / pr i) := by
    intro i hi hi'
    have key := coord_of_eq hu1 (i + 1) i
    have hl := coord_level su (n := i + 1) (by omega) i
    change InA (pr i) (((su.val (i + 1)).val i * (trunc _ (i + 1)).val i - (trunc _ (i + 1)).val i) /
      (pr i : ℚ) ^ (i + 1)) at key
    rw [trunc_apply, ite_eq_left ⟨by omega, hi'⟩, alg_even (pr_ne_zero i)] at key
    have := inA_add (pr_prime i) hl key
    rwa [← add_div, sub_add_sub_cancel, hN i hi] at this
  have hc : c = 0 := by
    by_contra hc
    set i := 2 * (N + c.num.natAbs + 1) + 1
    have h1 := hodd i (by omega) (by rw [Nat.not_even_iff_odd]; exact ⟨_, rfl⟩)
    have h2 : InA (pr i) c := by rw [← hN i (by omega)]; exact (su.val 1).property.1 i
    have h3 := le_natAbs_num (pr_prime i) hc h2 h1
    have h4 := le_pr i
    omega
  have := heven (2 * N) (by omega) ⟨N, by ring⟩
  rw [hc, zero_sub, neg_div] at this
  exact not_inA_inv _ (by simpa using inA_neg this)

section ULift

universe u

theorem not_P_71_ulift : ¬ P_71.left (ULift.{u} (AdicCompletion I R)) := fun h =>
  not_split fun f => by
    obtain ⟨v, h1, h2⟩ := R_100209.split_of_P_71 h (ULift.up f)
    exact ⟨v.down, congrArg ULift.down h1, fun g hg =>
      congrArg ULift.down (h2 (ULift.up g) (ULift.ext hg))⟩

theorem not_P_70_ulift : ¬ P_70.left (ULift.{u} (AdicCompletion I R)) := fun h =>
  not_P_71_ulift (T_58 h)

end ULift

end R_100210


end DartLean
