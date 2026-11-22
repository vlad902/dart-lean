module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Algebraic.Defs
public import DartLean.Slop.Completion.AlgebraicPadicInt
public import DartLean.Slop.Framework.CountabilityTools
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

namespace DartLean

open Filter Topology

/-! # DART `RING_000128`: Akizuki's counterexample

DaRT: *Let `A = R_69` (`ℤ_(2)`), `k = A/(2)`, and `Â` the `(2)`-adic completion of `A`.  The ring
in question is a localization of a ring between `A` and `Â`.  (See link for details, `C_M` in the
article.)*  The article is Miles Reid, *Akizuki's counterexample*, arXiv:alg-geom/9503017.

This is Akizuki's one-dimensional Noetherian local domain whose integral closure is not a finite
module.  Reid takes a power series `z₀ = ∑_r a_r t^{n_r} ∈ Â` with units `a_r`, `n₀ = 0`,
`n_r ≥ 2n_{r−1} + 2` (his (3); the smallest choice is `n_r = 2(2^r − 1) = 0, 2, 6, 14, 30, …`) and
`z₀` transcendental over `A` (his (4)), sets `z_r = (z₀ − first r terms)/t^{n_r}` and
`m_r = n_r − n_{r−1}` (his (5)), so that `z_r − a_r = t^{m_{r+1}} z_{r+1}` (his (6)).  Here
`t = 2`, `a_r = 1` and `Â = ℤ₂`, so `z_{r+1} = (z_r − 1)/2^{n_{r+1} − n_r}`; "transcendental over
`A`" is `Transcendental ℚ` (`ℚ` is the fraction field of `ℤ_(2)`).

`z_r` is *defined* by the closed form `∑_{j} 2^{n_{j+r} − n_r}` — visibly an element of `ℤ₂`, no
division needed — and the recursion is then the **theorem** `R_128.z_sub_one`.

The free parameter is the sequence `{n_r}`; its hypotheses (including that `z₀` comes out
transcendental) are the fields of `R_128.Param`, and the ring is an explicit function of an
arbitrary `prm : R_128.Param` — every cell about it is stated for an arbitrary sequence, not just a
chosen one.  The units `a_r` are fixed to `1` (recorded in
`docs/definition_deviations.md`). -/

/-- The tail `z_r = ∑_{j ≥ r} 2^{n_j − n_r} ∈ ℤ₂` of Reid's `2`-adic number `z₀`. -/
noncomputable def akizukiZ (n : ℕ → ℕ) (r : ℕ) : ℤ_[2] := ∑' j : ℕ, (2 : ℤ_[2]) ^ (n (j + r) - n r)

namespace R_128

/-! ## The sequence `{n_r}` and its `2`-adic sum, for an arbitrary admissible sequence

Everything here is stated for a bare `n : ℕ → ℕ` satisfying Reid's growth condition
`n_{r+1} ≥ 2n_r + 2`; `R_128` below is the special case of an arbitrary sequence satisfying
`R_128.Param`, whose existence (`R_128.Param.nonempty`) is proved by *counting* admissible
sequences, so it needs these facts before any sequence is fixed. -/

variable {n m : ℕ → ℕ}

theorem lt_succ (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (r : ℕ) : n r < n (r + 1) := by
  have := hn r; omega

theorem two_add_le_sub (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (r : ℕ) : 2 ≤ n (r + 1) - n r := by
  have := hn r; omega

theorem strictMono (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) : StrictMono n :=
  strictMono_nat_of_lt_succ (lt_succ hn)

theorem le_add (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (r j : ℕ) : n r ≤ n (j + r) :=
  (strictMono hn).monotone (Nat.le_add_left r j)

theorem le_sub (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (r j : ℕ) : j ≤ n (j + r) - n r := by
  induction j with
  | zero => simp
  | succ k ih =>
    have h1 : n (k + r) < n (k + r + 1) := lt_succ hn (k + r)
    have h2 : n r ≤ n (k + r) := le_add hn r k
    rw [show k + 1 + r = k + r + 1 by omega]
    omega

theorem norm_two_pow (k : ℕ) : ‖(2 : ℤ_[2]) ^ k‖ = ((2 : ℝ)⁻¹) ^ k := by
  rw [show ((2 : ℤ_[2])) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.norm_p_pow]
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  norm_num

theorem two_pow_ne_zero (k : ℕ) : ((2 : ℤ_[2]) ^ k) ≠ 0 := by
  intro hcon
  have h := norm_two_pow k
  rw [hcon, norm_zero] at h
  exact (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k).ne h

theorem summable (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (r : ℕ) :
    Summable fun j : ℕ => (2 : ℤ_[2]) ^ (n (j + r) - n r) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)))
  rw [norm_two_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_sub hn r j)

/-- **Reid's recursion**, for an arbitrary admissible sequence:
`z_r − 1 = 2^{n_{r+1} − n_r}·z_{r+1}`. -/
theorem sub_one (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (r : ℕ) :
    akizukiZ n r - 1 = 2 ^ (n (r + 1) - n r) * akizukiZ n (r + 1) := by
  have key : ∀ j : ℕ, (2 : ℤ_[2]) ^ (n (j + 1 + r) - n r)
      = 2 ^ (n (r + 1) - n r) * 2 ^ (n (j + (r + 1)) - n (r + 1)) := by
    intro j
    rw [← pow_add, show j + 1 + r = j + (r + 1) by omega]
    congr 1
    have h1 : n r ≤ n (r + 1) := (lt_succ hn r).le
    have h2 : n (r + 1) ≤ n (j + (r + 1)) := le_add hn _ _
    omega
  rw [akizukiZ, (summable hn r).tsum_eq_zero_add]
  simp only [Nat.zero_add, Nat.sub_self, pow_zero, add_sub_cancel_left]
  rw [tsum_congr key, Summable.tsum_mul_left _ (summable hn (r + 1))]
  rfl

/-- Each tail `z_r` is `1` plus something of norm `≤ 1/4`: the leading term `2^{n_r − n_r} = 1`
strictly dominates, because the very next exponent already exceeds `n_r` by at least `2`.  This
is the quantitative form of "`z_r` is a `2`-adic unit `≡ 1 (mod 4)`", and it is all that the
dominant-term argument in `akizukiZ_zero_inj` needs. -/
theorem norm_sub_one_le (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (r : ℕ) :
    ‖akizukiZ n r - 1‖ ≤ (4 : ℝ)⁻¹ := by
  rw [sub_one hn r, norm_mul, norm_two_pow]
  calc ((2 : ℝ)⁻¹) ^ (n (r + 1) - n r) * ‖akizukiZ n (r + 1)‖
      ≤ ((2 : ℝ)⁻¹) ^ (n (r + 1) - n r) * 1 := by
        gcongr
        exact PadicInt.norm_le_one _
    _ = ((2 : ℝ)⁻¹) ^ (n (r + 1) - n r) := mul_one _
    _ ≤ ((2 : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (two_add_le_sub hn r)
    _ = (4 : ℝ)⁻¹ := by norm_num

/-- `z₀ = ∑_{j<r} 2^{n_j} + 2^{n_r}·z_r`: the first `r` digits split off exactly. -/
theorem eq_partial (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) (h0 : n 0 = 0) (r : ℕ) :
    akizukiZ n 0 = (∑ j ∈ Finset.range r, (2 : ℤ_[2]) ^ n j) + 2 ^ n r * akizukiZ n r := by
  induction r with
  | zero => simp [h0]
  | succ r ih =>
    have hz : akizukiZ n r = 1 + 2 ^ (n (r + 1) - n r) * akizukiZ n (r + 1) :=
      sub_eq_iff_eq_add'.mp (sub_one hn r)
    have key : (2 : ℤ_[2]) ^ n r * akizukiZ n r
        = 2 ^ n r + 2 ^ n (r + 1) * akizukiZ n (r + 1) := by
      rw [hz, mul_add, mul_one, ← mul_assoc, ← pow_add]
      congr 3
      have : n r ≤ n (r + 1) := (lt_succ hn r).le
      omega
    rw [Finset.sum_range_succ, ih, key]
    ring

/-- The dominant-term step: if the two admissible sequences first differ at index `r` with
`n_r < m_r`, the split `z₀ = S + 2^{n_r}·z_r` cannot match, because cancelling `2^{n_r}` would
force `−1 = (z_r(n) − 1) − 2^{m_r − n_r}·z_r(m)`, whose norm is at most `1/4 + 1/2 < 1 = ‖−1‖`. -/
theorem not_tail_eq_of_lt (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1)) {r : ℕ} (hlt : n r < m r)
    (hkey : (2 : ℤ_[2]) ^ n r * akizukiZ n r = 2 ^ m r * akizukiZ m r) : False := by
  have hd1 : 1 ≤ m r - n r := by omega
  rw [show m r = n r + (m r - n r) by omega, pow_add, mul_assoc] at hkey
  have hc : akizukiZ n r = 2 ^ (m r - n r) * akizukiZ m r :=
    mul_left_cancel₀ (two_pow_ne_zero (n r)) hkey
  have e1 : ‖akizukiZ n r - 1‖ ≤ (4 : ℝ)⁻¹ := norm_sub_one_le hn r
  have e2 : ‖(2 : ℤ_[2]) ^ (m r - n r) * akizukiZ m r‖ ≤ (2 : ℝ)⁻¹ := by
    rw [norm_mul, norm_two_pow]
    calc ((2 : ℝ)⁻¹) ^ (m r - n r) * ‖akizukiZ m r‖
        ≤ ((2 : ℝ)⁻¹) ^ (m r - n r) * 1 := by
          gcongr
          exact PadicInt.norm_le_one _
      _ = ((2 : ℝ)⁻¹) ^ (m r - n r) := mul_one _
      _ ≤ ((2 : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
      _ = (2 : ℝ)⁻¹ := pow_one _
  have hneg : (-1 : ℤ_[2]) = (akizukiZ n r - 1) - 2 ^ (m r - n r) * akizukiZ m r := by
    rw [← hc]; ring
  have h1 : ‖(-1 : ℤ_[2])‖ = 1 := by simp
  rw [hneg] at h1
  have h2 := norm_sub_le (akizukiZ n r - 1) ((2 : ℤ_[2]) ^ (m r - n r) * akizukiZ m r)
  rw [h1] at h2
  linarith

/-- **`n ↦ z₀(n)` is injective on admissible sequences.** -/
theorem akizukiZ_zero_inj (hn : ∀ r, 2 * n r + 2 ≤ n (r + 1))
    (hm : ∀ r, 2 * m r + 2 ≤ m (r + 1)) (h0n : n 0 = 0) (h0m : m 0 = 0)
    (h : akizukiZ n 0 = akizukiZ m 0) : n = m := by
  classical
  by_contra hne
  have hex : ∃ r, n r ≠ m r := by
    by_contra hc
    exact hne (funext fun j => not_not.mp fun hj => hc ⟨j, hj⟩)
  set r := Nat.find hex with hr
  have hrne : n r ≠ m r := Nat.find_spec hex
  have hbelow : ∀ j < r, n j = m j := fun j hj => not_not.mp (Nat.find_min hex hj)
  have hsum : (∑ j ∈ Finset.range r, (2 : ℤ_[2]) ^ n j)
      = ∑ j ∈ Finset.range r, (2 : ℤ_[2]) ^ m j :=
    Finset.sum_congr rfl fun j hj => by rw [hbelow j (Finset.mem_range.mp hj)]
  have hsplit := ((eq_partial hn h0n r).symm.trans h).trans (eq_partial hm h0m r)
  rw [hsum] at hsplit
  have hkey : (2 : ℤ_[2]) ^ n r * akizukiZ n r = 2 ^ m r * akizukiZ m r := add_left_cancel hsplit
  rcases lt_trichotomy (n r) (m r) with hlt | heq | hgt
  · exact not_tail_eq_of_lt hn hlt hkey
  · exact hrne heq
  · exact not_tail_eq_of_lt hm hgt hkey.symm

/-! ## Continuum many admissible sequences -/

/-- One admissible sequence per bit stream: `n_{r+1} = 2n_r + 2 + b_r`. -/
def seq (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 * seq b r + 2 + (if b r then 1 else 0)

@[simp] theorem seq_zero (b : ℕ → Bool) : seq b 0 = 0 := rfl

theorem seq_succ (b : ℕ → Bool) (r : ℕ) : 2 * seq b r + 2 ≤ seq b (r + 1) := by
  change 2 * seq b r + 2 ≤ 2 * seq b r + 2 + (if b r then 1 else 0)
  omega

theorem seq_injective : Function.Injective seq := by
  intro b c h
  funext r
  have h1 : seq b r = seq c r := congrFun h r
  have h2 : seq b (r + 1) = seq c (r + 1) := congrFun h (r + 1)
  rw [show seq b (r + 1) = 2 * seq b r + 2 + (if b r then 1 else 0) from rfl,
    show seq c (r + 1) = 2 * seq c r + 2 + (if c r then 1 else 0) from rfl, h1] at h2
  have h3 : (if b r then (1 : ℕ) else 0) = (if c r then 1 else 0) := by omega
  revert h3
  cases b r <;> cases c r <;> simp

end R_128

/-- The free parameter of `RING_000128`: the sequence `{n_r}`, with Reid's hypotheses —
`n₀ = 0`, `n_r ≥ 2n_{r−1} + 2`, and `z₀` transcendental. -/
structure R_128.Param where
  /-- The sequence of exponents. -/
  n : ℕ → ℕ
  /-- `n₀ = 0`. -/
  n_zero : n 0 = 0
  /-- `n_{r+1} ≥ 2n_r + 2`. -/
  n_succ : ∀ r, 2 * n r + 2 ≤ n (r + 1)
  /-- `z₀ = ∑_r 2^{n_r}` is transcendental over `ℚ`. -/
  transcendental : Transcendental ℚ ((akizukiZ n 0 : ℚ_[2]))

/-- **Vacuity guard**: an empty `Param` would make every cell about `R_128` vacuously true.
`R_128.Param` is nonempty by a counting argument: `R_128.seq` produces one admissible sequence
per bit stream and `R_128.seq_injective` + `R_128.akizukiZ_zero_inj` make
`b ↦ z₀(seq b)` injective, so the `z₀`'s of admissible sequences are uncountable; but the
elements of `ℤ₂` algebraic over `ℚ` form the countable ring `AlgebraicPadicInt.algSubring 2`
(countable because it is algebraic over the countable `ℤ`).  Hence some admissible sequence has
`z₀` transcendental.

No *explicit* admissible sequence is known to have transcendental `z₀`: Reid (*Akizuki's
counterexample*, arXiv:alg-geom/9503017) names `n_r = 2(2^r − 1)` as the smallest admissible one
but makes no transcendence claim for it, and transcendence of an explicit `2`-adic number of this
shape is open in general.  So the counting argument is not merely convenient, it is the argument.
-/
instance R_128.Param.nonempty : Nonempty R_128.Param := by
  classical
  by_contra hcon
  -- If no admissible sequence works, every `z₀(seq b)` is algebraic over `ℤ`.
  have halg : ∀ b : ℕ → Bool,
      akizukiZ (R_128.seq b) 0 ∈ AlgebraicPadicInt.algSubring 2 := by
    intro b
    by_contra hb
    exact hcon ⟨{ n := R_128.seq b
                  n_zero := R_128.seq_zero b
                  n_succ := R_128.seq_succ b
                  transcendental := by
                    rw [Transcendental, ← AlgebraicPadicInt.isAlgebraic_int_iff]
                    exact hb }⟩
  have hinj : Function.Injective fun b : ℕ → Bool =>
      (⟨akizukiZ (R_128.seq b) 0, halg b⟩ : AlgebraicPadicInt.algSubring 2) := by
    intro b c h
    have h' : akizukiZ (R_128.seq b) 0 = akizukiZ (R_128.seq c) 0 := congrArg Subtype.val h
    exact R_128.seq_injective (R_128.akizukiZ_zero_inj (R_128.seq_succ b)
      (R_128.seq_succ c) (R_128.seq_zero b) (R_128.seq_zero c) h')
  have : Countable ↥(AlgebraicPadicInt.algSubring 2) :=
    countable_of_isAlgebraic ℤ ↥(AlgebraicPadicInt.algSubring 2)
  have := uncountable_nat_arrow_bool
  exact not_injective_uncountable_countable _ hinj

namespace R_128

/-- Reid's sequence `{n_r}`. -/
noncomputable abbrev n (prm : R_128.Param) : ℕ → ℕ := prm.n

/-- `z_r = ∑_{j ≥ r} 2^{n_j − n_r}`; `z₀` is Reid's `∑_r 2^{n_r}`. -/
noncomputable abbrev z (prm : R_128.Param) (r : ℕ) : ℤ_[2] := akizukiZ prm.n r

theorem n_lt_succ (prm : R_128.Param) (r : ℕ) : n prm r < n prm (r + 1) :=
  R_128.lt_succ prm.n_succ r

theorem n_strictMono (prm : R_128.Param) : StrictMono (n prm) := R_128.strictMono prm.n_succ

theorem n_le_n_add (prm : R_128.Param) (r j : ℕ) : n prm r ≤ n prm (j + r) :=
  R_128.le_add prm.n_succ r j

theorem le_n_sub (prm : R_128.Param) (r j : ℕ) : j ≤ n prm (j + r) - n prm r :=
  R_128.le_sub prm.n_succ r j

theorem summable_tail (prm : R_128.Param) (r : ℕ) :
    Summable fun j : ℕ => (2 : ℤ_[2]) ^ (n prm (j + r) - n prm r) := R_128.summable prm.n_succ r

/-- **Reid's recursion** (6): `z_r − 1 = 2^{n_{r+1} − n_r}·z_{r+1}`, i.e.
`z_{r+1} = (z_r − 1)/2^{n_{r+1} − n_r}`. -/
theorem z_sub_one (prm : R_128.Param) (r : ℕ) :
    z prm r - 1 = 2 ^ (n prm (r + 1) - n prm r) * z prm (r + 1) := R_128.sub_one prm.n_succ r

end R_128

/-! ## Reid's `C` and its localization `C_M`

Reid's `C = A[t(z₀ − a₀), {(z_i − a_i)²}]` with `t = 2`, `a_i = 1` is built here over `ℤ` rather
than `A = ℤ_(2)` (`R_128.subringC` below).  This gives the same `C_M`: `M ∩ ℤ = (2)` — `M` is, by
`maximalIdeal'` below, `C ∩ 2ℤ_[2]`, and an integer lies in `2ℤ_[2]` exactly when it is even — so
every odd integer is inverted in `C_M`, i.e. `ℤ_(2) ⊆ C_M`.  Consequently, writing `C'` for the
ring built the same way over `ℤ_(2)` and `M'` for its maximal ideal, `C ⊆ C' ⊆ C_M` and
`C_M = C'_{M'}`, and Reid's theorem applies verbatim.  (The unlocalized `C` is not local:
`R_128.not_isLocalRing_subringC`.)

`M` itself is `C ∩ 2ℤ_[2]` rather than the ideal `(t, t(z₀ − a₀))` Reid writes; these agree,
because Reid identifies `M` as the kernel of the evaluation `C ↠ k`, `t ↦ 0`, `z_i ↦ a_i`, and
with `a_i = 1` and `z_i ≡ 1 (mod 2)` in `ℤ_[2]` (`R_128.z_sub_one`) that evaluation *is*
reduction modulo `2ℤ_[2]` restricted to `C`.  Defining `M` as a contraction avoids needing a
presentation of `C`. -/

/-- **Reid's `C`** `= ℤ[2(z₀ − 1), {(z_i − 1)² : i = 0, 1, …}] ⊆ ℤ₂`.  `RING_000128` is its
localization `R_128 = C_M` (see the note above). -/
noncomputable def R_128.subringC (prm : R_128.Param) : Subring ℤ_[2] :=
  Subring.closure ({2 * (R_128.z prm 0 - 1)} ∪ Set.range fun i : ℕ => (R_128.z prm i - 1) ^ 2)

noncomputable instance (prm : R_128.Param) : CommRing (R_128.subringC prm) :=
  inferInstanceAs (CommRing (R_128.subringC prm : Subring ℤ_[2]))

instance (prm : R_128.Param) : Nontrivial (R_128.subringC prm) :=
  inferInstanceAs (Nontrivial (R_128.subringC prm : Subring ℤ_[2]))

instance (prm : R_128.Param) : IsDomain (R_128.subringC prm) :=
  inferInstanceAs (IsDomain (R_128.subringC prm : Subring ℤ_[2]))

/-- **Reid's `M = (t, t(z₀ − a₀))`**, realized as the contraction `C ∩ 2ℤ_[2]`. -/
noncomputable def R_128.maximalIdeal' (prm : R_128.Param) : Ideal (R_128.subringC prm) :=
  Ideal.comap (R_128.subringC prm).subtype (IsLocalRing.maximalIdeal ℤ_[2])

instance R_128.maximalIdeal'_isPrime (prm : R_128.Param) :
    (R_128.maximalIdeal' prm).IsPrime := by
  have : (IsLocalRing.maximalIdeal ℤ_[2]).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).isPrime
  exact Ideal.IsPrime.comap _

/-- **DART `RING_000128`**, Akizuki's counterexample: the localization `C_M` of
`C = ℤ[2(z₀ − 1), {(z_i − 1)²}] ⊆ ℤ₂` at `M = C ∩ 2ℤ_[2]`.  This is the ring of Reid's Theorem —
a one-dimensional Noetherian local domain whose integral closure is not a finite module. -/
@[implicit_reducible]
noncomputable def R_128 (prm : R_128.Param) : Type :=
  Localization.AtPrime (R_128.maximalIdeal' prm)

noncomputable instance (prm : R_128.Param) : CommRing (R_128 prm) :=
  inferInstanceAs (CommRing (Localization.AtPrime (R_128.maximalIdeal' prm)))

instance (prm : R_128.Param) : IsLocalRing (R_128 prm) :=
  inferInstanceAs (IsLocalRing (Localization.AtPrime (R_128.maximalIdeal' prm)))

instance (prm : R_128.Param) : IsDomain (R_128 prm) :=
  inferInstanceAs (IsDomain (Localization.AtPrime (R_128.maximalIdeal' prm)))

instance (prm : R_128.Param) : Nontrivial (R_128 prm) := inferInstance

noncomputable instance (prm : R_128.Param) : Algebra (R_128.subringC prm) (R_128 prm) :=
  inferInstanceAs (Algebra (R_128.subringC prm)
    (Localization.AtPrime (R_128.maximalIdeal' prm)))

instance (prm : R_128.Param) :
    IsLocalization.AtPrime (R_128 prm) (R_128.maximalIdeal' prm) :=
  inferInstanceAs (IsLocalization.AtPrime
    (Localization.AtPrime (R_128.maximalIdeal' prm)) (R_128.maximalIdeal' prm))

attribute [dart_ring] R_128

end DartLean
