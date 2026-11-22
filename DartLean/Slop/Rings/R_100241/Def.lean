module

public import DartLean.Slop.NCAdicCompletion.Chain
public import DartLean.Slop.RingProperties.P_84.Meta
public import DartLean.Slop.Idealization.SkewSquareZero

@[expose] public section

/-! # A left duo ring whose adic completion is not left duo

Let `k` be a field with a ring endomorphism `φ` and `B = (Dual k)ᵐᵒᵖ ≅ k[x; φ]/(x²)` (the
`R_110` construction, `SkewSquareZero`), with `opair λ m ↔ λ + m x`.  Put
`R = {(c, β) ∈ (ℕ → k[t]) × B : cᵢ = λ_β for i ≫ 0}` (`λ_β` the constant term of `β`),
the fibre product of the eventually-constant sequences of `k[t]` with `B` over `k`, and
`I = {(c, 0) ∈ R : t ∣ cᵢ for all i}` (finitely supported, entries in `(t)`).

* **`R` is left duo** (`P_84_left_R`).  For `x = (c, λ + m x)`, `r = (d, δ)`: if `λ ≠ 0` take
  `s = (d, ε)` with `ε` the left-duo witness in `B`; if `λ = 0`, `c` is supported on `[0, N)`
  and `s = (d on [0, N), φ(μ) beyond; φ(μ))` works (`μ` the constant term of `δ`).
* **`R̂ = lim R ⧸ Iⁿ` is not left duo** (`not_P_84_left_completion`), once `φ a ≠ a`:
  with `x̂ = lim ((t⁰, …, tⁿ⁻¹, 0, …), x)` and `r = (a, a)`, a solution `ŝ x̂ = x̂ r` has
  level-`1` constant term `φ(a)`, so its level-`1` sequence is eventually `φ(a)`, say from `N` on;
  coordinate `N` at level `N + 1` forces that coordinate to be `≡ a (mod t)`, and the transition
  to level `1` forces it `≡ φ(a) (mod t)`.

This refutes `MP_13 P_84`. -/

noncomputable section

open Polynomial NCAdicCompletion

namespace DartLean

open SkewSquareZero

namespace R_100241

universe u

variable (k : Type u) [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-- `R = (ℕ → k[t]) ×_k k[x; φ]/(x²)`: eventually the constant term of the `B`-component. -/
def Rsub : Subring ((ℕ → k[X]) × (Dual k)ᵐᵒᵖ) where
  carrier := {z | ∃ N, ∀ i, N ≤ i → z.1 i = C (TrivSqZeroExt.fst z.2.unop)}
  mul_mem' {a b} ha hb := by
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := hb
    refine ⟨max N M, fun i hi => ?_⟩
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, MulOpposite.unop_mul,
      TrivSqZeroExt.fst_mul]
    rw [hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi), ← map_mul, mul_comm]
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := by
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := hb
    refine ⟨max N M, fun i hi => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, MulOpposite.unop_add,
      TrivSqZeroExt.fst_add]
    rw [hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi), ← map_add]
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  neg_mem' {a} ha := by
    obtain ⟨N, hN⟩ := ha
    refine ⟨N, fun i hi => ?_⟩
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, MulOpposite.unop_neg,
      TrivSqZeroExt.fst_neg]
    rw [hN i hi, map_neg]

/-- The witness ring. -/
abbrev R : Type u := Rsub k

variable {k}

/-- Build an element of `R` from a sequence, a `B`-component `opair λ m`, and a bound. -/
def mk (c : ℕ → k[X]) (l m : k) (N : ℕ) (h : ∀ i, N ≤ i → c i = C l) : R k :=
  ⟨(c, opair l m), N, h⟩

theorem exists_opair (β : (Dual k)ᵐᵒᵖ) : ∃ l m : k, β = opair l m :=
  ⟨_, _, (op_unop β).symm⟩

theorem opair_inj {a b c d : k} (h : opair a b = opair c d) : a = c ∧ b = d :=
  ⟨congrArg (fun z : (Dual k)ᵐᵒᵖ => TrivSqZeroExt.fst z.unop) h,
    congrArg (fun z : (Dual k)ᵐᵒᵖ => (TrivSqZeroExt.snd z.unop).val) h⟩

/-- **`R` is left duo.** -/
theorem P_84_left_R : P_84.left (R k) := by
  rw [P_84_iff]
  rintro ⟨⟨c, β⟩, N, hN⟩ ⟨⟨d, δ⟩, M, hM⟩
  obtain ⟨l, m, rfl⟩ := exists_opair β
  obtain ⟨μ, n, rfl⟩ := exists_opair δ
  simp only [unop_opair, fst_pair] at hN hM
  by_cases hl : l = 0
  · subst hl
    refine ⟨mk (fun i => if i < N then d i else C (SkewPolynomial.φ μ)) (SkewPolynomial.φ μ) 0 N
      fun i hi => by simp [not_lt.mpr hi], ?_⟩
    refine Subtype.ext (Prod.ext (funext fun i => ?_) ?_)
    · change c i * d i = (if i < N then d i else C (SkewPolynomial.φ μ)) * c i
      by_cases hi : i < N
      · simp only [hi, ↓reduceIte]; exact mul_comm _ _
      · rw [hN i (not_lt.mp hi), map_zero, zero_mul, mul_zero]
    · change opair 0 m * opair μ n = opair (SkewPolynomial.φ μ) 0 * opair 0 m
      rw [opair_mul, opair_mul]
      simp [mul_comm]
  · obtain ⟨ε, hε⟩ := (P_84_iff ((Dual k)ᵐᵒᵖ)).mp (fun J => op_dual_duo J) (opair l m) (opair μ n)
    obtain ⟨ν, p, rfl⟩ := exists_opair ε
    have hν : ν = μ := by
      rw [opair_mul, opair_mul] at hε
      have := (opair_inj hε).1
      exact mul_left_cancel₀ hl (this.symm.trans (mul_comm μ l))
    subst hν
    refine ⟨mk d ν p M hM, Subtype.ext (Prod.ext (funext fun i => mul_comm (c i) (d i)) hε)⟩

/-! ### The ideal `I` -/

/-- `I = {(c, 0) : t ∣ cᵢ}`. -/
def I : Ideal (R k) where
  carrier := {z | z.val.2 = 0 ∧ ∀ i, X ∣ z.val.1 i}
  add_mem' {a b} ha hb := ⟨by
    change a.val.2 + b.val.2 = 0; rw [ha.1, hb.1, add_zero], fun i => dvd_add (ha.2 i) (hb.2 i)⟩
  zero_mem' := ⟨rfl, fun _ => dvd_zero _⟩
  smul_mem' r {z} hz := ⟨by
    change r.val.2 * z.val.2 = 0; rw [hz.1, mul_zero], fun i => dvd_mul_of_dvd_right (hz.2 i) _⟩

instance : (I : Ideal (R k)).IsTwoSided :=
  ⟨fun b hz => ⟨by change _ * b.val.2 = 0; rw [hz.1, zero_mul],
    fun i => dvd_mul_of_dvd_left (hz.2 i) _⟩⟩

theorem I_ne_top : (I : Ideal (R k)) ≠ ⊤ := fun h => by
  have h1 : (1 : R k) ∈ (I : Ideal (R k)) := h ▸ Submodule.mem_top
  have h2 := h1.2 0
  change X ∣ (1 : k[X]) at h2
  rw [X_dvd_iff] at h2; simp at h2

/-- The elements all of whose coordinates are divisible by `tⁿ`. -/
def D (n : ℕ) : Ideal (R k) where
  carrier := {z | ∀ i, X ^ n ∣ z.val.1 i}
  add_mem' ha hb i := dvd_add (ha i) (hb i)
  zero_mem' _ := dvd_zero _
  smul_mem' _ _ hz i := dvd_mul_of_dvd_right (hz i) _

theorem pow_le_D (n : ℕ) : (I : Ideal (R k)) ^ n ≤ D n := by
  induction n with
  | zero => intro z _ i; rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [Submodule.pow_succ]
    refine Submodule.mul_le.mpr fun x hx y hy i => ?_
    change X ^ (n + 1) ∣ x.val.1 i * y.val.1 i
    rw [pow_succ]
    exact mul_dvd_mul (ih hx i) (hy.2 i)

theorem pow_le_I {n : ℕ} (hn : n ≠ 0) : (I : Ideal (R k)) ^ n ≤ I :=
  Ideal.pow_le_self hn

/-! ### The element `x̂` -/

/-- `x⁽ⁿ⁾ = ((t⁰, …, tⁿ⁻¹, 0, …), x)`. -/
def xs (n : ℕ) : R k :=
  mk (fun i => if i < n then X ^ i else 0) 0 1 n fun i hi => by simp [not_lt.mpr hi]

/-- `(tⁿ at slot n, 0)`. -/
def g (n : ℕ) : R k :=
  mk ((Pi.single n (X : k[X]) : ℕ → k[X])) 0 0 (n + 1) fun i hi => by
    simp [show i ≠ n by omega]

theorem g_mem (n : ℕ) : g n ∈ (I : Ideal (R k)) :=
  ⟨rfl, fun i => by
    change X ∣ (Pi.single n (X : k[X]) : ℕ → k[X]) i
    rw [Pi.single_apply]; split_ifs
    · exact dvd_rfl
    · exact dvd_zero _⟩

theorem g_pow (n j : ℕ) (hj : j ≠ 0) :
    (g n ^ j : R k).val = ((Pi.single n (X ^ j : k[X]) : ℕ → k[X]), (0 : (Dual k)ᵐᵒᵖ)) := by
  rw [SubmonoidClass.coe_pow]
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [Prod.pow_fst, Pi.pow_apply]
    change (Pi.single n (X : k[X]) : ℕ → k[X]) i ^ j = (Pi.single n (X ^ j : k[X]) : ℕ → k[X]) i
    rw [Pi.single_apply, Pi.single_apply]; split_ifs
    · rfl
    · exact zero_pow hj
  · rw [Prod.pow_snd]
    exact zero_pow hj

theorem xs_step (n : ℕ) : xs (n + 1) - xs n ∈ (I : Ideal (R k)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  have : (xs (n + 1) - xs n : R k) = g n ^ n := by
    refine Subtype.ext ?_
    rw [g_pow n n hn.ne']
    refine Prod.ext (funext fun i => ?_) ?_
    · change (if i < n + 1 then (X : k[X]) ^ i else 0) - (if i < n then (X : k[X]) ^ i else 0) = _
      change _ = (Pi.single n (X ^ n : k[X]) : ℕ → k[X]) i
      rw [Pi.single_apply]
      by_cases hi : i = n
      · subst hi; simp
      · have : i < n + 1 ↔ i < n := by omega
        simp [hi, this]
    · change opair (0 : k) 1 - opair 0 1 = 0
      exact sub_self _
  rw [this]
  exact Ideal.pow_mem_pow (g_mem n) n

/-- `x̂ = lim x⁽ⁿ⁾ ∈ R̂`. -/
def xHat : NCAdicCompletion (I : Ideal (R k)) (R k) :=
  Chain.ofCauchy _ xs (Chain.cauchy_of_succ _ xs_step)

/-- `r = (a, a)`. -/
def rr (a : k) : R k := mk (fun _ => C a) a 0 0 fun _ _ => rfl

/-- **`R̂` is not left duo**: `x̂ r ∉ R̂ x̂` once `φ a ≠ a`. -/
theorem not_P_84_left_completion {a : k} (ha : SkewPolynomial.φ a ≠ a) :
    ¬ P_84.left (NCAdicCompletion (I : Ideal (R k)) (R k)) := by
  rw [P_84_iff]
  intro h
  obtain ⟨s, hs⟩ := h xHat (ofRingHom _ (rr a))
  have lev : ∀ n (σ : R k), s.val n = Ideal.Quotient.mk _ σ →
      xs n * rr a - σ * xs n ∈ (I : Ideal (R k)) ^ n := by
    intro n σ hσ
    have := congrArg (fun y => y.val n) hs
    simp only [val_mul] at this
    rw [hσ] at this
    exact (Chain.mk_eq_mk_iff _).mp this
  -- level 1: the constant term of the `B`-component is `φ a`
  obtain ⟨σ₁, h₁⟩ := Ideal.Quotient.mk_surjective (s.val 1)
  obtain ⟨⟨c₁, β₁⟩, N, hN⟩ := σ₁
  obtain ⟨l, p, rfl⟩ := exists_opair β₁
  have hl : l = SkewPolynomial.φ a := by
    have h1 := (pow_le_I one_ne_zero (lev 1 _ h₁.symm)).1
    change opair (0 : k) 1 * opair a 0 - opair l p * opair 0 1 = 0 at h1
    rw [sub_eq_zero] at h1
    rw [opair_mul, opair_mul] at h1
    have := (opair_inj h1).2
    simp at this
    exact this.symm
  have hN' : ∀ i, N ≤ i → c₁ i = C (SkewPolynomial.φ a) := by simpa [hl] using hN
  -- level `N + 1`, coordinate `N`
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.mk_surjective (s.val (N + 1))
  have hA : X ^ (N + 1) ∣ X ^ N * C a - σ.val.1 N * X ^ N := by
    have := pow_le_D (N + 1) (lev (N + 1) σ hσ.symm) N
    change X ^ (N + 1) ∣ (if N < N + 1 then X ^ N else 0) * C a -
      σ.val.1 N * (if N < N + 1 then X ^ N else 0) at this
    simpa using this
  have hA' : X ∣ C a - σ.val.1 N := by
    rw [pow_succ, show X ^ N * C a - σ.val.1 N * X ^ N = X ^ N * (C a - σ.val.1 N) by ring] at hA
    exact (mul_dvd_mul_iff_left (pow_ne_zero N X_ne_zero)).mp (by simpa [mul_comm] using hA)
  -- transition to level `1`
  have hlev : Ideal.Quotient.mk ((I : Ideal (R k)) ^ 1 • ⊤ : Ideal (R k)) σ =
      Ideal.Quotient.mk ((I : Ideal (R k)) ^ 1 • ⊤ : Ideal (R k)) ⟨(c₁, opair l p), N, hN⟩ := by
    rw [h₁, ← s.property (show 1 ≤ N + 1 by omega), ← hσ]; rfl
  have hB : X ∣ σ.val.1 N - C (SkewPolynomial.φ a) := by
    have := ((Chain.mk_eq_mk_iff _).mp hlev)
    rw [Submodule.pow_one] at this
    have h2 := this.2 N
    change X ∣ σ.val.1 N - c₁ N at h2
    rwa [hN' N le_rfl] at h2
  have hC := dvd_add hA' hB
  rw [sub_add_sub_cancel, ← map_sub, X_dvd_iff, coeff_C_zero, sub_eq_zero] at hC
  exact ha hC.symm

end R_100241

end DartLean
