module

public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.Rings.R_191.Def
public import DartLean.Slop.Rings.R_191.Lemma3Words
public import DartLean.Slop.Regular.AraStableRange

@[expose] public section

namespace DartLean

variable {prm : R_191.Param}

/-! # `PROP_000045` is **false** for `RING_000191 = M₂(R_190)`

DART records strong π-regularity as false for `RING_000191`, while it is true for the base ring
`R_190` — Rowen's (Cedó–Rowen-corrected) example that strong π-regularity is not a Morita
invariant.

**Source**: F. Cedó and L. H. Rowen, *Addendum to "Examples of semiperfect rings"*, Israel J.
Math. **107** (1998) 343–348, Lemmas 3 and 4, witnessed by the explicit matrix
`r = !![x, a; b, 0] : M₂(R_190)`.

The whole argument is formalized here: the power formula for `rⁿ`, Lemma 4's reduction of a
hypothetical stabilisation to `B(n)·X(n)⁻¹·A(n) = 0`, and Lemma 3 (`key_nonzero_190`), which
produces an explicit nonzero block word inside the geometric expansion of `X(n)⁻¹`.  The purely
combinatorial half of Lemma 3 lives in `Lemma3Words.lean`. -/

/-! ### The image of `X` in `R_190`, and vanishing of nonnegative-power blocks -/

/-- The image of `X` in `R_190` (Rowen's `x`). -/
noncomputable def x_190 (prm : R_190.Param) : (R_190 prm) := ιR_190 prm (RatFunc.X : RatFunc ℚ)

theorem augQ_190_x_190 (prm : R_190.Param) : augQ_190 prm (x_190 prm) = (RatFunc.X : RatFunc ℚ) := augQ_190_ιR prm _

theorem x_190_pow_eq (prm : R_190.Param) (k : ℕ) :
    x_190 prm ^ k = ιR_190 prm ((RatFunc.X : RatFunc ℚ) ^ (k : ℤ)) := by
  simp only [x_190, ← map_pow, zpow_natCast]

/-- `b xᵏ a = 0` for every `k ≥ 0` (Cedó–Rowen's Remark 2). -/
theorem b_x_pow_a_190 (prm : R_190.Param) (k : ℕ) : b_R190 prm * x_190 prm ^ k * a_R190 prm = 0 := by
  rw [x_190_pow_eq]
  refine rel_ba_190 (zpow_mem_S_190 prm (k : ℤ)) ?_
  intro i hi he
  have := zpow_X_190_injective he
  omega

/-! ### The witness matrix `r = !![x, a; b, 0]` -/

/-- Cedó–Rowen's witness matrix. -/
noncomputable def r_191 (prm : R_190.Param) : (R_191 prm) := !![x_190 prm, a_R190 prm; b_R190 prm, 0]

/-! ### The recursive top-left entry `X(n)`, `n = m + 1` -/

/-- The top-left entry of `r ^ (m + 1)` (Cedó–Rowen's `x(n)`, `n = m + 1`), defined recursively
via `r ^ (m + 2) = r ^ (m + 1) * r`. -/
noncomputable def Xfun_190 (prm : R_190.Param) : ℕ → (R_190 prm)
  | 0 => x_190 prm
  | m + 1 => Xfun_190 prm m * x_190 prm + x_190 prm ^ m * a_R190 prm * b_R190 prm

/-- `X(m+1) · xᵏ · a = x^(m+1+k) · a` for all `k`: right-multiplying `X(m+1)` by any nonnegative
power of `x` and then `a` collapses every `ab`-correction term, since each is flanked by
`b xʲ a` for some `j ≥ 0` (`b_x_pow_a_190`). -/
theorem Xfun_190_mul_pow_a (prm : R_190.Param) (m : ℕ) : ∀ k : ℕ,
    Xfun_190 prm m * x_190 prm ^ k * a_R190 prm = x_190 prm ^ (m + 1 + k) * a_R190 prm := by
  induction m with
  | zero =>
      intro k
      change x_190 prm * x_190 prm ^ k * a_R190 prm = x_190 prm ^ (0 + 1 + k) * a_R190 prm
      rw [← pow_succ']
      congr 2
      omega
  | succ m ih =>
      intro k
      change (Xfun_190 prm m * x_190 prm + x_190 prm ^ m * a_R190 prm * b_R190 prm) * x_190 prm ^ k * a_R190 prm
          = x_190 prm ^ (m + 1 + 1 + k) * a_R190 prm
      have e1 : (Xfun_190 prm m * x_190 prm + x_190 prm ^ m * a_R190 prm * b_R190 prm) * x_190 prm ^ k * a_R190 prm
          = Xfun_190 prm m * x_190 prm ^ (k + 1) * a_R190 prm
              + x_190 prm ^ m * a_R190 prm * (b_R190 prm * x_190 prm ^ k * a_R190 prm) := by
        rw [add_mul, add_mul, mul_assoc (Xfun_190 prm m) (x_190 prm) (x_190 prm ^ k), ← pow_succ',
          mul_assoc (x_190 prm ^ m * a_R190 prm) (b_R190 prm) (x_190 prm ^ k), mul_assoc (x_190 prm ^ m * a_R190 prm)
            (b_R190 prm * x_190 prm ^ k) (a_R190 prm)]
      rw [e1, b_x_pow_a_190, mul_zero, add_zero, ih (k + 1)]
      congr 2
      omega

theorem Xfun_190_mul_a (prm : R_190.Param) (m : ℕ) : Xfun_190 prm m * a_R190 prm = x_190 prm ^ (m + 1) * a_R190 prm := by
  have := Xfun_190_mul_pow_a prm m 0
  simpa using this

theorem augQ_190_Xfun (prm : R_190.Param) (m : ℕ) : augQ_190 prm (Xfun_190 prm m) = (RatFunc.X : RatFunc ℚ) ^ (m + 1) := by
  induction m with
  | zero => simpa [Xfun_190] using augQ_190_x_190 prm
  | succ m ih =>
      change augQ_190 prm (Xfun_190 prm m * x_190 prm + x_190 prm ^ m * a_R190 prm * b_R190 prm) = _
      simp [ih, augQ_190_x_190, pow_succ]

/-- `X(m+1)` is a unit in `R_190`: its augmentation is `Xᵐ⁺¹ ≠ 0`. -/
theorem isUnit_Xfun_190 (prm : R_190.Param) (m : ℕ) : IsUnit (Xfun_190 prm m) := by
  apply isUnit_of_augQ_ne_zero_190
  rw [augQ_190_Xfun]
  exact pow_ne_zero _ RatFunc.X_ne_zero

/-! ### The power formula for `r ^ (m + 1)` -/

theorem r_191_pow_succ (prm : R_190.Param) (m : ℕ) :
    r_191 prm ^ (m + 1) = !![Xfun_190 prm m, x_190 prm ^ m * a_R190 prm; b_R190 prm * x_190 prm ^ m, 0] := by
  induction m with
  | zero => simp [r_191, Xfun_190]
  | succ m ih =>
      have hba : b_R190 prm * x_190 prm ^ m * a_R190 prm = 0 := b_x_pow_a_190 prm m
      rw [pow_succ, ih, r_191, Matrix.mul_fin_two]
      change (!![_, _; _, _] : Matrix (Fin 2) (Fin 2) (R_190 prm)) = !![_, _; _, _]
      have e00 : Xfun_190 prm m * x_190 prm + x_190 prm ^ m * a_R190 prm * b_R190 prm = Xfun_190 prm (m + 1) := rfl
      have e01 : Xfun_190 prm m * a_R190 prm + x_190 prm ^ m * a_R190 prm * 0 = x_190 prm ^ (m + 1) * a_R190 prm := by
        rw [mul_zero, add_zero, Xfun_190_mul_a]
      have e10 : b_R190 prm * x_190 prm ^ m * x_190 prm + 0 * b_R190 prm = b_R190 prm * x_190 prm ^ (m + 1) := by
        rw [zero_mul, add_zero, mul_assoc, ← pow_succ]
      have e11 : b_R190 prm * x_190 prm ^ m * a_R190 prm + 0 * 0 = (0 : (R_190 prm)) := by
        rw [mul_zero, add_zero, hba]
      rw [e00, e01, e10, e11]

/-! ### `B(m+1) · A(m+1) = 0`, and the squared power formula -/

theorem Bfun_mul_Afun_190 (prm : R_190.Param) (m : ℕ) :
    (b_R190 prm * x_190 prm ^ m) * (x_190 prm ^ m * a_R190 prm) = 0 := by
  have h : (b_R190 prm * x_190 prm ^ m) * (x_190 prm ^ m * a_R190 prm) = b_R190 prm * x_190 prm ^ (m + m) * a_R190 prm := by
    rw [pow_add]; noncomm_ring
  rw [h, b_x_pow_a_190]

theorem r_191_sq_pow_succ (prm : R_190.Param) (m : ℕ) :
    (r_191 prm ^ (m + 1)) ^ 2 = !![Xfun_190 prm m * Xfun_190 prm m + x_190 prm ^ m * a_R190 prm * (b_R190 prm * x_190 prm ^ m),
        Xfun_190 prm m * (x_190 prm ^ m * a_R190 prm);
        (b_R190 prm * x_190 prm ^ m) * Xfun_190 prm m, 0] := by
  rw [pow_two, r_191_pow_succ, Matrix.mul_fin_two]
  have h1 : Xfun_190 prm m * (x_190 prm ^ m * a_R190 prm) + x_190 prm ^ m * a_R190 prm * 0
      = Xfun_190 prm m * (x_190 prm ^ m * a_R190 prm) := by rw [mul_zero, add_zero]
  have h2 : b_R190 prm * x_190 prm ^ m * Xfun_190 prm m + 0 * (b_R190 prm * x_190 prm ^ m)
      = b_R190 prm * x_190 prm ^ m * Xfun_190 prm m := by rw [zero_mul, add_zero]
  have h3 : b_R190 prm * x_190 prm ^ m * (x_190 prm ^ m * a_R190 prm) + 0 * 0 = (0 : (R_190 prm)) := by
    rw [mul_zero, add_zero, Bfun_mul_Afun_190]
  rw [h1, h2, h3]

/-! ### Cedó–Rowen's Lemma 4: `r ^ (m+1) ≠ M · (r ^ (m+1))²`

Writing `X := X(m+1)`, `A := A(m+1) = xᵐ·a`, `B := B(m+1) = b·xᵐ`, a hypothetical
`M = !![α, β; γ, δ]` with `r^(m+1) = M · (r^(m+1))²` forces (bottom row):

* `B = γ(X² + AB) + δBX`
* `0 = γXA`

Multiplying the first on the right by `X⁻¹A` and using `BA = 0` and the second equation gives
`(1 - γA)·(BX⁻¹A) = 0`; since `γA` has trivial augmentation it is nilpotent, so `1 - γA` is a
unit, forcing `BX⁻¹A = 0`. -/

theorem BX_inv_A_eq_zero_of_eq_mul_sq_190 (m : ℕ) (M : (R_191 prm))
    (heq : r_191 prm ^ (m + 1) = M * (r_191 prm ^ (m + 1)) ^ 2) :
    (b_R190 prm * x_190 prm ^ m) * Ring.inverse (Xfun_190 prm m) * (x_190 prm ^ m * a_R190 prm) = 0 := by
  have hXX : Xfun_190 prm m * Ring.inverse (Xfun_190 prm m) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_Xfun_190 prm m)
  have hBA : (b_R190 prm * x_190 prm ^ m) * (x_190 prm ^ m * a_R190 prm) = 0 := Bfun_mul_Afun_190 prm m
  rw [Matrix.eta_fin_two M, r_191_sq_pow_succ, r_191_pow_succ, Matrix.mul_fin_two] at heq
  have e3 := congrFun (congrFun heq 1) 0
  have e4 := congrFun (congrFun heq 1) 1
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, add_zero] at e3 e4
  set γ := M 1 0 with hγ
  set X := Xfun_190 prm m with hX
  set A := x_190 prm ^ m * a_R190 prm with hA
  set B := b_R190 prm * x_190 prm ^ m with hB
  set Xi := Ring.inverse X with hXi
  -- e3 : B = γ * (X * X + A * B) + M 1 1 * (B * X)
  -- e4 : 0 = γ * (X * A)
  have hXXi : X * X * Xi = X := by rw [mul_assoc, hXX, mul_one]
  have hBXi : B * X * Xi = B := by rw [mul_assoc, hXX, mul_one]
  have hGA : γ * X * A = 0 := by rw [mul_assoc]; exact e4.symm
  -- multiply `e3` on the right by `Xi * A` and expand
  have e3' : B * Xi * A = (γ * (X * X + A * B) + M 1 1 * (B * X)) * Xi * A :=
    congrArg (· * Xi * A) e3
  have e3'' : B * Xi * A
      = γ * (X * X * Xi) * A + γ * (A * (B * Xi * A)) + M 1 1 * (B * X * Xi) * A := by
    conv_lhs => rw [e3']
    noncomm_ring
  rw [hXXi, hBXi] at e3''
  rw [mul_assoc (M 1 1) B A, hBA, mul_zero, add_zero, hGA, zero_add,
    ← mul_assoc γ A (B * Xi * A)] at e3''
  have h1 : (1 - γ * A) * (B * Xi * A) = 0 := by
    rw [sub_mul, one_mul, ← e3'', sub_self]
  have hnil : IsNilpotent (γ * A) := by
    apply isNilpotent_of_augQ_eq_zero_190
    have hAaug : augQ_190 prm A = 0 := by
      rw [hA, map_mul, augQ_190_a, mul_zero]
    rw [map_mul, hAaug, mul_zero]
  exact (hnil.isUnit_one_sub.mul_right_eq_zero).mp h1

/-! ### Cedó–Rowen's Lemma 3: `B(m+1)·X(m+1)⁻¹·A(m+1) ≠ 0`

Write `X = X(m+1) = (1 + v)·x^{m+1}` with `v = Σ_{p<m} xᵖ a b x^{-p-2}` (`vcorr_190`).  Since `v`
has trivial augmentation it is nilpotent, so `X⁻¹ = x^{-m-1}·Σ_{k<K} (-v)ᵏ` and

`B·X⁻¹·A = Σ_{k<K} (-1)ᵏ · (b·x⁻¹·vᵏ·xᵐ·a)`.

Expanding `vᵏ` and collapsing every `b xʲ a` with `j ≥ 0` (`b_x_pow_a_190`) writes the `k`-th
term as a sum of *distinct* block words `β_{j₁}⋯β_{j_{k+1}}`, indexed by `R_191.expSet m k 1`.
The normal form of `R_190` (`evL_190_injective`, `coreProdAct190_seed`) turns the coefficient of
one such word into an honest `ℚ(X)`-valued functional `coefG_190`, and Cedó–Rowen's word
(`R_191.crw`, a Zimin word flanked by two `1`s) is both legal (`R_191.crw_not_bad`) and realizable
(`R_191.crw_mem_expSet`), so exactly one summand contributes and the coefficient is `±1`. -/

/-- Integer powers of `x` inside `R_190`. -/
noncomputable def xz_190 (prm : R_190.Param) (n : ℤ) : (R_190 prm) := ιR_190 prm ((RatFunc.X : RatFunc ℚ) ^ n)

theorem xz_190_add (prm : R_190.Param) (n n' : ℤ) : xz_190 prm (n + n') = xz_190 prm n * xz_190 prm n' := by
  rw [xz_190, xz_190, xz_190, zpow_add₀ RatFunc.X_ne_zero, map_mul]

theorem xz_190_zero (prm : R_190.Param) : xz_190 prm 0 = 1 := by simp [xz_190]

theorem xz_190_natCast (prm : R_190.Param) (k : ℕ) : xz_190 prm (k : ℤ) = x_190 prm ^ k := (x_190_pow_eq prm k).symm

theorem b_xz_a_190_of_nonneg (prm : R_190.Param) {n : ℤ} (hn : 0 ≤ n) : b_R190 prm * xz_190 prm n * a_R190 prm = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [xz_190_natCast]
  exact b_x_pow_a_190 prm k

theorem b_xz_a_190_neg (prm : R_190.Param) (j : ℕ) : b_R190 prm * xz_190 prm (-(j : ℤ)) * a_R190 prm = beta_190 prm j :=
  (beta_190_eq prm j).symm

/-- The correction term `v` in `X(m+1) = (1 + v)·x^{m+1}`. -/
noncomputable def vcorr_190 (prm : R_190.Param) (m : ℕ) : (R_190 prm) :=
  ∑ p ∈ Finset.range m, x_190 prm ^ p * a_R190 prm * b_R190 prm * xz_190 prm (-((p + 2 : ℕ) : ℤ))

theorem augQ_190_vcorr (prm : R_190.Param) (m : ℕ) : augQ_190 prm (vcorr_190 prm m) = 0 := by
  rw [vcorr_190, map_sum]
  exact Finset.sum_eq_zero fun p _ => by simp [augQ_190_a]

theorem isNilpotent_vcorr_190 (prm : R_190.Param) (m : ℕ) : IsNilpotent (vcorr_190 prm m) :=
  isNilpotent_of_augQ_eq_zero_190 (augQ_190_vcorr prm m)

theorem Xfun_190_expand (prm : R_190.Param) (m : ℕ) :
    Xfun_190 prm m = x_190 prm ^ (m + 1)
      + ∑ p ∈ Finset.range m, x_190 prm ^ p * a_R190 prm * b_R190 prm * x_190 prm ^ (m - 1 - p) := by
  induction m with
  | zero => simp [Xfun_190]
  | succ m ih =>
      change Xfun_190 prm m * x_190 prm + x_190 prm ^ m * a_R190 prm * b_R190 prm = _
      have hs : (∑ p ∈ Finset.range m, x_190 prm ^ p * a_R190 prm * b_R190 prm * x_190 prm ^ (m - 1 - p)) * x_190 prm
          = ∑ p ∈ Finset.range m, x_190 prm ^ p * a_R190 prm * b_R190 prm * x_190 prm ^ (m + 1 - 1 - p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp
        rw [mul_assoc, ← pow_succ]
        congr 2
        omega
      rw [ih, Finset.sum_range_succ, add_mul, hs, ← pow_succ,
        show m + 1 - 1 - m = 0 from by omega, pow_zero, mul_one, ← add_assoc]

theorem Xfun_190_factor (prm : R_190.Param) (m : ℕ) : Xfun_190 prm m = (1 + vcorr_190 prm m) * x_190 prm ^ (m + 1) := by
  rw [Xfun_190_expand, add_mul, one_mul, vcorr_190, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  rw [mul_assoc (x_190 prm ^ p * a_R190 prm * b_R190 prm), ← xz_190_natCast prm (m + 1), ← xz_190_add,
    ← xz_190_natCast prm (m - 1 - p)]
  congr 2
  omega

theorem inverse_Xfun_190 {m K : ℕ} (hK : vcorr_190 prm m ^ K = 0) :
    Ring.inverse (Xfun_190 prm m)
      = xz_190 prm (-((m : ℕ) + 1 : ℕ)) * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k := by
  have hgeo : (1 + vcorr_190 prm m) * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k = 1 := by
    have h := mul_neg_geom_sum (-(vcorr_190 prm m)) K
    rw [sub_neg_eq_add] at h
    rw [h, neg_pow, hK, mul_zero, sub_zero]
  have hxx : x_190 prm ^ (m + 1) * xz_190 prm (-((m : ℕ) + 1 : ℕ)) = 1 := by
    rw [← xz_190_natCast prm (m + 1), ← xz_190_add,
      show ((m + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) = 0 from by omega, xz_190_zero]
  have hXY : Xfun_190 prm m * (xz_190 prm (-((m : ℕ) + 1 : ℕ))
      * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k) = 1 := by
    rw [Xfun_190_factor]
    calc ((1 + vcorr_190 prm m) * x_190 prm ^ (m + 1)) * (xz_190 prm (-((m : ℕ) + 1 : ℕ))
            * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k)
        = (1 + vcorr_190 prm m) * ((x_190 prm ^ (m + 1) * xz_190 prm (-((m : ℕ) + 1 : ℕ)))
            * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k) := by simp only [mul_assoc]
      _ = 1 := by rw [hxx, one_mul, hgeo]
  calc Ring.inverse (Xfun_190 prm m)
      = Ring.inverse (Xfun_190 prm m) * (Xfun_190 prm m * (xz_190 prm (-((m : ℕ) + 1 : ℕ))
          * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k)) := by rw [hXY, mul_one]
    _ = (Ring.inverse (Xfun_190 prm m) * Xfun_190 prm m) * (xz_190 prm (-((m : ℕ) + 1 : ℕ))
          * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k) := by rw [mul_assoc]
    _ = _ := by rw [Ring.inverse_mul_cancel _ (isUnit_Xfun_190 prm m), one_mul]

/-- The `k`-th term `b·x^{-q}·vᵏ·xᵐ·a` of the geometric expansion. -/
noncomputable def Uterm_190 (prm : R_190.Param) (m k q : ℕ) : (R_190 prm) :=
  b_R190 prm * xz_190 prm (-(q : ℤ)) * vcorr_190 prm m ^ k * x_190 prm ^ m * a_R190 prm

/-- **The expansion**: every term of `b·x^{-q}·vᵏ·xᵐ·a` is a block word, and the words that
survive are exactly those of `R_191.expSet m k q`, each with coefficient `1`. -/
theorem Uterm_190_eq_sum (prm : R_190.Param) (m : ℕ) : ∀ k q : ℕ,
    Uterm_190 prm m k q = ∑ l ∈ R_191.expSet m k q, coreProd_190 prm l
  | 0, q => by
      have hb : Uterm_190 prm m 0 q = b_R190 prm * xz_190 prm (-(q : ℤ) + (m : ℤ)) * a_R190 prm := by
        rw [Uterm_190, pow_zero, mul_one, ← xz_190_natCast prm m, mul_assoc (b_R190 prm), ← xz_190_add]
      by_cases hq : m < q
      · have hcast : -(q : ℤ) + (m : ℤ) = -((q - m : ℕ) : ℤ) := by omega
        rw [hb, hcast, b_xz_a_190_neg, R_191.expSet, ite_eq_left hq, Finset.sum_singleton,
          coreProd_190_cons, coreProd_190_nil, mul_one]
      · rw [hb, b_xz_a_190_of_nonneg prm (by omega), R_191.expSet, ite_eq_right hq, Finset.sum_empty]
  | k + 1, q => by
      have expand : Uterm_190 prm m (k + 1) q
          = ∑ p ∈ Finset.range m,
              (b_R190 prm * xz_190 prm (-(q : ℤ)) * x_190 prm ^ p * a_R190 prm) * Uterm_190 prm m k (p + 2) := by
        simp only [Uterm_190, pow_succ', vcorr_190, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [mul_assoc]
      have hterm : ∀ p ∈ Finset.range m,
          (b_R190 prm * xz_190 prm (-(q : ℤ)) * x_190 prm ^ p * a_R190 prm) * Uterm_190 prm m k (p + 2)
            = ∑ l ∈ (if p < q then (R_191.expSet m k (p + 2)).image (List.cons (q - p)) else ∅),
                coreProd_190 prm l := by
        intro p _
        have hbp : b_R190 prm * xz_190 prm (-(q : ℤ)) * x_190 prm ^ p * a_R190 prm
            = b_R190 prm * xz_190 prm (-(q : ℤ) + (p : ℤ)) * a_R190 prm := by
          rw [← xz_190_natCast prm p, mul_assoc (b_R190 prm), ← xz_190_add]
        by_cases hpq : p < q
        · have hcast : -(q : ℤ) + (p : ℤ) = -((q - p : ℕ) : ℤ) := by omega
          have hinj : Set.InjOn (List.cons (q - p)) ↑(R_191.expSet m k (p + 2)) := by
            intro l _ l' _ h
            simpa using h
          rw [ite_eq_left hpq, hbp, hcast, b_xz_a_190_neg, Uterm_190_eq_sum prm m k (p + 2),
            Finset.mul_sum, Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun l _ => (coreProd_190_cons prm _ _).symm
        · rw [ite_eq_right hpq, Finset.sum_empty, hbp,
            b_xz_a_190_of_nonneg prm (by omega), zero_mul]
      have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint
          (fun p => if p < q then (R_191.expSet m k (p + 2)).image (List.cons (q - p)) else ∅) := by
        intro p _ p' _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hl hl'
        by_cases h1 : p < q
        · by_cases h2 : p' < q
          · rw [ite_eq_left h1, Finset.mem_image] at hl
            rw [ite_eq_left h2, Finset.mem_image] at hl'
            obtain ⟨l1, -, rfl⟩ := hl
            obtain ⟨l2, -, hl2⟩ := hl'
            simp only [List.cons.injEq] at hl2
            omega
          · rw [ite_eq_right h2] at hl'; simp at hl'
        · rw [ite_eq_right h1] at hl; simp at hl
      rw [expand, Finset.sum_congr rfl hterm, R_191.expSet, Finset.sum_biUnion hdisj]

/-! ### Reading off one coefficient of the normal form -/

/-- The normal-form coefficient at the pure block word `β_G`, as an additive map. -/
noncomputable def coefG_190 (prm : R_190.Param) (G : GL190) : (R_190 prm) →+ RatFunc ℚ where
  toFun y := evL_190 prm y (some (false, G, false, one_S190 prm))
  map_zero' := by simp
  map_add' x y := by simp

theorem coefG_190_apply (G : GL190) (y : (R_190 prm)) :
    coefG_190 prm G y = evL_190 prm y (some (false, G, false, one_S190 prm)) := rfl

theorem coefG_190_coreProd (prm : R_190.Param) (G : GL190) (hG : G.val ≠ []) {l : List ℕ} (hpos : ∀ i ∈ l, 0 < i) :
    coefG_190 prm G (coreProd_190 prm l) = if l = G.val then 1 else 0 := by
  by_cases hb : BadL190 l
  · have hne : l ≠ G.val := fun h => G.property.2 (h ▸ hb)
    rw [coreProd190_eq_zero_of_bad prm hpos hb, map_zero, ite_eq_right hne]
  · rcases eq_or_ne l [] with rfl | hne
    · rw [ite_eq_right (Ne.symm hG), coreProd_190_nil, coefG_190_apply, evL_190_apply, map_one]
      simp [v0_190]
    · rw [coefG_190_apply, evL_190_apply,
        show v0_190 prm = seed190 false (one_S190 prm) from rfl,
        coreProdAct190_seed hpos hne hb false (one_S190 prm)]
      by_cases heq : l = G.val
      · rw [ite_eq_left heq, show (⟨l, hpos, hb⟩ : GL190) = G from Subtype.ext heq,
          Finsupp.single_eq_same]
      · rw [ite_eq_right heq]
        refine Finsupp.single_eq_of_ne fun hc => heq ?_
        exact (congrArg Subtype.val (congrArg (fun z => z.2.1) (Option.some_inj.mp hc))).symm

theorem coefG_190_Uterm (prm : R_190.Param) (m : ℕ) (G : GL190) (hG : G.val ≠ []) (k q : ℕ) :
    coefG_190 prm G (Uterm_190 prm m k q) = if G.val ∈ R_191.expSet m k q then 1 else 0 := by
  rw [Uterm_190_eq_sum, map_sum,
    Finset.sum_congr rfl (fun l hl => coefG_190_coreProd prm G hG (R_191.expSet_pos m k q l hl))]
  exact Finset.sum_ite_eq' _ _ _

/-! ### Lemma 3 from a legal, realizable witness word -/

theorem key_of_witness_190 (prm : R_190.Param) (m : ℕ) (G : GL190) (hG : G.val ≠ []) (L : ℕ)
    (hlen : G.val.length = L + 1) (hmem : G.val ∈ R_191.expSet m L 1) :
    (b_R190 prm * x_190 prm ^ m) * Ring.inverse (Xfun_190 prm m) * (x_190 prm ^ m * a_R190 prm) ≠ 0 := by
  obtain ⟨K, hK⟩ := isNilpotent_vcorr_190 prm m
  have hzero : ∀ k, k ≠ L → coefG_190 prm G (Uterm_190 prm m k 1) = 0 := by
    intro k hk
    rw [coefG_190_Uterm prm m G hG]
    refine ite_eq_right fun hmem' => ?_
    have h1 := R_191.expSet_length m k 1 _ hmem'
    omega
  have hone : coefG_190 prm G (Uterm_190 prm m L 1) = 1 := by
    rw [coefG_190_Uterm prm m G hG, ite_eq_left hmem]
  have hLK : L < K := by
    by_contra hcon
    have hvL : vcorr_190 prm m ^ L = 0 := by
      rw [show L = K + (L - K) from by omega, pow_add, hK, zero_mul]
    rw [show Uterm_190 prm m L 1 = 0 from by simp [Uterm_190, hvL], map_zero] at hone
    exact zero_ne_one hone
  have hsum : (b_R190 prm * x_190 prm ^ m) * Ring.inverse (Xfun_190 prm m) * (x_190 prm ^ m * a_R190 prm)
      = ∑ k ∈ Finset.range K,
          b_R190 prm * xz_190 prm (-((1 : ℕ) : ℤ)) * (-(vcorr_190 prm m)) ^ k * x_190 prm ^ m * a_R190 prm := by
    have hx : x_190 prm ^ m * xz_190 prm (-((m : ℕ) + 1 : ℕ)) = xz_190 prm (-((1 : ℕ) : ℤ)) := by
      rw [← xz_190_natCast prm m, ← xz_190_add]
      congr 1
      omega
    rw [inverse_Xfun_190 hK]
    calc (b_R190 prm * x_190 prm ^ m) * (xz_190 prm (-((m : ℕ) + 1 : ℕ))
            * ∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k) * (x_190 prm ^ m * a_R190 prm)
        = b_R190 prm * (x_190 prm ^ m * xz_190 prm (-((m : ℕ) + 1 : ℕ)))
            * (∑ k ∈ Finset.range K, (-(vcorr_190 prm m)) ^ k) * x_190 prm ^ m * a_R190 prm := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hx, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  have hsigned : ∀ k : ℕ,
      b_R190 prm * xz_190 prm (-((1 : ℕ) : ℤ)) * (-(vcorr_190 prm m)) ^ k * x_190 prm ^ m * a_R190 prm
        = Uterm_190 prm m k 1
      ∨ b_R190 prm * xz_190 prm (-((1 : ℕ) : ℤ)) * (-(vcorr_190 prm m)) ^ k * x_190 prm ^ m * a_R190 prm
        = -(Uterm_190 prm) m k 1 := by
    intro k
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl (by rw [he.neg_pow]; rfl)
    · exact Or.inr (by rw [ho.neg_pow]; simp [Uterm_190])
  have hcoef : coefG_190 prm G ((b_R190 prm * x_190 prm ^ m) * Ring.inverse (Xfun_190 prm m)
      * (x_190 prm ^ m * a_R190 prm)) ≠ 0 := by
    rw [hsum, map_sum, Finset.sum_eq_single L]
    · rcases hsigned L with h | h
      · rw [h, hone]; exact one_ne_zero
      · rw [h, map_neg, hone]; simp
    · intro k _ hk
      rcases hsigned k with h | h
      · rw [h, hzero k hk]
      · rw [h, map_neg, hzero k hk, neg_zero]
    · exact fun hcon => absurd (Finset.mem_range.mpr hLK) hcon
  intro hz
  exact hcoef (by rw [hz, map_zero])

/-- **Cedó–Rowen's Lemma 3.**  `B(m+1) · X(m+1)⁻¹ · A(m+1)` is nonzero in `R_190` for every `m`.
Combined with `BX_inv_A_eq_zero_of_eq_mul_sq_190`, this shows `r ^ (m+1) ≠ M · (r ^ (m+1))²` for
every matrix `M`.  The witness word is `R_191.crw (m-1) = 1 ∷ Zₘ₋₁ ++ [1]` (a Zimin word flanked by
two `1`s); for `m = 3` it is `[1, 1, 2, 1, 1]`, exactly Cedó–Rowen's base case
`β₁β₁β₂β₁β₁ ≠ 0`. -/
theorem key_nonzero_190 (prm : R_190.Param) (m : ℕ) :
    (b_R190 prm * x_190 prm ^ m) * Ring.inverse (Xfun_190 prm m) * (x_190 prm ^ m * a_R190 prm) ≠ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact key_of_witness_190 prm 0 ⟨[1], by simp, not_badL190_singleton 1⟩ (by simp) 0 (by simp)
      (by simp [R_191.expSet])
  · exact key_of_witness_190 prm m (R_191.crwG (m - 1)) (R_191.crw_ne_nil _) (2 ^ (m - 1))
      (R_191.crw_length (m - 1)) (R_191.crw_mem_expSet m hm)

/-- **Cedó–Rowen's Lemma 4.** `r ^ (m+1) ≠ M · (r ^ (m+1))²` for every `M`. -/
theorem r_191_pow_succ_ne_mul_sq (m : ℕ) (M : (R_191 prm)) :
    r_191 prm ^ (m + 1) ≠ M * (r_191 prm ^ (m + 1)) ^ 2 := fun heq =>
  key_nonzero_190 prm m (BX_inv_A_eq_zero_of_eq_mul_sq_190 m M heq)

/-! ### No stabilisation: `r ^ n ≠ y · r ^ (n+1)` for any `n > 0` -/

/-- `r` never satisfies the strongly-π-regular witness equation: `r ^ n ≠ y · r ^ (n+1)`, for any
`0 < n` and any `y`. -/
theorem no_destabilization_190 (n : ℕ) (hn : 0 < n) (y : (R_191 prm)) :
    r_191 prm ^ n ≠ y * r_191 prm ^ (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  intro heq
  have hshift : r_191 prm ^ (m + 4) = y * r_191 prm ^ (m + 4 + 1) := by
    have h' : r_191 prm ^ (m + 1) * r_191 prm ^ 3 = y * r_191 prm ^ (m + 1 + 1) * r_191 prm ^ 3 := by rw [heq]
    rw [← pow_add, mul_assoc, ← pow_add] at h'
    rw [show m + 1 + 3 = m + 4 from by omega, show m + 1 + 1 + 3 = m + 4 + 1 from by omega] at h'
    exact h'
  have hpow := DartLean.AraStableRange.pow_eq_pow_mul_pow_add (r_191 prm) y (m + 4) hshift (m + 4)
  have h2 : r_191 prm ^ (m + 4) = y ^ (m + 4) * (r_191 prm ^ (m + 4)) ^ 2 := by
    rw [← pow_mul, show (m + 4) * 2 = m + 4 + (m + 4) from by ring]
    exact hpow
  exact r_191_pow_succ_ne_mul_sq (m + 3) (y ^ (m + 4))
    (by rw [show m + 3 + 1 = m + 4 from rfl]; exact h2)

/-! ### Assembly: `¬ P_45 R_191` -/

@[dart_ring_property]
theorem not_P_45_R_191 (prm : R_191.Param) : ¬ P_45 (R_191 prm) := by
  intro h
  have H : P_45 (R_191 prm)ᵐᵒᵖ := P_45.symmetric h
  obtain ⟨n, y, hn, hy⟩ := H (MulOpposite.op (r_191 prm))
  apply no_destabilization_190 n hn y.unop
  have hy' : MulOpposite.op (r_191 prm ^ n) = MulOpposite.op (y.unop * r_191 prm ^ (n + 1)) := by
    rw [MulOpposite.op_pow, MulOpposite.op_mul, MulOpposite.op_pow, MulOpposite.op_unop]
    exact hy
  exact MulOpposite.op_injective hy'

end DartLean
