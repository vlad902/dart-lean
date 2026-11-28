module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingTheorems.T_101145

@[expose] public section

universe u

namespace DartLean

/-! # `T_101520` — π-regular ∧ top simple ∧ ¬Dedekind finite ⟹ von Neumann regular

**Statement.**  π-regular (`P_46`) ∧ top simple (`P_29`) ∧ not Dedekind finite (`¬P_41`) ⟹ von
Neumann regular (`P_14`).

**Proof.**  Elementary; no published source is known.

1. *Shift defect corners are regular.*  Let `B` be π-regular, `t s = 1`, `p = s t`, `d = 1 - p`,
   and `c ∈ d B d`.  Put `S = s² t`, `T = s t²`, `m = s c`, `X = S + m`.  Then `T S = p`,
   `p S = S p = S`, `T p = T`, `S d = 0`, `T m = 0`, `m S = m² = 0`, `m d = p m = m`, so
   `X^(k+1) = S^(k+1) + S^k m`.  With `E = p - S^(k+1) T^(k+1)` and `W = S^k m` one gets
   `E X^(k+1) = X^(k+1) d = W`; hence an inner inverse `Y` of `X^(k+1)` gives `W Y W = W`, and
   left multiplication by `t T^k` (using `t T^k S^k s = 1`) gives `c (Y S^k s) c = c`.
2. *The defect is full.*  Top simplicity and failure of Dedekind finiteness give
   `xᵢ yⱼ = δᵢⱼ` (`TopSimpleNotDF.exists_dual_pairs`, from `T_101145`).  With `s = y₁`,
   `t = x₁`, `d = 1 - y₁ x₁` we have `x₂ d y₂ = 1`.
3. *Regularity.*  For `a ∈ B` put `c = d (y₂ a x₂) d`.  Then `a = x₂ c y₂`, and an inner
   inverse `y` of `c` gives `a (x₂ d y d y₂) a = a`.

So `B_B` is a direct summand of the defect module `d B`, whose endomorphism ring `d B d` is
regular.  The argument shows more generally that a π-regular ring with a full shift defect
`1 - s t` (`t s = 1`) is regular.
-/

namespace PiRegularShiftDefect

variable {B : Type u} [Ring B]

/-- **Shift defect corners of a π-regular ring are regular.**  If `t s = 1`, every `c` in the
corner `(1 - s t) B (1 - s t)` has an inner inverse. -/
theorem exists_inner_inverse_of_mem_corner (hπ : P_46 B) {s t : B} (hts : t * s = 1) {c : B}
    (hc : (1 - s * t) * c * (1 - s * t) = c) : ∃ y : B, c * y * c = c := by
  obtain ⟨p, hp⟩ : ∃ p, p = s * t := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s * s * t := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = s * t * t := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = s * c := ⟨_, rfl⟩
  rw [← hp] at hc
  have hts' : ∀ x, t * (s * x) = x := fun x => by rw [← mul_assoc, hts, one_mul]
  have hps : p * s = s := by rw [hp, mul_assoc, hts, mul_one]
  have htp : t * p = t := by rw [hp, ← mul_assoc, hts, one_mul]
  have hpp : p * p = p := by rw [hp, mul_assoc, hts']
  have hdd : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, mul_sub, mul_sub, hpp, one_mul, mul_one, one_mul, sub_self, sub_zero]
  -- `c = c (1 - p)` and `c = (1 - p) c`
  have hcd : c * (1 - p) = c := by
    conv_lhs => rw [← hc]
    rw [mul_assoc, hdd, hc]
  have hdc : (1 - p) * c = c := by
    conv_lhs => rw [← hc]
    rw [← mul_assoc, ← mul_assoc, hdd, hc]
  have hcs : c * s = 0 := by
    rw [← hcd, mul_assoc, sub_mul, one_mul, hps, sub_self, mul_zero]
  have htc : t * c = 0 := by
    rw [← hdc, ← mul_assoc, mul_sub, mul_one, htp, sub_self, zero_mul]
  have hcs' : ∀ x, c * (s * x) = 0 := fun x => by rw [← mul_assoc, hcs, zero_mul]
  have htc' : ∀ x, t * (c * x) = 0 := fun x => by rw [← mul_assoc, htc, zero_mul]
  have hTS : T * S = p := by rw [hT, hS, hp]; simp only [mul_assoc, hts']
  have hpS : p * S = S := by rw [hS, hp]; simp only [mul_assoc, hts']
  have hSp : S * p = S := by rw [hS, hp]; simp only [mul_assoc, hts']
  have hTp : T * p = T := by rw [hT, hp]; simp only [mul_assoc, hts']
  have hSd : S * (1 - p) = 0 := by rw [mul_sub, mul_one, hSp, sub_self]
  have hTm : T * m = 0 := by
    rw [hT, hm]; simp only [mul_assoc, hts', htc, mul_zero]
  have hmS : m * S = 0 := by rw [hm, hS]; simp only [mul_assoc, hcs', mul_zero]
  have hmm : m * m = 0 := by rw [hm]; simp only [mul_assoc, hcs', mul_zero]
  have hmd : m * (1 - p) = m := by rw [hm, mul_assoc, hcd]
  have hpm : p * m = m := by rw [hm, ← mul_assoc, hps]
  have hcomm : Commute p S := hpS.trans hSp.symm
  obtain ⟨X, hX⟩ : ∃ X, X = S + m := ⟨_, rfl⟩
  -- `X^(k+1) = S^(k+1) + S^k m`
  have hXpow : ∀ k : ℕ, X ^ (k + 1) = S ^ (k + 1) + S ^ k * m := by
    intro k
    induction k with
    | zero => simp [hX]
    | succ k ih =>
      rw [pow_succ X, ih, hX, mul_add, add_mul, add_mul, ← pow_succ, mul_assoc, hmS, mul_zero,
        mul_assoc, hmm, mul_zero, add_zero, add_zero]
  -- `T^(k+1) S^(k+1) = p`
  have hTSpow : ∀ k : ℕ, T ^ (k + 1) * S ^ (k + 1) = p := by
    intro k
    induction k with
    | zero => simp [hTS]
    | succ k ih =>
      rw [pow_succ T, pow_succ' S, mul_assoc, ← mul_assoc T, hTS,
        (hcomm.pow_right (k + 1)).eq, ← mul_assoc, ih, hpp]
  -- `T^(k+1) S^k = T`
  have hTSpow' : ∀ k : ℕ, T ^ (k + 1) * S ^ k = T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ T, pow_succ' S, mul_assoc, ← mul_assoc T, hTS, (hcomm.pow_right k).eq,
        ← mul_assoc, ih, hTp]
  -- `T^k S^k s = s`
  have hTSs : ∀ k : ℕ, T ^ k * S ^ k * s = s := by
    intro k
    cases k with
    | zero => simp
    | succ k => rw [hTSpow, hps]
  obtain ⟨Y, n, hn, hY⟩ := hπ X
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, W = S ^ k * m := ⟨_, rfl⟩
  have hXd : X ^ (k + 1) * (1 - p) = W := by
    rw [hXpow, add_mul, pow_succ, mul_assoc, hSd, mul_zero, zero_add, mul_assoc, hmd, hW]
  have hSkp : ∀ j : ℕ, S ^ (j + 1) * p = S ^ (j + 1) := fun j => by
    rw [pow_succ, mul_assoc, hSp]
  have hEX : (p - S ^ (k + 1) * T ^ (k + 1)) * X ^ (k + 1) = W := by
    have h1 : p * X ^ (k + 1) = S ^ (k + 1) + W := by
      rw [hXpow, mul_add, (hcomm.pow_right (k + 1)).eq, hSkp, ← mul_assoc,
        (hcomm.pow_right k).eq, mul_assoc, hpm, hW]
    have h2 : S ^ (k + 1) * T ^ (k + 1) * X ^ (k + 1) = S ^ (k + 1) := by
      rw [hXpow, mul_add, mul_assoc, hTSpow, hSkp, mul_assoc, ← mul_assoc (T ^ (k + 1)),
        hTSpow', hTm, mul_zero, add_zero]
    rw [sub_mul, h1, h2, add_sub_cancel_left]
  have hWYW : W * Y * W = W := by
    calc W * Y * W = (p - S ^ (k + 1) * T ^ (k + 1)) * X ^ (k + 1) * Y *
          (X ^ (k + 1) * (1 - p)) := by rw [hEX, hXd]
      _ = (p - S ^ (k + 1) * T ^ (k + 1)) * (X ^ (k + 1) * Y * X ^ (k + 1)) * (1 - p) := by
          simp only [mul_assoc]
      _ = W := by rw [hY, hEX, hW, mul_assoc, hmd]
  have htW : t * T ^ k * W = c := by
    rw [hW, hm]
    calc t * T ^ k * (S ^ k * (s * c)) = t * (T ^ k * S ^ k * s) * c := by
          simp only [mul_assoc]
      _ = c := by rw [hTSs, hts, one_mul]
  refine ⟨Y * S ^ k * s, ?_⟩
  calc c * (Y * S ^ k * s) * c = t * T ^ k * W * (Y * S ^ k * s) * c := by rw [htW]
    _ = t * T ^ k * W * Y * W := by rw [hW, hm]; simp only [mul_assoc]
    _ = c := by rw [mul_assoc (t * T ^ k * W), mul_assoc (t * T ^ k), ← mul_assoc W,
        hWYW, htW]

/-- A π-regular ring with `x₁ y₁ = 1`, `x₂ y₁ = 0`, `x₂ y₂ = 1` is von Neumann regular: the
shift defect `d = 1 - y₁ x₁` is full (`x₂ d y₂ = 1`). -/
theorem isVonNeumannRegular_of_dual_pairs (hπ : P_46 B) {x₁ x₂ y₁ y₂ : B}
    (h11 : x₁ * y₁ = 1) (h21 : x₂ * y₁ = 0) (h22 : x₂ * y₂ = 1) :
    IsVonNeumannRegular B := by
  set d := 1 - y₁ * x₁ with hd
  have hdd : d * d = d := by
    rw [hd, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul,
      show y₁ * x₁ * (y₁ * x₁) = y₁ * x₁ by rw [mul_assoc, ← mul_assoc x₁, h11, one_mul],
      sub_self, sub_zero]
  have hvu : x₂ * d * y₂ = 1 := by
    rw [hd, mul_sub, mul_one, sub_mul, h22, ← mul_assoc, h21, zero_mul, zero_mul, sub_zero]
  intro a
  obtain ⟨y, hy⟩ := exists_inner_inverse_of_mem_corner hπ h11 (c := d * (y₂ * a * x₂) * d)
    (by rw [← hd]; simp only [mul_assoc, hdd, ← mul_assoc d d])
  refine ⟨x₂ * d * y * d * y₂, ?_⟩
  calc a = x₂ * (d * (y₂ * a * x₂) * d) * y₂ := by
        calc a = (x₂ * d * y₂) * a * (x₂ * d * y₂) := by rw [hvu, one_mul, mul_one]
          _ = _ := by simp only [mul_assoc]
    _ = x₂ * (d * (y₂ * a * x₂) * d * y * (d * (y₂ * a * x₂) * d)) * y₂ := by rw [hy]
    _ = ((x₂ * d * y₂) * a) * (x₂ * d * y * d * y₂) * (a * (x₂ * d * y₂)) := by
        simp only [mul_assoc]
    _ = a * (x₂ * d * y * d * y₂) * a := by rw [hvu, one_mul, mul_one]

end PiRegularShiftDefect

variable {R : Type u} [Ring R]

/-- **T_101520** (matching `T_101520/LOG.yaml`, side codes `0:46 ∧ 0:29 ∧ ¬0:41 ⟹ 0:14`):
*π-regular ∧ top simple ∧ not Dedekind finite ⟹ von Neumann regular.* -/
@[dart_ring_theorem]
theorem T_101520 : P_46 R ∧ P_29 R ∧ ¬ P_41 R → P_14 R := by
  rintro ⟨h46, h29, h41⟩
  obtain ⟨x₁, x₂, y₁, y₂, h11, -, h21, h22⟩ := TopSimpleNotDF.exists_dual_pairs h29 h41
  exact PiRegularShiftDefect.isVonNeumannRegular_of_dual_pairs h46 h11 h21 h22

end DartLean
