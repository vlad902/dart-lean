module

public import DartLean.Slop.Rings.R_31.BergmanTranslation
public import DartLean.Slop.Rings.R_31.Def
public import DartLean.Slop.Rings.R_31.Basis

@[expose] public section

namespace DartLean

/-! # `RING_000031` fails ACC on right annihilators (`PROP_000089`, right)

DaRT records `PROP_000089` ("ACC annihilator") for `RING_000031` as `has_on_right = false`,
`origin: input`, cited to Chatters & Hajarnavis, *Rings with Chain Conditions*, p. 30.  (The
left-hand cell is `origin: derived` — from `Logic 116`, Goldie ⟺ ACC annihilator + finite uniform
dimension — so it is not proved here.)

`P_89.right R` is `P_89.left Rᵐᵒᵖ`, i.e. DaRT's own right-handed sentence: no strictly
ascending `ℕ`-chain of **right** annihilators of `R`.  The chain below refutes it.

## The chain

The book's sentence is

> To show that `R` has neither the a.c.c. nor the d.c.c. for right annihilators we note that if
> `t ∈ T*` then `tR = r(ct⁻¹)`.

so one wants a sequence in `T*` whose values at the separating point `p` decrease strictly to
`p`.  The **rational translations** supply one outright (`AnalyticTrans.shift_mem_bergmanG`):
with `aₙ = 2^{-(n+1)}` put

  `tₙ = (x ↦ x + aₙ)`,  `sₙ = (x ↦ x + (1 − aₙ))`,

both in `T` (their values at `p` are `p + aₙ` and `p + 1 − aₙ`, both in `[p, p + 1)`).  Since
`aₙ = 2 aₙ₊₁`, the three identities that drive everything are identities between translations:

* `sₙ₊₁ = tₙ₊₁ sₙ`  — so `r.ann sₙ ⊆ r.ann sₙ₊₁`;
* `sₙ₊₁ tₙ₊₁ = c`   — which is `0` in `R = KS/cKS`, so `tₙ₊₁ ∈ r.ann sₙ₊₁`;
* `sₙ tₙ₊₁ = sₙ₊₁`  — which is a basis element of `R`, hence **nonzero**, so `tₙ₊₁ ∉ r.ann sₙ`.

Thus `r.ann s₀ ⊊ r.ann s₁ ⊊ ⋯` is a strictly ascending chain of right annihilators.

The one structural input is that a basis element `t ∈ T` is nonzero in `R` — i.e. that `T` really
is a `K`-basis, as far as non-vanishing goes.  That is `DartLean.R_31.basisElem_ne_zero_of_mem_T` below, the exact
generalization of `R_31.one_notMem_cKS` from `Def.lean`: every element of `cKS` has support in
`cS`, which is disjoint from `T`.
-/

namespace R_31

open AnalyticTrans

/-! ### Basis elements indexed by `T` are nonzero -/

/-! ### The rational translations inside `S` -/

/-- `x ↦ x + q`, as an element of `S` (for `0 ≤ q`): it lies in `G` because `q` is rational, and
it does not move `p` downwards. -/
noncomputable def shiftS (prm : Param.{u}) (q : ℚ) (hq : 0 ≤ q) : S prm :=
  ⟨AnalyticTrans.shift (q : ℝ),
    mem_S_of (by
      rw [AnalyticTrans.shift_apply]
      have : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith) (AnalyticTrans.shift_mem_bergmanG q)⟩

@[simp] theorem coe_shiftS {prm : Param.{u}} (q : ℚ) (hq : 0 ≤ q) :
    ((shiftS prm q hq : S prm) : AnalyticTrans) = AnalyticTrans.shift (q : ℝ) := rfl

theorem shiftS_mul {prm : Param.{u}} (q r : ℚ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    shiftS prm q hq * shiftS prm r hr = shiftS prm (q + r) (by linarith) := by
  refine Subtype.ext ?_
  change AnalyticTrans.shift (q : ℝ) * AnalyticTrans.shift (r : ℝ)
    = AnalyticTrans.shift (((q + r : ℚ)) : ℝ)
  rw [AnalyticTrans.shift_mul_shift]
  norm_cast

theorem shiftS_one {prm : Param.{u}} : shiftS prm 1 zero_le_one = cS prm := by
  refine Subtype.ext ?_
  change AnalyticTrans.shift ((1 : ℚ) : ℝ) = AnalyticTrans.c
  rw [Rat.cast_one, AnalyticTrans.shift_one]

theorem shiftS_mem_T {prm : Param.{u}} {q : ℚ} (hq : 0 ≤ q) (hq1 : q < 1) :
    shiftS prm q hq ∈ T prm := by
  rw [mem_T, coe_shiftS, AnalyticTrans.shift_apply]
  have : (q : ℝ) < 1 := by exact_mod_cast hq1
  linarith

/-! ### The chain -/

/-- `aₙ = 2^{-(n+1)}`. -/
def dy (n : ℕ) : ℚ := 1 / 2 ^ (n + 1)

theorem dy_pos (n : ℕ) : 0 < dy n := by
  rw [dy]
  positivity

theorem dy_lt_one (n : ℕ) : dy n < 1 := by
  rw [dy, div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (Nat.succ_ne_zero n)

theorem dy_succ (n : ℕ) : dy n = 2 * dy (n + 1) := by
  rw [dy, dy, pow_succ]
  ring

/-- `tₙ = (x ↦ x + 2^{-(n+1)}) ∈ T`. -/
noncomputable def tEl (prm : Param.{u}) (n : ℕ) : S prm :=
  shiftS prm (dy n) (dy_pos n).le

/-- `sₙ = (x ↦ x + (1 − 2^{-(n+1)})) ∈ T`. -/
noncomputable def sEl (prm : Param.{u}) (n : ℕ) : S prm :=
  shiftS prm (1 - dy n) (by linarith [(dy_lt_one n)])

theorem tEl_mem_T {prm : Param.{u}} (n : ℕ) : tEl prm n ∈ T prm :=
  shiftS_mem_T _ (dy_lt_one n)

theorem sEl_mem_T {prm : Param.{u}} (n : ℕ) : sEl prm n ∈ T prm :=
  shiftS_mem_T _ (by linarith [dy_pos n])

/-- `tₙ₊₁ sₙ = sₙ₊₁`, because `aₙ = 2 aₙ₊₁`. -/
theorem tEl_mul_sEl {prm : Param.{u}} (n : ℕ) :
    tEl prm (n + 1) * sEl prm n = sEl prm (n + 1) := by
  rw [tEl, sEl, shiftS_mul]
  congr 1
  have := dy_succ n
  linarith

/-- `sₙ₊₁ tₙ₊₁ = c`, which is `0` in `R = KS/cKS`. -/
theorem sEl_mul_tEl_succ {prm : Param.{u}} (n : ℕ) :
    sEl prm (n + 1) * tEl prm (n + 1) = cS prm := by
  rw [sEl, tEl, shiftS_mul, ← shiftS_one]
  congr 1
  ring

/-- `sₙ tₙ₊₁ = sₙ₊₁`, a basis element of `R`, hence nonzero there. -/
theorem sEl_mul_tEl_succ' {prm : Param.{u}} (n : ℕ) :
    sEl prm n * tEl prm (n + 1) = sEl prm (n + 1) := by
  rw [sEl, tEl, shiftS_mul]
  congr 1
  have := dy_succ n
  linarith

/-- The `n`-th right annihilator of the chain, as the element of `R` it annihilates. -/
noncomputable def sRing (prm : Param.{u}) (n : ℕ) : R_31 prm := basisElem prm (sEl prm n)

/-- The witness separating stage `n + 1` from stage `n`. -/
noncomputable def tRing (prm : Param.{u}) (n : ℕ) : R_31 prm := basisElem prm (tEl prm n)

theorem sRing_succ_eq {prm : Param.{u}} (n : ℕ) :
    sRing prm (n + 1) = tRing prm (n + 1) * sRing prm n := by
  rw [sRing, tRing, sRing, DartLean.R_31.basisElem_mul_eq, tEl_mul_sEl]

theorem sRing_mul_tRing_self {prm : Param.{u}} (n : ℕ) :
    sRing prm (n + 1) * tRing prm (n + 1) = 0 := by
  rw [sRing, tRing, DartLean.R_31.basisElem_mul_eq, sEl_mul_tEl_succ]
  exact basisElem_eq_zero_of_notMem_T cS_notMem_T

theorem sRing_mul_tRing_succ {prm : Param.{u}} (n : ℕ) :
    sRing prm n * tRing prm (n + 1) = sRing prm (n + 1) := by
  rw [sRing, tRing, sRing, DartLean.R_31.basisElem_mul_eq, sEl_mul_tEl_succ']

theorem sRing_ne_zero {prm : Param.{u}} (n : ℕ) : sRing prm n ≠ 0 :=
  DartLean.R_31.basisElem_ne_zero_of_mem_T (sEl_mem_T n)

end R_31

end DartLean
