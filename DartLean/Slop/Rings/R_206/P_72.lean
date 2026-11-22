module

public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.Rings.R_206.Def
import DartLean.Slop.Rings.R_206.Properties

@[expose] public section

namespace DartLean

/-! # `RING_000206` (the Kronecker algebra `Γ₂(ℤ)`) is Rickart on neither side

`R_206 = [[ℤ, ℤ²], [0, ℤ]]`, with `mk a b m * mk a' b' m' = mk (a a') (b b') (a m' + b' m)`.

**Left.** Take `x = [[0, (1,0)], [0, 2]]`.  Then `mk c d n * x = mk 0 (2d) (c·(1,0) + 2n)`, so
`l(x) = {mk c 0 n | c + 2n₁ = 0, n₂ = 0} = {mk (-2k) 0 (k, 0) | k ∈ ℤ}`.  Every element of `l(x)`
has *even* diagonal entry `c`, and an idempotent of `R_206` has `c² = c`, i.e. `c ∈ {0, 1}` — so the
only idempotent in `l(x)` is `0`, whose principal left ideal is `⊥`.  But `l(x)` contains the
nonzero `mk 2 0 (-1, 0)`, so `l(x)` is not a direct summand (`P7.isCompl_iff_eq_span`).

**Right.** The transpose witness `x' = [[2, (1,0)], [0, 0]]` works the same way:
`x' * mk c d n = mk (2c) 0 (2n + d·(1,0))`, so `r(x') = {mk 0 (-2k) (k, 0)}`, again with only the
idempotent `0` and containing the nonzero `mk 0 2 (-1, 0)`.

This matches DART's `has_on_left = has_on_right = false` for `PROP_000072` on `RING_000206`.  So `Γ₂(ℤ)` is
neither hereditary nor semihereditary on either side (rules: Rickart ⟸ semihereditary ⟸ hereditary),
and its global dimension is 2 (`R_206/Dimension.lean`). -/

namespace R_206

theorem val_injective : Function.Injective R_206N.val := fun _ _ h => h

theorem exists_mk (p : R_206) : ∃ (a b : ℤ) (m : R_206N), p = mk a b m :=
  ⟨_, _, _, (mk_fst_snd p).symm⟩

theorem mk_eq_zero_iff {a b : ℤ} {m : R_206N} : mk a b m = 0 ↔ a = 0 ∧ b = 0 ∧ m = 0 := by
  constructor
  · intro h
    have h1 : ((a, b) : ℤ × ℤ) = 0 := by rw [← fst_mk a b m, h]; exact TrivSqZeroExt.fst_zero
    have h2 : m = 0 := by rw [← snd_mk a b m, h]; exact TrivSqZeroExt.snd_zero
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ext ?_ ?_
    · rw [fst_mk]; exact TrivSqZeroExt.fst_zero.symm
    · rw [snd_mk]; exact TrivSqZeroExt.snd_zero.symm

/-- An idempotent of `R_206` has `c² = c` in its `(1,1)` entry, hence `c = 0` or `c = 1`; likewise
for the `(2,2)` entry. -/
theorem isIdempotentElem_diag {a b : ℤ} {m : R_206N} (h : IsIdempotentElem (mk a b m)) :
    (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by
  have h' : mk (a * a) (b * b) (a • m + b • m) = mk a b m := by
    rw [← mk_mul_mk]; exact h.eq
  have h1 : a * a = a := by
    have := congrArg (fun p : R_206 => p.fst.1) h'
    simpa using this
  have h2 : b * b = b := by
    have := congrArg (fun p : R_206 => p.fst.2) h'
    simpa using this
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp (show a * (a - 1) = 0 by rw [mul_sub, mul_one, h1, sub_self]) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rcases mul_eq_zero.mp (show b * (b - 1) = 0 by rw [mul_sub, mul_one, h2, sub_self]) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)

/-- DART's left witness `[[0, (1,0)], [0, 2]]`. -/
def xL : R_206 := mk 0 2 (R_206N.of (1, 0))

/-- The nonzero element of `l(xL)`. -/
def wL : R_206 := mk 2 0 (R_206N.of (-1, 0))

/-- The right witness `[[2, (1,0)], [0, 0]]`. -/
def xR : R_206 := mk 2 0 (R_206N.of (1, 0))

/-- The nonzero element of `r(xR)`. -/
def wR : R_206 := mk 0 2 (R_206N.of (-1, 0))

theorem wL_ne_zero : wL ≠ 0 := by
  intro h
  rw [wL, mk_eq_zero_iff] at h
  exact two_ne_zero h.1

theorem wR_ne_zero : wR ≠ 0 := by
  intro h
  rw [wR, mk_eq_zero_iff] at h
  exact two_ne_zero h.2.1

theorem wL_mul_xL : wL * xL = 0 := by
  rw [wL, xL, mk_mul_mk, mk_eq_zero_iff]
  refine ⟨by ring, by ring, val_injective ?_⟩
  rw [DartLean.R_206N.val_add, DartLean.R_206N.val_smul, DartLean.R_206N.val_smul, R_206N.val_of, R_206N.val_of, R_206N.val_zero]
  decide

theorem xR_mul_wR : xR * wR = 0 := by
  rw [wR, xR, mk_mul_mk, mk_eq_zero_iff]
  refine ⟨by ring, by ring, val_injective ?_⟩
  rw [DartLean.R_206N.val_add, DartLean.R_206N.val_smul, DartLean.R_206N.val_smul, R_206N.val_of, R_206N.val_of, R_206N.val_zero]
  decide

/-- Only `0` is an idempotent in `l(xL)`. -/
theorem eq_zero_of_isIdempotentElem_of_mul_xL {y : R_206} (hi : IsIdempotentElem y)
    (h : y * xL = 0) : y = 0 := by
  obtain ⟨c, d, n, rfl⟩ := exists_mk y
  rw [xL, mk_mul_mk, mk_eq_zero_iff] at h
  obtain ⟨-, hd, hn⟩ := h
  have hval := congrArg R_206N.val hn
  rw [DartLean.R_206N.val_add, DartLean.R_206N.val_smul, DartLean.R_206N.val_smul, R_206N.val_of, R_206N.val_zero] at hval
  have h1 : c + 2 * (R_206N.val n).1 = 0 := by
    have := congrArg Prod.fst hval
    simpa [mul_comm] using this
  have h2 : (R_206N.val n).2 = 0 := by
    have := congrArg Prod.snd hval
    simpa using this
  have hc := (isIdempotentElem_diag hi).1
  have hc0 : c = 0 := by rcases hc with h | h <;> omega
  have hn1 : (R_206N.val n).1 = 0 := by omega
  rw [mk_eq_zero_iff]
  refine ⟨hc0, by omega, val_injective ?_⟩
  rw [R_206N.val_zero]
  exact Prod.ext hn1 h2

/-- Only `0` is an idempotent in `r(xR)`. -/
theorem eq_zero_of_isIdempotentElem_of_xR_mul {y : R_206} (hi : IsIdempotentElem y)
    (h : xR * y = 0) : y = 0 := by
  obtain ⟨c, d, n, rfl⟩ := exists_mk y
  rw [xR, mk_mul_mk, mk_eq_zero_iff] at h
  obtain ⟨hc, -, hn⟩ := h
  have hval := congrArg R_206N.val hn
  rw [DartLean.R_206N.val_add, DartLean.R_206N.val_smul, DartLean.R_206N.val_smul, R_206N.val_of, R_206N.val_zero] at hval
  have h1 : 2 * (R_206N.val n).1 + d = 0 := by
    have := congrArg Prod.fst hval
    simpa [mul_comm] using this
  have h2 : (R_206N.val n).2 = 0 := by
    have := congrArg Prod.snd hval
    simpa using this
  have hd := (isIdempotentElem_diag hi).2
  have hd0 : d = 0 := by rcases hd with h | h <;> omega
  have hn1 : (R_206N.val n).1 = 0 := by omega
  rw [mk_eq_zero_iff]
  refine ⟨by omega, hd0, val_injective ?_⟩
  rw [R_206N.val_zero]
  exact Prod.ext hn1 h2

end R_206

/-- `PROP_000072` (Rickart) fails for `RING_000206` on the left: `l(xL)` contains the nonzero
`wL` but no nonzero idempotent, so it is not a direct summand. -/
@[dart_ring_property]
theorem not_P_72_left_R_206 : ¬ P_72.left R_206 := by
  intro h
  obtain ⟨e, he, hspan⟩ := P_72_left_iff_exists_isIdempotentElem.mp h R_206.xL
  have hmul : e * R_206.xL = 0 := by
    have : e ∈ leftAnnihilator ({R_206.xL} : Set R_206) := by
      rw [hspan]; exact Ideal.mem_span_singleton_self e
    simpa using this
  rw [R_206.eq_zero_of_isIdempotentElem_of_mul_xL he hmul,
    Ideal.span_singleton_eq_bot.mpr rfl] at hspan
  have hw : R_206.wL ∈ leftAnnihilator ({R_206.xL} : Set R_206) := by
    simpa using R_206.wL_mul_xL
  rw [hspan, Submodule.mem_bot] at hw
  exact R_206.wL_ne_zero hw

/-- `PROP_000072` (Rickart) fails for `RING_000206` on the right: `r(xR)` contains the nonzero
`wR` but no nonzero idempotent, so it is not a direct summand. -/
@[dart_ring_property]
theorem not_P_72_right_R_206 : ¬ P_72.right R_206 := by
  intro h
  obtain ⟨E, hE, hspan⟩ :=
    P_72_left_iff_exists_isIdempotentElem.mp h (MulOpposite.op R_206.xR)
  have hEidem : IsIdempotentElem E.unop := by
    have := congrArg MulOpposite.unop hE.eq
    simpa [IsIdempotentElem] using this
  have hmul : R_206.xR * E.unop = 0 := by
    have : E ∈ leftAnnihilator ({MulOpposite.op R_206.xR} : Set R_206ᵐᵒᵖ) := by
      rw [hspan]; exact Ideal.mem_span_singleton_self E
    rw [mem_leftAnnihilator_singleton] at this
    exact MulOpposite.op_injective (by simpa using this)
  have hE0 : E = 0 := by
    refine MulOpposite.unop_injective ?_
    rw [R_206.eq_zero_of_isIdempotentElem_of_xR_mul hEidem hmul]
    rfl
  rw [hE0, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
  have hw : MulOpposite.op R_206.wR ∈
      leftAnnihilator ({MulOpposite.op R_206.xR} : Set R_206ᵐᵒᵖ) := by
    rw [mem_leftAnnihilator_singleton, ← MulOpposite.op_mul, R_206.xR_mul_wR]
    rfl
  rw [hspan, Submodule.mem_bot] at hw
  exact R_206.wR_ne_zero (MulOpposite.op_injective hw)

end DartLean
