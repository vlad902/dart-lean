module

public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The *left*-handed form of strong π-regularity in `R`: `xⁿ = y xⁿ⁺¹` (i.e. `Rxⁿ = Rxⁿ⁺¹`),
obtained from `P_45 Rᵐᵒᵖ` by unopping. -/
theorem T_124_leftPiReg_of_op (h : P_45 Rᵐᵒᵖ) :
    ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = y * x ^ (n + 1) := by
  intro x
  obtain ⟨n, y, hn, hy⟩ := h (MulOpposite.op x)
  refine ⟨n, MulOpposite.unop y, hn, ?_⟩
  have := congrArg MulOpposite.unop hy
  simpa using this

/-- The same left-handed form, but for `Rᵐᵒᵖ`, obtained from `P_45 R` by opping. It is the
`Rᵐᵒᵖ`-instance of `T_124_leftPiReg_of_op` that does *not* need Dischinger's theorem. -/
theorem T_124_opLeftPiReg (h : P_45 R) :
    ∀ x : Rᵐᵒᵖ, ∃ (n : ℕ) (y : Rᵐᵒᵖ), 0 < n ∧ x ^ n = y * x ^ (n + 1) := by
  intro x
  obtain ⟨n, y, hn, hy⟩ := h (MulOpposite.unop x)
  refine ⟨n, MulOpposite.op y, hn, ?_⟩
  apply MulOpposite.unop_injective
  simpa using hy

/-- Core half of DART `LOG_000124`: a ring that is strongly π-regular *on the left* is
co-Hopfian, in the handedness in which both properties are written in this repo.

The hypothesis is the left-handed strong π-regularity `∀ x, ∃ n > 0, ∃ y, xⁿ = y xⁿ⁺¹` (i.e.
`Rxⁿ = Rxⁿ⁺¹`), and `P_83.left R` is `∀ x, (∀ y, y * x = 0 → y = 0) → IsUnit x` (zero *left*
annihilator forces a unit).

Proof: if `x` has zero left annihilator then so does every power `xᵏ` (induct, peeling one `x`
at a time). Left strong π-regularity gives `xⁿ = y xⁿ⁺¹ = (y * x) * xⁿ`, so `(y * x - 1) * xⁿ = 0`
and hence `y * x = 1`. Then `(x * y - 1) * x = x * (y * x) - x = 0`, so `x * y = 1` as well and
`x` is a unit. -/
theorem T_124_core (h : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = y * x ^ (n + 1)) :
    P_83.left R := by
  intro x hx
  -- Zero left annihilator passes to every power of `x`.
  have hpow : ∀ k : ℕ, ∀ y : R, y * x ^ k = 0 → y = 0 := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
        intro y hy
        refine ih y (hx _ ?_)
        rw [pow_succ] at hy
        rwa [← mul_assoc] at hy
  obtain ⟨n, y, _, hy⟩ := h x
  -- `(y * x - 1) * xⁿ = 0`, hence `y * x = 1`.
  have h1 : (y * x - 1) * x ^ n = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← pow_succ', ← hy, sub_self]
  have hyx : y * x = 1 := sub_eq_zero.mp (hpow n _ h1)
  -- `(x * y - 1) * x = 0`, hence `x * y = 1`.
  have h2 : (x * y - 1) * x = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hyx, mul_one, sub_self]
  have hxy : x * y = 1 := sub_eq_zero.mp (hx _ h2)
  exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩

/-- DART `LOG_000124`: *"ring is strongly π-regular `===>` ring is co-Hopfian on the left and
right."*

DART gives the hypothesis `PROP_000045` side code `0` (no side — it is recorded `symmetric: true`)
and the conclusion `PROP_000083` side code `1` ("on the left **and** right"), so the conclusion is
the conjunction `P_83.left R ∧ P_83.right R`.

**Where the two-sidedness comes from.** `P_83.left R` is co-Hopfian-ness on the left (zero *left*
annihilator forces a unit), and `T_124_core`'s argument needs `Rxⁿ ⊇ Rxⁿ⁺¹ ⊇ …` to stabilize, so
that `xⁿ = y xⁿ⁺¹` and `(y x - 1) xⁿ = 0`.  DART's `PROP_000045`, on the other hand, is the
*right*-handed strong π-regularity `xⁿR = xⁿ⁺¹R`.  Bridging the two sides *is* Dischinger's
theorem (1976), which is exactly what `P_45.symmetric` records; hence the `.left` conjunct goes
through `T_124_leftPiReg_of_op (P_45.symmetric h)`.

The `.right` conjunct, by contrast, is Dischinger-free: `P_83.left Rᵐᵒᵖ` needs left strong
π-regularity of `Rᵐᵒᵖ`, which is literally `P_45 R` transported by `MulOpposite.op`
(`T_124_opLeftPiReg`) — see `T_124_right` below.

`P_45.symmetric` is fully proved (via T. Y. Lam's simplification of Dischinger's argument, see
`P45.dischinger_key_lemma` in `DartLean/Slop/RingProperties/P_45/Def.lean`), so no gap is
introduced here. -/
@[dart_ring_theorem]
theorem T_124 : P_45 R → P_83.left R ∧ P_83.right R :=
  fun h => ⟨T_124_core (T_124_leftPiReg_of_op (P_45.symmetric h)),
    T_124_core (R := Rᵐᵒᵖ) (T_124_opLeftPiReg h)⟩

/-- The Dischinger-free half of `T_124`, exported so the elementary content is usable without
appealing to `P_45.symmetric` at all. Since `P_83` is formalized left-handedly while `P_45` is
DART's right-handed strong π-regularity, it is the `.right` conjunct that is elementary. -/
theorem T_124_right : P_45 R → P_83.right R :=
  fun h => T_124_core (R := Rᵐᵒᵖ) (T_124_opLeftPiReg h)

end DartLean
