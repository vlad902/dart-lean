module

public import DartLean.Slop.Rings.R_100018.Def
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.RingTheorems.T_496
public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Matrix.QuiverAsymmetry

@[expose] public section

/-! # `R_100018 = B × M₂(B)ᵐᵒᵖ`: properties

`R_100018` is a full corner of `R_100017` (`fullCornerOf_R_100018_R_100017`) but is not anti-automorphic
(`not_P_162_R_100018`), hence not involutive (`not_P_163_R_100018`): it has a nonzero square-zero `x`
whose left multiples lie in `{0, x}` while some right multiple does not (`x = (E₀₁ + E₀₂, 0)`),
but no nonzero square-zero element with the mirror behaviour (`M₂(-)` kills the second factor and
`B` has none: `R_100018.not_asymRight_QB`). -/

namespace DartLean

open QuiverAsymmetry R_100017

namespace R_100018

theorem asymLeft_QB : AsymLeft QB := by
  refine ⟨QB.mk 0 1 1 0 0, ?_, ?_, fun t => ?_, QB.mk 0 0 0 1 0, ?_, ?_⟩
  · rw [QB.zero_eq_mk, Ne, QB.mk_eq_mk]; decide
  · rw [QB.mk_mul, QB.zero_eq_mk, QB.mk_eq_mk]; decide
  · rw [QB.eq_mk t, QB.mk_mul, QB.zero_eq_mk, QB.mk_eq_mk, QB.mk_eq_mk]
    generalize t.val 0 0 = a
    generalize t.val 0 1 = b
    generalize t.val 0 2 = c
    generalize t.val 1 1 = d
    generalize t.val 2 2 = f
    revert a b c d f; decide
  · rw [QB.mk_mul, QB.zero_eq_mk, Ne, QB.mk_eq_mk]; decide
  · rw [QB.mk_mul, Ne, QB.mk_eq_mk]; decide

/-- In `B`, a square-zero `x` all of whose *right* multiples lie in `{0, x}` has all of its left
multiples in `{0, x}` too. -/
theorem not_asymRight_QB (x : QB) (hxx : x * x = 0) (ht : ∀ t, x * t = 0 ∨ x * t = x)
    (s : QB) : s * x = 0 ∨ s * x = x := by
  have h1 := ht (QB.mk 0 0 0 1 0)
  have h2 := ht (QB.mk 0 0 0 0 1)
  rw [QB.eq_mk x] at hxx h1 h2 ⊢
  rw [QB.eq_mk s]
  simp only [QB.mk_mul, QB.zero_eq_mk, QB.mk_eq_mk] at hxx h1 h2 ⊢
  generalize x.val 0 0 = a at *
  generalize x.val 0 1 = b at *
  generalize x.val 0 2 = c at *
  generalize x.val 1 1 = d at *
  generalize x.val 2 2 = f at *
  have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨rfl, rfl, rfl, hbc⟩ : a = 0 ∧ d = 0 ∧ f = 0 ∧ (b = 0 ∨ c = 0) := by
    rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> rcases z2 c with rfl | rfl <;>
      rcases z2 d with rfl | rfl <;> rcases z2 f with rfl | rfl <;> simp_all
  generalize s.val 0 0 = a'
  generalize s.val 0 1 = b'
  generalize s.val 0 2 = c'
  generalize s.val 1 1 = d'
  generalize s.val 2 2 = f'
  clear hxx h1 h2 ht
  rcases hbc with rfl | rfl <;> decide +revert

end R_100018

/-- `R_100018 = B × M₂(B)ᵐᵒᵖ` is the full corner of `R_100017 = M₂(B) × M₂(B)ᵐᵒᵖ` at `(E₀₀, 1)`. -/
theorem fullCornerOf_R_100018_R_100017 : FullCornerOf R_100018 R_100017 :=
  fullCornerOf_prod (MatrixPatterns.fullCornerOf (by norm_num)) (fullCornerOf_self _)

theorem asymLeft_R_100018 : AsymLeft R_100018 := by
  obtain ⟨x, hx0, hxx, ht, s, hs0, hsx⟩ := R_100018.asymLeft_QB
  refine ⟨(x, 0), fun h => hx0 (congrArg Prod.fst h), Prod.ext hxx (mul_zero _),
    fun t => ?_, (s, 0), fun h => hs0 (congrArg Prod.fst h),
    fun h => hsx (congrArg Prod.fst h)⟩
  rcases ht t.1 with h | h
  · left; exact Prod.ext h (mul_zero _)
  · right; exact Prod.ext h (mul_zero _)

theorem not_asymLeft_op_R_100018 : ¬ AsymLeft R_100018ᵐᵒᵖ := by
  rintro ⟨x, -, hxx, ht, s, hs0, hsx⟩
  set y := x.unop with hy
  have ht' : ∀ t : QB × QCᵐᵒᵖ, y * t = 0 ∨ y * t = y := by
    intro t
    rcases ht (MulOpposite.op t) with h | h
    · left; simpa using congrArg MulOpposite.unop h
    · right; simpa using congrArg MulOpposite.unop h
  -- the matrix component vanishes
  have hm : y.2 = 0 := by
    have : y.2.unop = 0 := by
      refine matrix_eq_zero_of_left _ fun u => ?_
      rcases ht' (0, MulOpposite.op u) with h | h
      · left; simpa using congrArg (fun p => p.2.unop) h
      · right; simpa using congrArg (fun p => p.2.unop) h
    simpa using congrArg MulOpposite.op this
  have hb : ∀ t : QB, y.1 * t = 0 ∨ y.1 * t = y.1 := by
    intro t
    rcases ht' (t, 0) with h | h
    · left; exact congrArg Prod.fst h
    · right; exact congrArg Prod.fst h
  have hbb : y.1 * y.1 = 0 := by
    simpa using congrArg (fun p => (MulOpposite.unop p).1) hxx
  rcases R_100018.not_asymRight_QB y.1 hbb hb s.unop.1 with h | h
  · apply hs0
    apply MulOpposite.unop_injective
    exact Prod.ext (by simpa using h) (show _ * y.2 = 0 by rw [hm, mul_zero])
  · apply hsx
    apply MulOpposite.unop_injective
    exact Prod.ext (by simpa using h) (show _ * y.2 = y.2 by rw [hm, mul_zero])

theorem not_P_162_R_100018 : ¬ P_162 R_100018 :=
  not_P_162_of_asymmetry' (P := P_asym) asymLeft_R_100018 not_asymLeft_op_R_100018

theorem not_P_163_R_100018 : ¬ P_163 R_100018 := fun h => not_P_162_R_100018 (T_496 h)

end DartLean
