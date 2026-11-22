module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_112.Regular
import Mathlib.Algebra.Polynomial.Roots
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.FreeAlgebra.FreeAlgebraStar
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! # `R_112`: ring-property facts

Proofs of `P_m` facts about `R_112` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000009` ("prime") for `RING_000112` = `ℚ⟨a, b⟩/(a²)`.**  DART records `true`, reason
"If `c, d ≠ 0`, then `cbd` is also not `0` (the pair of the longest words in `c` and `d` can't
cancel with anything else)".

That is exactly the argument formalized here, against the monomial normal form of
`NormalForm.lean`: `u := c·b` is nonzero (right multiplication by `b` appends the letter `b`, and
is injective) and *every* word of `u` ends in `b`, so no concatenation of a word of `u` with a
word of `d` can create the forbidden factor `aa`.  The coefficient of `w₀ ++ w₁` in `u·d`, for
`w₀`, `w₁` of maximal length, is then the product of the two leading coefficients
(`R_112.ev_mul_top_coeff`), which is nonzero. -/
@[dart_ring_property]
theorem P_9_R_112 : P_9 R_112 := by
  dsimp [P_9]
  intro c d h
  by_contra hcd
  have hc : c ≠ 0 := fun hc => hcd (Or.inl hc)
  have hd : d ≠ 0 := fun hd => hcd (Or.inr hd)
  exact R_112.mul_ne_zero_of_endSupp_one (R_112.ev_mul_b_mem c)
    (fun h0 => hc (R_112.mul_b_eq_zero h0)) hd (h R_112.b)

end

section

/-- DART records `PROP_000010` (reduced) as **false** for `RING_000112`: `a ≠ 0` but `a² = 0`. -/
@[dart_ring_property]
theorem not_P_10_R_112 : ¬ P_10 R_112 := by
  dsimp [P_10]
  intro h
  exact R_112.a_ne_zero (h.eq_zero R_112.a ⟨2, by rw [pow_two]; exact R_112.a_mul_a⟩)

end

section

open Polynomial

/-! ### `RING_000112` (`ℚ⟨a, b⟩/(a²)`) does **not** have stable range 1

DART records `false` on both sides, with reason "There is no `y` so that `b + y(1 - b²)` is a
unit": `b · b + (1 - b²) = 1` is a unimodular relation, and no `y` makes `b + y(1 - b²)` a unit.

Proof: kill `a` (`R_112.killA : R_112 ↠ ℚ[X]`, `a ↦ 0`, `b ↦ X`).  A unit maps to a unit, so
`X + s(1 - X²)` would be a unit of `ℚ[X]`, i.e. a constant `c`; evaluating at `1` gives `c = 1`
and at `-1` gives `c = -1`. -/

/-- `PROP_000027` (stable range 1) **fails** for `RING_000112`, matching DART. -/
@[dart_ring_property]
theorem not_P_27_R_112 : ¬ P_27 R_112 := by
  refine StableRangeRefute.not_isStableRange1_of_hom (R_112.killA : R_112 →+* ℚ[X])
    R_112.b (1 - R_112.b ^ 2) R_112.b (by noncomm_ring) ?_
  intro s
  have hb : (R_112.killA : R_112 →+* ℚ[X]) R_112.b = X := R_112.killA_b
  rw [hb, map_sub, map_one, map_pow, hb]
  exact StableRangeRefute.not_isUnit_X_add_mul_one_sub_X_sq s

end

section

namespace Coaction

variable {k R : Type*} [CommRing k] [Ring R] (G : Coaction k R) {n : Type*}

/-- The grade-`d` component of a matrix over a connected-graded ring, taken entrywise. -/
noncomputable def dgM (d : ℕ) (F : Matrix n n R) : Matrix n n R := F.map (G.dg d)

theorem dgM_mul [Fintype n] (d : ℕ) (F H : Matrix n n R) :
    G.dgM d (F * H) = ∑ p ∈ Finset.antidiagonal d, G.dgM p.1 F * G.dgM p.2 H := by
  ext i j
  simp only [dgM, Matrix.map_apply, Matrix.mul_apply, Matrix.sum_apply, G.dg_sum, G.dg_mul]
  exact Finset.sum_comm

theorem dgM_zero_eq (F : Matrix n n R) : G.dgM 0 F = (F.map G.eps).map G.incl := by
  ext i j
  simp [dgM, G.dg_zero_eq_eps]

theorem eq_zero_of_dgM_eq_zero {F : Matrix n n R} (h : ∀ d, G.dgM d F = 0) : F = 0 := by
  ext i j
  exact G.eq_zero_of_dg_eq_zero fun d => by simpa [dgM] using congrFun (congrFun (h d) i) j

/-- The matrix version of `eq_zero_of_isIdempotentElem_of_eps_eq_zero`: an idempotent matrix
whose entrywise augmentation vanishes is `0`. -/
theorem matrix_eq_zero_of_isIdempotentElem [Fintype n] {F : Matrix n n R} (hF : IsIdempotentElem F)
    (h0 : F.map G.eps = 0) : F = 0 := by
  refine G.eq_zero_of_dgM_eq_zero fun d => ?_
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [G.dgM_zero_eq, h0, Matrix.map_zero _ (map_zero _)]
    · conv_lhs => rw [← hF.eq]
      rw [dgM_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum := Finset.mem_antidiagonal.mp hp
      rcases Nat.lt_or_ge p.1 d with h | h
      · rw [ih p.1 h, zero_mul]
      · have hp2 : p.2 = 0 := by omega
        rw [hp2, G.dgM_zero_eq, h0, Matrix.map_zero _ (map_zero _), mul_zero]

include G in
/-- **A connected `ℕ`-graded ring over a stably finite base is stably finite.**  If `XY = 1` in
`Mₙ(R)`, the augmentation gives `ε(X)ε(Y) = 1` in `Mₙ(k)`, hence `ε(Y)ε(X) = 1`; so `1 - YX` is
an idempotent with vanishing augmentation, which is `0` by the lowest-degree argument. -/
theorem isStablyFiniteRing [IsStablyFiniteRing k] : IsStablyFiniteRing R where
  isDedekindFiniteMonoid m := ⟨fun {X Y} hXY => by
    have hε : Y.map G.eps * X.map G.eps = 1 := by
      apply mul_eq_one_symm
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hXY, map_one]
    have hidem : IsIdempotentElem (1 - Y * X) := by
      refine IsIdempotentElem.one_sub ?_
      change Y * X * (Y * X) = Y * X
      rw [mul_assoc, ← mul_assoc X, hXY, one_mul]
    have h0 : (1 - Y * X).map G.eps = 0 := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, map_mul, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hε, sub_self]
    exact (sub_eq_zero.mp (G.matrix_eq_zero_of_isIdempotentElem hidem h0)).symm⟩

end Coaction

/-- **`PROP_000042` ("stably finite") holds for `RING_000112` = `ℚ⟨a, b⟩/(a²)`**: it is
connected-graded by word length (`G_112`) over the field `ℚ`
(`Coaction.isStablyFiniteRing`). -/
@[dart_ring_property]
theorem P_42_R_112 : P_42 R_112 := by
  dsimp [P_42]
  exact G_112.isStablyFiniteRing

end

section

/-! ### `PROP_000089` (ACC on annihilators) for `RING_000112 = ℚ⟨a, b⟩/(a²)`

DART records the cell as true on both sides, with the reason

> *by considering a general element `q + ar + bs`, one can see it is left regular or else its
> left annihilator is `Ra`.*

`DartLean/Slop/Rings/R_112/Regular.lean` proves exactly that: `leftAnnihilator_cases` says the
left annihilator of **any** subset of `R_112` is one of the three sets `{0}`, `l.ann(a) = R·a`,
`R`.  A chain of annihilators therefore takes at most three values, so any four consecutive
members of an ascending chain repeat one — and the chain stops ascending there.

The right-handed half is the same statement transported along the word-reversal
anti-automorphism `R_112.revEquiv : R_112 ≃+* R_112ᵐᵒᵖ` (`Op.lean`). -/

/-- `PROP_000089` ("ACC annihilator") holds for `RING_000112` on the left: there are only three
left annihilators, so no chain of them ascends strictly forever. -/
@[dart_ring_property]
theorem P_89_left_R_112 : P_89.left R_112 := by
  classical
  intro f hann hmono
  have hmono' : Monotone f := monotone_nat_of_le_succ hmono
  set S : Finset (Set R_112) :=
    {{0}, {y : R_112 | y * R_112.a = 0}, Set.univ} with hS
  have hmaps : ∀ n ∈ Finset.range 4, f n ∈ S := by
    intro n _
    obtain ⟨X, hX⟩ := hann n
    rcases R_112.leftAnnihilator_cases X with h | h | h <;>
      · rw [hX, h, hS]; simp
  have hcard : S.card < (Finset.range 4).card := by
    have h2 : ({{y : R_112 | y * R_112.a = 0}, Set.univ} : Finset (Set R_112)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have h1 : S.card ≤ 3 := by
      rw [hS]
      exact le_trans (Finset.card_insert_le _ _) (by omega)
    rw [Finset.card_range]
    omega
  obtain ⟨i, _, j, _, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, hfij ▸ hmono' h⟩
  · exact ⟨j, hfij ▸ hmono' h⟩

/-- `PROP_000089` ("ACC annihilator") holds for `RING_000112` on the right, by transporting the
left-handed statement along the word-reversal anti-automorphism. -/
@[dart_ring_property]
theorem P_89_right_R_112 : P_89.right R_112 :=
  P_89.well_defined R_112.revEquiv P_89_left_R_112

end

section

open R_112

/-! ### `PROP_000094` ("Ore ring") fails for `RING_000112 = ℚ⟨a, b⟩/(a²)`, on both sides

DART records `false` on both sides, with reasons `Sa ∩ Rb ⊆ Ra ∩ Rb = {0}` (left) and
`aS ∩ bR ⊆ aR ∩ bR = {0}` (right).  That is exactly the argument here.

Take `r = a` and `s = b` (`b` is a regular element: left multiplication by `b` prepends a letter
and right multiplication appends one, both injectively).  The left Ore condition would give a
regular `s'` and some `n` with `s'·a = n·b`; the left side lies in `Ra`, the right side in `Rb`,
and `Ra ∩ Rb = 0`, so `s'·a = 0`.  But `s'` is regular, so `a = 0` — false. -/

theorem b_mem_nonZeroDivisors : R_112.b ∈ nonZeroDivisors R_112 :=
  ⟨fun _ h => b_mul_eq_zero h, fun _ h => mul_b_eq_zero h⟩

theorem op_b_mem_nonZeroDivisors : MulOpposite.op R_112.b ∈ nonZeroDivisors R_112ᵐᵒᵖ := by
  constructor
  · intro x h
    have h' : x.unop * R_112.b = 0 := congrArg MulOpposite.unop h
    exact MulOpposite.unop_injective (mul_b_eq_zero h')
  · intro x h
    have h' : R_112.b * x.unop = 0 := congrArg MulOpposite.unop h
    exact MulOpposite.unop_injective (b_mul_eq_zero h')

@[dart_ring_property]
theorem not_P_94_left_R_112 : ¬ P_94.left R_112 := by
  rintro ⟨inst⟩
  have he := OreLocalization.ore_eq (S := nonZeroDivisors R_112) R_112.a
    ⟨R_112.b, b_mem_nonZeroDivisors⟩
  set s' := OreLocalization.oreDenom (S := nonZeroDivisors R_112) R_112.a
    ⟨R_112.b, b_mem_nonZeroDivisors⟩ with hs'
  have h0 : (s' : R_112) * R_112.a = 0 := mul_a_eq_zero_of_eq_mul_b he
  exact R_112.a_ne_zero (s'.property.1 R_112.a h0)

@[dart_ring_property]
theorem not_P_94_right_R_112 : ¬ P_94.right R_112 := by
  rintro ⟨inst⟩
  have he := OreLocalization.ore_eq (S := nonZeroDivisors R_112ᵐᵒᵖ) (MulOpposite.op R_112.a)
    ⟨MulOpposite.op R_112.b, op_b_mem_nonZeroDivisors⟩
  set s' := OreLocalization.oreDenom (S := nonZeroDivisors R_112ᵐᵒᵖ) (MulOpposite.op R_112.a)
    ⟨MulOpposite.op R_112.b, op_b_mem_nonZeroDivisors⟩ with hs'
  have he' : R_112.a * (s' : R_112ᵐᵒᵖ).unop
      = R_112.b * (OreLocalization.oreNum (S := nonZeroDivisors R_112ᵐᵒᵖ)
        (MulOpposite.op R_112.a) ⟨MulOpposite.op R_112.b, op_b_mem_nonZeroDivisors⟩).unop := by
    exact congrArg MulOpposite.unop he
  have h0 : R_112.a * (s' : R_112ᵐᵒᵖ).unop = 0 := a_mul_eq_zero_of_eq_b_mul he'
  refine R_112.a_ne_zero (MulOpposite.op_injective ?_)
  refine s'.property.1 (MulOpposite.op R_112.a) ?_
  have hop : (s' : R_112ᵐᵒᵖ) * MulOpposite.op R_112.a
      = MulOpposite.op (R_112.a * (s' : R_112ᵐᵒᵖ).unop) := rfl
  rw [hop, h0]
  rfl

end

section

/-- `ℚ⟨a, b⟩` is countable (words in two letters with rational coefficients). -/
theorem countable_R_112Free : Countable R_112Free := by
  have h1 : Countable (FreeMonoid (Fin 2)) := Function.Injective.countable (f := FreeMonoid.toList) (fun _ _ => FreeMonoid.ext)
  have h2 : Countable (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) (fun a b => by
      cases a; cases b; simp)
  exact Countable.of_equiv _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid).toEquiv.symm

/-- DART records `PROP_000149` (countable) as **true** for `RING_000112`: it is a quotient of
the countable ring `ℚ⟨a, b⟩`. -/
@[dart_ring_property]
theorem P_149_R_112 : P_149 R_112 := by
  dsimp [P_149]
  have := countable_R_112Free
  exact R_112.mk_surjective.countable

end

section

/-!
# `RING_000112` is Armendariz

`R_112 = ℚ⟨a, b⟩/(a²)` satisfies `PROP_000155`.  The proof is a specialisation argument on top
of the zero-divisor theorem `R_112.mul_a_and_a_mul_eq_zero`: evaluating a relation
`f · g = 0` in `R_112[X]` at the rational points `X = l` gives `f(l)·g(l) = 0`, and the
zero-divisor theorem forces, for every `l`, either `f(l)·a = 0` or `g(l) = 0` (and dually).  A
polynomial over `R_112` vanishing at infinitely many rational points is `0`
(`R_112.eq_zero_of_evalQ_eq_zero_of_infinite`), so one of the two alternatives holds
identically, and then `mul_eq_zero_of_ann` finishes.
-/



namespace R_112

open Polynomial

/-! ### Evaluating a polynomial over `R_112` at a rational point -/

/-- Evaluation at a rational scalar, as a `ℚ`-algebra map `R_112[X] →ₐ[ℚ] R_112`.  (Rational
scalars are central, so this is a ring map even though `R_112` is noncommutative.) -/
noncomputable def evalQ (l : ℚ) : Polynomial R_112 →ₐ[ℚ] R_112 :=
  Polynomial.eval₂AlgHom (AlgHom.id ℚ R_112) (algebraMap ℚ R_112 l)
    fun y => (Algebra.commutes l y).symm

@[simp] theorem evalQ_C (l : ℚ) (c : R_112) : evalQ l (Polynomial.C c) = c := by
  simp [evalQ, Polynomial.eval₂AlgHom]

/-- The `w`-coordinate of `p` as an honest polynomial over `ℚ`. -/
noncomputable def coordPoly (p : Polynomial R_112) (w : Word) : Polynomial ℚ :=
  ∑ e ∈ p.support, Polynomial.monomial e (ev (p.coeff e) w)

theorem coordPoly_coeff (p : Polynomial R_112) (w : Word) (e : ℕ) :
    (coordPoly p w).coeff e = ev (p.coeff e) w := by
  classical
  rw [coordPoly, Polynomial.finsetSum_coeff]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e (fun d _ hd => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hd]) (fun hc => absurd he hc)]
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun d hd => by
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      exact ite_eq_right (by rintro rfl; exact he hd)]
    rw [Polynomial.notMem_support_iff.mp he]
    simp [ev, map_zero]

theorem eval_coordPoly (p : Polynomial R_112) (w : Word) (l : ℚ) :
    (coordPoly p w).eval l = ev (evalQ l p) w := by
  classical
  have hsum : evalQ l p = ∑ e ∈ p.support, (l ^ e) • p.coeff e := by
    rw [evalQ]
    change Polynomial.eval₂ ((AlgHom.id ℚ R_112) : R_112 →+* R_112)
      (algebraMap ℚ R_112 l) p = _
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Algebra.smul_def, ← map_pow, Algebra.commutes]
    rfl
  have hlin : ev (evalQ l p) = ∑ e ∈ p.support, (l ^ e) • ev (p.coeff e) := by
    rw [hsum, ← evL_apply, map_sum]
    simp only [evL_apply, map_smul]
  rw [coordPoly, Polynomial.eval_finsetSum, hlin, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.eval_monomial, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- A nonzero polynomial over `R_112` vanishes at only finitely many rational points. -/
theorem finite_setOf_evalQ_eq_zero {p : Polynomial R_112} (hp : p ≠ 0) :
    {l : ℚ | evalQ l p = 0}.Finite := by
  obtain ⟨e, he⟩ : ∃ e, p.coeff e ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp (AddMonoidAlgebra.ext <| Finsupp.ext fun n => by rw [hc n, Polynomial.coeff_zero])
  obtain ⟨w, hw⟩ : ∃ w, ev (p.coeff e) w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact he (ev_eq_zero_iff.mp (Finsupp.ext fun w => by simpa using hc w))
  have hQ : coordPoly p w ≠ 0 := fun h0 => hw (by
    rw [← coordPoly_coeff p w e, h0, Polynomial.coeff_zero])
  refine Set.Finite.subset (Polynomial.finite_setOfPred_isRoot hQ) fun l hl => ?_
  simp only [Set.mem_ofPred_eq] at hl ⊢
  rw [Polynomial.IsRoot, eval_coordPoly, hl]
  simp [ev, map_zero]

/-- A polynomial over `R_112` vanishing at infinitely many rational points is `0`. -/
theorem eq_zero_of_evalQ_eq_zero_of_infinite {p : Polynomial R_112} {S : Set ℚ}
    (hS : S.Infinite) (h : ∀ l ∈ S, evalQ l p = 0) : p = 0 := by
  by_contra hp
  exact hS (Set.Finite.subset (finite_setOf_evalQ_eq_zero hp) h)

end R_112

/-! ### Armendariz -/

open R_112 in
/-- **`PROP_000155` (Armendariz) holds for `RING_000112`** (`ℚ⟨a, b⟩/(a²)`), DART's
`has_on_left = true` (a symmetric property; DART records **no** reason). -/
@[dart_ring_property]
theorem P_155_R_112 : P_155 R_112 := by
  intro f g hfg i j
  have hzero : ∀ l : ℚ, evalQ l f * evalQ l g = 0 := by
    intro l
    rw [← map_mul, hfg, map_zero]
  by_cases hfa : f * Polynomial.C R_112.a = 0
  · -- every coefficient of `f` lies in `l.ann(a) = R·a`
    have hfia : ∀ n, f.coeff n * R_112.a = 0 := fun n => by
      rw [← Polynomial.coeff_mul_C, hfa, Polynomial.coeff_zero]
    by_cases hga : Polynomial.C R_112.a * g = 0
    · have hgja : ∀ n, R_112.a * g.coeff n = 0 := fun n => by
        rw [← Polynomial.coeff_C_mul, hga, Polynomial.coeff_zero]
      exact mul_eq_zero_of_ann (hfia i) (hgja j)
    · -- otherwise `a·g(l) ≠ 0` off a finite set, and there `f(l) = 0`, so `f = 0`
      have hf0 : f = 0 := by
        refine eq_zero_of_evalQ_eq_zero_of_infinite
          (S := {l : ℚ | evalQ l (Polynomial.C R_112.a * g) ≠ 0})
          ((finite_setOf_evalQ_eq_zero hga).infinite_compl.mono fun l hl => hl) fun l hl => ?_
        simp only [Set.mem_ofPred_eq, map_mul, evalQ_C] at hl
        by_contra hc
        exact hl (mul_a_and_a_mul_eq_zero (hzero l) hc
          (fun h0 => hl (by rw [h0, mul_zero]))).2
      rw [hf0, Polynomial.coeff_zero, zero_mul]
  · -- `f(l)·a ≠ 0` off a finite set, and there `g(l) = 0`, so `g = 0`
    have hg0 : g = 0 := by
      refine eq_zero_of_evalQ_eq_zero_of_infinite
        (S := {l : ℚ | evalQ l (f * Polynomial.C R_112.a) ≠ 0})
        ((finite_setOf_evalQ_eq_zero hfa).infinite_compl.mono fun l hl => hl) fun l hl => ?_
      simp only [Set.mem_ofPred_eq, map_mul, evalQ_C] at hl
      by_contra hc
      exact hl (mul_a_and_a_mul_eq_zero (hzero l) (fun h0 => hl (by rw [h0, zero_mul])) hc).1
    rw [hg0, Polynomial.coeff_zero, mul_zero]

end

section

namespace R_112

open R_112

/-- **The last-letter decomposition `y = c + s·b + t·a`** (the mirror of `decomp`, via word
reversal). -/
theorem decomp_right (y : R_112) :
    ∃ (c : ℚ) (s t : R_112), y = algebraMap ℚ R_112 c + s * R_112.b + t * R_112.a := by
  refine ⟨ev (rev y) [], rev (ch 1 (rev y)), rev (ch 0 (rev y)), ?_⟩
  conv_lhs => rw [← rev_rev y, decomp (rev y)]
  rw [rev_add, rev_add, rev_mul, rev_mul, DartLean.R_112.rev_algebraMap, DartLean.R_112.rev_a]
  have hb : rev R_112.b = R_112.b := by rw [rev, revHom_b, MulOpposite.unop_op]
  rw [hb]
  abel

/-- On the subring `ℚ ⊕ R·b` (the span of the words not ending in `a`), right multiplication by
`a` is injective. -/
theorem eq_zero_of_const_add_mul_b_mul_a {e : ℚ} {r : R_112}
    (h : (algebraMap ℚ R_112 e + r * R_112.b) * R_112.a = 0) :
    algebraMap ℚ R_112 e + r * R_112.b = 0 := by
  have hev := ev_eq_zero_iff.mpr h
  rw [add_mul, ev_add, ev_algebraMap_mul_a, ev_mul_a_of_endSupp_one (ev_mul_b_mem r)] at hev
  have he : e = 0 := by
    have h0 := congrArg (fun v : V => v [(0 : Fin 2)]) hev
    have hinj : Function.Injective (· ++ [(0 : Fin 2)] : Word → Word) :=
      fun p q hpq => List.append_cancel_right hpq
    have hmd := Finsupp.mapDomain_apply_of_injective hinj (ev (r * R_112.b)) ([] : Word)
    simp only [List.nil_append] at hmd
    have hnil : ev (r * R_112.b) [] = 0 := by
      by_contra hc
      have := (Finsupp.mem_supported ℚ _).1 (ev_mul_b_mem r) (Finsupp.mem_support_iff.mpr hc)
      simp [EndsIn] at this
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h0
    rw [hmd, hnil, add_zero] at h0
    exact h0
  subst he
  rw [map_zero, zero_add] at h ⊢
  rw [mul_b_mul_a_eq_zero h, zero_mul]

end R_112

open R_112

/-- **`PROP_000157` ("UGP", left version) holds for `RING_000112 = ℚ⟨a, b⟩/(a²)`.**

Suppose `Rz = Rw`, so `z = x·w` and `w = y·z`.  If `yx = 1` or `xy = 1` then (stable finiteness,
`P_42_R_112`) `x` is a unit.  Otherwise `(1 - yx)w = 0` and `(1 - xy)z = 0` with nonzero
factors, so the zero-divisor theorem (`mul_a_and_a_mul_eq_zero`) gives `a·w = a·z = 0`.  Write
`x = p + t·a`, `y = q + t'·a` with `p, q ∈ ℚ ⊕ R·b` (`decomp_right`); then `z = p·w`, `w = q·z`,
so `(1 - qp)·w = 0` with `1 - qp ∈ ℚ ⊕ R·b`.  If `1 - qp ≠ 0`, the zero-divisor theorem gives
`(1 - qp)·a = 0`, impossible on `ℚ ⊕ R·b` (`eq_zero_of_const_add_mul_b_mul_a`).  So `qp = 1`,
hence `pq = 1`, and `p` is a unit with `z = p·w`. -/
@[dart_ring_property]
theorem P_157_left_R_112 : P_157.left R_112 := by
  have : IsStablyFiniteRing R_112 := P_42_R_112
  dsimp [P_157, RingProperty.left]
  intro z w hzw
  have hz : z ∈ {x : R_112 | ∃ r, x = r * w} := hzw ▸ ⟨1, (one_mul z).symm⟩
  have hw : w ∈ {x : R_112 | ∃ r, x = r * z} := hzw ▸ ⟨1, (one_mul w).symm⟩
  obtain ⟨x, hx⟩ := hz
  obtain ⟨y, hy⟩ := hw
  -- the unit case
  have unit_of : x * y = 1 → ∃ u : R_112, IsUnit u ∧ z = u * w := fun hxy =>
    ⟨x, ⟨⟨x, y, hxy, mul_eq_one_symm hxy⟩, rfl⟩, hx⟩
  by_cases hw0 : w = 0
  · exact ⟨1, isUnit_one, by rw [hx, hw0, mul_zero, mul_zero]⟩
  by_cases hz0 : z = 0
  · exact absurd (by rw [hy, hz0, mul_zero]) hw0
  by_cases hyx : y * x = 1
  · exact unit_of (mul_eq_one_symm hyx)
  by_cases hxy : x * y = 1
  · exact unit_of hxy
  have haw : R_112.a * w = 0 := by
    have h0 : (1 - y * x) * w = 0 := by rw [sub_mul, one_mul, mul_assoc, ← hx, ← hy, sub_self]
    exact (mul_a_and_a_mul_eq_zero h0 (sub_ne_zero.mpr (Ne.symm hyx)) hw0).2
  have haz : R_112.a * z = 0 := by
    have h0 : (1 - x * y) * z = 0 := by rw [sub_mul, one_mul, mul_assoc, ← hy, ← hx, sub_self]
    exact (mul_a_and_a_mul_eq_zero h0 (sub_ne_zero.mpr (Ne.symm hxy)) hz0).2
  obtain ⟨c, s, t, rfl⟩ := decomp_right x
  obtain ⟨d, s', t', rfl⟩ := decomp_right y
  set p := algebraMap ℚ R_112 c + s * R_112.b with hp
  set q := algebraMap ℚ R_112 d + s' * R_112.b with hq
  have hzp : z = p * w := by
    conv_lhs => rw [hx]
    rw [add_mul, mul_assoc t, haw, mul_zero, add_zero]
  have hwq : w = q * z := by
    conv_lhs => rw [hy]
    rw [add_mul, mul_assoc t', haz, mul_zero, add_zero]
  have hqp : q * p = 1 := by
    -- `1 - q·p` again lies in `ℚ ⊕ R·b`
    have hform : 1 - q * p = algebraMap ℚ R_112 (1 - d * c) +
        (-(algebraMap ℚ R_112 d * s + s' * R_112.b * s + algebraMap ℚ R_112 c * s')) *
          R_112.b := by
      have hc : R_112.b * algebraMap ℚ R_112 c = algebraMap ℚ R_112 c * R_112.b :=
        (Algebra.commutes c R_112.b).symm
      have hc' : s' * R_112.b * algebraMap ℚ R_112 c = algebraMap ℚ R_112 c * s' * R_112.b := by
        rw [mul_assoc, hc, ← mul_assoc, ← Algebra.commutes c s']
      rw [hq, hp, map_sub, map_one, map_mul]
      simp only [add_mul, mul_add, neg_mul, mul_assoc] at hc' ⊢
      rw [hc']
      noncomm_ring
    by_contra hne
    have h0 : (1 - q * p) * w = 0 := by rw [sub_mul, one_mul, mul_assoc, ← hzp, ← hwq, sub_self]
    have ha := (mul_a_and_a_mul_eq_zero h0 (sub_ne_zero.mpr (Ne.symm hne)) hw0).1
    rw [hform] at ha
    exact hne (sub_eq_zero.mp (hform ▸ eq_zero_of_const_add_mul_b_mul_a ha)).symm
  exact ⟨p, ⟨⟨p, q, mul_eq_one_symm hqp, hqp⟩, rfl⟩, hzp⟩

/-- **`PROP_000157` ("UGP", right version) holds for `RING_000112`**, transported from the left
version along word reversal `R_112.revEquiv : R_112 ≃+* R_112ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_157_right_R_112 : P_157.right R_112 :=
  P_157.well_defined R_112.revEquiv P_157_left_R_112

end

section

/-- The reversal anti-automorphism sends the generator `a` to `op a`. -/
private theorem R_112_revHom_A0 :
    FreeAlgebraStar.revHom R_112.Rel id R_112.A0 = MulOpposite.op R_112.a := by
  rw [R_112.A0, FreeAlgebraStar.revHom_ι]
  rfl

/-- `RING_000112` (`ℚ⟨a, b⟩/(a²)`) is **involutive** (`PROP_000163`), by DART's own reason:
*"Reverse the order of every monomial of `a`'s and `b`'s."*  Reversal is an anti-automorphism of
the free algebra `ℚ⟨a, b⟩`, it is involutive, and it descends to the quotient because the single
defining relation is a *palindrome*: reversing `a·a` gives `a·a` again.

Formally this is `FreeAlgebraStar.starRing` with the identity relabelling `τ = id` of the two
generators; the only check is that the reversal of `a² ~ 0` is again `a² ~ 0`. -/
@[dart_ring_property]
theorem P_163_R_112 : P_163 R_112 := by
  dsimp [P_163, R_112]
  refine ⟨FreeAlgebraStar.starRing R_112.Rel id ?_ fun _ => rfl⟩
  rintro _ _ ⟨⟩
  rw [map_mul, map_zero, R_112_revHom_A0, ← MulOpposite.op_mul, R_112.a_mul_a,
    MulOpposite.op_zero]

end

section

open Polynomial

namespace R_112

/-- `J_n`: the elements of `R_112` all of whose homogeneous components of word-length `< n` vanish,
i.e. `ψ x ∈ X^n · R_112[X]`. -/
noncomputable def gradeIdeal (n : ℕ) : TwoSidedIdeal R_112 :=
  TwoSidedIdeal.mk' {x | ∃ q : Polynomial R_112, psi x = X ^ n * q}
    ⟨0, by simp⟩
    (by
      rintro x y ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨p + q, by rw [map_add, hp, hq, mul_add]⟩)
    (by
      rintro x ⟨p, hp⟩
      exact ⟨-p, by rw [map_neg, hp, mul_neg]⟩)
    (by
      rintro z x ⟨p, hp⟩
      refine ⟨psi z * p, ?_⟩
      rw [map_mul, hp, ← mul_assoc, ← mul_assoc, ((Polynomial.commute_X_pow (psi z) n).eq)])
    (by
      rintro x z ⟨p, hp⟩
      exact ⟨p * psi z, by rw [map_mul, hp, mul_assoc]⟩)

theorem mem_gradeIdeal {n : ℕ} {x : R_112} :
    x ∈ gradeIdeal n ↔ ∃ q : Polynomial R_112, psi x = X ^ n * q := by
  unfold gradeIdeal
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem gradeIdeal_ne_bot (n : ℕ) : gradeIdeal n ≠ ⊥ := by
  intro h
  have hm : b ^ n ∈ gradeIdeal n := by
    rw [mem_gradeIdeal]
    refine ⟨C (b ^ n), ?_⟩
    rw [map_pow, psi_b, monomial_pow, one_mul, ← C_mul_X_pow_eq_monomial]
    exact (Polynomial.commute_X_pow (C (b ^ n)) n).eq.symm
  rw [h, TwoSidedIdeal.mem_bot] at hm
  exact b_pow_ne_zero n hm

theorem eq_zero_of_mem_all {x : R_112} (h : ∀ n, x ∈ gradeIdeal n) : x = 0 := by
  have h0 : psi x = 0 := by
    ext i
    obtain ⟨q, hq⟩ := mem_gradeIdeal.mp (h (i + 1))
    rw [hq, coeff_X_pow_mul']
    simp
  rw [← evalOne_psi x, h0]
  simp

end R_112

/-- `RING_000112` is not subdirectly irreducible (`PROP_000178`): the word-length grading gives
nonzero two-sided ideals `J_n ∋ bⁿ` (components of length `< n` vanish) with `⋂ J_n = 0`. -/
@[dart_ring_property]
theorem not_P_178_R_112 : ¬ P_178 R_112 := by
  rintro ⟨I, hI, hmin⟩
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (by
      apply le_antisymm _ bot_le
      intro z hz
      rw [TwoSidedIdeal.mem_bot]; exact hcon z hz)
  exact hx0 (R_112.eq_zero_of_mem_all fun n => hmin _ (R_112.gradeIdeal_ne_bot n) hxI)

end

end DartLean
